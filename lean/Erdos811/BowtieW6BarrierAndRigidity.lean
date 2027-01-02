import Erdos811.Core
import Erdos811.TwoK3Bowtie
import Erdos811.ZeroDensityBarriers
import Erdos811.SlackOneZeroDensityBarriers
import Erdos811.SlackTwoZeroDensityBarriers
import Erdos811.SlackEndToEnd
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Exact `W_6` Zero-Density Barrier, `m ∈ {6,7,8}` Unified Obstructions, and
# Unconditional `L₁`-Stability + Defect-Harvesting Around `W_6` for Bowtie (`m = 6`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

## Main Results
1. **Explicit Balanced `W_6` Blowup Family (`w6BlowupColoring`):**
   Exact balanced 6-coloring of `K_{6(2k)+1}` (`k ≥ 1`) agreeing with `w6Color` outside
   at most `4 * (12k + 1)` ordered repair pairs.
2. **Exact `m = 6` Zero-Density Barriers (`Bowtie` & `2K_3`) & `m ∈ {6, 7, 8}` Unification:**
   - `card_rainbowEmbeddings_w6Blowup_Bowtie_le` (`≤ 48 n^4`)
   - `card_rainbowEmbeddings_w6Blowup_2K3_le` (`≤ 48 n^5`)
   - `not_hasPositiveRainbowDensityAt_Bowtie_m6`, `not_hasPositiveRainbowDensity_Bowtie`
   - `not_hasPositiveRainbowDensityAt_2K3_m6`, `not_hasPositiveRainbowDensity_2K3`
   - `bowtie_zero_density_m6_m7_m8`, `twoK3_zero_density_m6_m7_m8`
   - Constructive 1-repair-edge existence:
     `w6Blowup_hasRainbow_Bowtie` (`∀ k ≥ 1`), `w6Blowup_hasRainbow_2K3` (`∀ k ≥ 2`).
3. **Finite `W_6` Compatibility, 8-Bijection Rigidity & 48 Explosive Templates:**
   - `w6Compat_perm_eq_prof8`: exact 8 bijections (`6` rows of `W_6` + `A_+` + `A_-`).
   - `prof8_pairwise_incompat`: all `C(8,2) = 28` pairs are pairwise incompatible.
   - `prof8_ext_cols_V` / `prof8_ext_cols_A`: exact acyclic `Ext(σ)` structure.
   - `prof8_explosive_template`: all `16 × 3 = 48` base-`{0,1,2}` explosive edge cases
     yield an explicit 6-color Bowtie template with clean bulk vertices.
4. **Exact 8-Part Explosive-Edge Pigeonhole Theorem (`∀ t ≥ 1`, zero exceptions):**
   `bowtie_w6_exists_explosive_edge`.
5. **Unconditional `L₁`-Stability + Defect-Harvesting Around `W_6` (`∀ t ≥ 601`, NO `M = 0`):**
   - `hasRainbow_Bowtie_of_near_W6`: if `5000 * |w6DefectPairs c part| ≤ t²`, then
     `HasRainbow c graphBowtie`.
   - `fc_hasRainbow_Bowtie_of_near_W6`: direct DeepMind `FormalConjectures` bridge.
-/

namespace Erdos811.BowtieW6BarrierAndRigidity

open Finset Erdos811 Erdos811.ZeroDensityBarriers
open Erdos811.SlackOneZeroDensityBarriers Erdos811.SlackTwoZeroDensityBarriers
open scoped BigOperators

/-! ### Section 1: Exact Balanced `W_6` Blowup Family on `K_{6(2k)+1}` (`k ≥ 1`) -/

/-- Vertex type `Option (Fin 6 × Fin (2 * k))` of cardinality `6 * (2 * k) + 1`. -/
abbrev W6Vert (k : ℕ) := Option (Fin 6 × Fin (2 * k))

lemma card_W6Vert (k : ℕ) : Fintype.card (W6Vert k) = 6 * (2 * k) + 1 := by
  simp [W6Vert]

/-- Apex palette `[3, 0, 4, 1, 5, 2]` (bijection `Fin 6 → Fin 6`). -/
def apexCol (u : Fin 6) : Fin 6 :=
  match u.val with
  | 0 => 3 | 1 => 0 | 2 => 4 | 3 => 1 | 4 => 5 | _ => 2

/-- Fixed-point-free involution on `Fin (2 * k)` pairing `2j ↔ 2j + 1`. -/
def matchPartner {k : ℕ} (a : Fin (2 * k)) : Fin (2 * k) :=
  if h : a.val % 2 = 0 then ⟨a.val + 1, by have := a.isLt; omega⟩ else ⟨a.val - 1, by have := a.isLt; omega⟩

lemma matchPartner_invol {k : ℕ} (a : Fin (2 * k)) : matchPartner (matchPartner a) = a := by
  unfold matchPartner
  by_cases h : a.val % 2 = 0
  · rw [dif_pos h]
    have h2 : ¬ ((a.val + 1) % 2 = 0) := by omega
    rw [dif_neg h2]
    exact Fin.ext (by dsimp)
  · rw [dif_neg h]
    have h2 : (a.val - 1) % 2 = 0 := by omega
    rw [dif_pos h2]
    exact Fin.ext (by dsimp; omega)

lemma matchPartner_ne {k : ℕ} (a : Fin (2 * k)) : matchPartner a ≠ a := by
  unfold matchPartner
  by_cases h : a.val % 2 = 0
  · rw [dif_pos h]; intro he; have := congrArg Fin.val he; dsimp at this; omega
  · rw [dif_neg h]; intro he; have := congrArg Fin.val he; dsimp at this; omega

/-- Even-part partner `(0 ↔ 1, 2 ↔ 3, 4 ↔ 5)`. -/
def blockPair (u : Fin 6) : Fin 6 :=
  match u.val with
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | _ => 4

/-- Exact symmetric balanced 6-coloring of `K_{6(2k)+1}` built from `w6Color`. -/
def w6BlowCol {k : ℕ} (x y : W6Vert k) : Fin 6 :=
  match x, y with
  | none, none => 0
  | none, some (u, _) => apexCol u
  | some (u, _), none => apexCol u
  | some (u, a), some (v, b) =>
    if a = b ∧ v = blockPair u then ⟨u.val / 2 + 3, by omega⟩
    else if u = v ∧ u.val % 2 = 0 ∧ b = matchPartner a then ⟨u.val / 2, by omega⟩
    else w6Color u v

lemma w6BlowCol_symm {k : ℕ} (x y : W6Vert k) : w6BlowCol x y = w6BlowCol y x := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some p => rfl
  | some p =>
    cases y with
    | none => rfl
    | some q =>
      rcases p with ⟨u, a⟩; rcases q with ⟨v, b⟩
      simp only [w6BlowCol]
      have hbp : v = blockPair u ↔ u = blockPair v := by
        fin_cases u <;> fin_cases v <;> decide
      have hbp_div : ∀ (u v : Fin 6), v = blockPair u → u.val / 2 = v.val / 2 := by
        intro u v h; fin_cases u <;> fin_cases v <;> simp [blockPair] at h ⊢
      by_cases h1 : a = b ∧ v = blockPair u
      · have h1' : b = a ∧ u = blockPair v := ⟨h1.1.symm, hbp.mp h1.2⟩
        rw [if_pos h1, if_pos h1']
        exact Fin.ext (by dsimp; rw [hbp_div u v h1.2])
      · have h1' : ¬ (b = a ∧ u = blockPair v) := fun h => h1 ⟨h.1.symm, hbp.mpr h.2⟩
        rw [if_neg h1, if_neg h1']
        by_cases h2 : u = v ∧ u.val % 2 = 0 ∧ b = matchPartner a
        · have h2' : v = u ∧ v.val % 2 = 0 ∧ a = matchPartner b :=
            ⟨h2.1.symm, h2.1 ▸ h2.2.1, by rw [h2.2.2, matchPartner_invol]⟩
          rw [if_pos h2, if_pos h2', h2.1]
        · have h2' : ¬ (v = u ∧ v.val % 2 = 0 ∧ a = matchPartner b) := fun h =>
            h2 ⟨h.1.symm, h.1 ▸ h.2.1, by rw [h.2.2, matchPartner_invol]⟩
          rw [if_neg h2, if_neg h2']
          exact w6_symm_and_balanced.1 u v

lemma w6_apex_diag_check :
    ∀ u : Fin 6,
      (apexCol u = ⟨u.val / 2 + 3, by omega⟩ ∧ u.val % 2 = 0 ∧
        w6Color u (blockPair u) = ⟨u.val / 2, by omega⟩ ∧
        w6Color u u = ⟨u.val / 2 + 3, by omega⟩) ∨
      (apexCol u = ⟨u.val / 2, by omega⟩ ∧ u.val % 2 = 1 ∧
        w6Color u (blockPair u) = ⟨u.val / 2, by omega⟩ ∧
        w6Color u u = ⟨u.val / 2 + 3, by omega⟩) := by
  decide +kernel

/-- Unique color partner of `u` for `col` in `w6Color`. -/
private lemma w6_unique_partner (u col : Fin 6) :
    ∃! v : Fin 6, w6Color u v = col := by
  have hcard : (Finset.univ.filter (fun v : Fin 6 => w6Color u v = col)).card = 1 :=
    w6_symm_and_balanced.2 u col
  rcases Finset.card_eq_one.mp hcard with ⟨v, hv⟩
  refine ⟨v, ?_, ?_⟩
  · have : v ∈ Finset.univ.filter (fun w : Fin 6 => w6Color u w = col) := by
      rw [hv]; exact Finset.mem_singleton_self v
    exact (Finset.mem_filter.mp this).2
  · intro w hw
    have : w ∈ Finset.univ.filter (fun z : Fin 6 => w6Color u z = col) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
    rw [hv] at this
    exact Finset.mem_singleton.mp this

private lemma card_w6BlowCol_none {k : ℕ} (col : Fin 6) :
    (Finset.univ.filter (fun y : W6Vert k => y ≠ none ∧ w6BlowCol none y = col)).card = 2 * k := by
  have hbij_ap : ∃! u : Fin 6, apexCol u = col := by
    fin_cases col
    · exact ⟨1, rfl, fun w hw => by fin_cases w <;> simp [apexCol] at hw ⊢⟩
    · exact ⟨3, rfl, fun w hw => by fin_cases w <;> simp [apexCol] at hw ⊢⟩
    · exact ⟨5, rfl, fun w hw => by fin_cases w <;> simp [apexCol] at hw ⊢⟩
    · exact ⟨0, rfl, fun w hw => by fin_cases w <;> simp [apexCol] at hw ⊢⟩
    · exact ⟨2, rfl, fun w hw => by fin_cases w <;> simp [apexCol] at hw ⊢⟩
    · exact ⟨4, rfl, fun w hw => by fin_cases w <;> simp [apexCol] at hw ⊢⟩
  rcases hbij_ap with ⟨u0, hu0, huniq⟩
  have hset : Finset.univ.filter (fun y : W6Vert k => y ≠ none ∧ w6BlowCol none y = col) =
      Finset.univ.image (fun a : Fin (2 * k) => (some (u0, a) : W6Vert k)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    cases y with
    | none => simp
    | some p =>
      rcases p with ⟨u, a⟩
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, w6BlowCol, Option.some.injEq,
        Prod.mk.injEq]
      constructor
      · intro h; exact ⟨a, (huniq u h).symm, rfl⟩
      · rintro ⟨a', hu, rfl⟩; rw [← hu]; exact hu0
  rw [hset, Finset.card_image_of_injective _ (fun a b h => by simpa using h),
    Finset.card_univ, Fintype.card_fin]

private abbrev diagCol (u : Fin 6) : Fin 6 := ⟨u.val / 2 + 3, by omega⟩
private abbrev pairCol (u : Fin 6) : Fin 6 := ⟨u.val / 2, by omega⟩

private lemma card_w6BlowCol_some {k : ℕ} (u : Fin 6) (a : Fin (2 * k)) (col : Fin 6) :
    (Finset.univ.filter (fun y : W6Vert k => y ≠ some (u, a) ∧ w6BlowCol (some (u, a)) y = col)).card = 2 * k := by
  classical
  let F := Finset.univ.filter (fun y : W6Vert k => y ≠ some (u, a) ∧ w6BlowCol (some (u, a)) y = col)
  let B := Finset.univ.filter (fun y : W6Vert k =>
    match y with
    | none => false
    | some (v, _) => w6Color u v = col)
  -- First compute |B| = 2 * k
  have hB_card : B.card = 2 * k := by
    rcases w6_unique_partner u col with ⟨v0, hv0, hvuniq⟩
    have hset : B = Finset.univ.image (fun b : Fin (2 * k) => (some (v0, b) : W6Vert k)) := by
      ext y
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      cases y with
      | none => simp
      | some p =>
        rcases p with ⟨v, b⟩
        simp only [Option.some.injEq, Prod.mk.injEq]
        constructor
        · intro h; exact ⟨b, (hvuniq v h).symm, rfl⟩
        · rintro ⟨b', hv, rfl⟩; rw [← hv]; exact hv0
    rw [hset, Finset.card_image_of_injective _ (fun b1 b2 h => by simpa using h),
      Finset.card_univ, Fintype.card_fin]
  change F.card = 2 * k
  rw [← hB_card]
  -- Compare F and B explicitly across the 3 cases: col = diagCol u, col = pairCol u, or other!
  have hc_case : col = diagCol u ∨ col = pairCol u ∨ (col ≠ diagCol u ∧ col ≠ pairCol u) := by
    by_cases h1 : col = diagCol u
    · exact Or.inl h1
    · by_cases h2 : col = pairCol u
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hne_pair : diagCol u ≠ pairCol u := by
    intro h; have := congrArg Fin.val h; dsimp [diagCol, pairCol] at this; omega
  have hbp_ne : blockPair u ≠ u := by fin_cases u <;> decide
  have hw6_diag : w6Color u u = diagCol u := by
    fin_cases u <;> simp [w6Color, diagCol]
  have hw6_bp : w6Color u (blockPair u) = pairCol u := by
    fin_cases u <;> simp [w6Color, blockPair, pairCol]
  have hsub_ne : ∀ v : Fin 6, w6Color u v = col →
      col ≠ diagCol u → v ≠ u := fun v hv hc hvu => hc (hv.symm.trans (hvu ▸ hw6_diag))
  have hsub_bp : ∀ v : Fin 6, w6Color u v = col →
      col ≠ pairCol u → v ≠ blockPair u := fun v hv hc hvu => hc (hv.symm.trans (hvu ▸ hw6_bp))
  have hF_eq : ∀ (S : Finset (W6Vert k)),
      (∀ y : W6Vert k, y ∈ F ↔ y ∈ S) → F = S := fun _ h => Finset.ext h
  -- Local mem_filter helpers that never unfold Finset.univ
  have hmemF : ∀ y : W6Vert k, y ∈ F ↔ (y ≠ some (u, a) ∧ w6BlowCol (some (u, a)) y = col) := by
    intro y; dsimp only [F]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hmemB : ∀ y : W6Vert k, y ∈ B ↔ match y with | none => False | some (v, _) => w6Color u v = col := by
    intro y; dsimp only [B]; cases y <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true]
  rcases hc_case with rfl | rfl | ⟨hc1, hc2⟩
  · -- Case 1: col = diagCol u
    by_cases hev : u.val % 2 = 0
    · -- Even u: remove self (u,a) & mate (u, matchPartner a), add apex none & repair (blockPair u, a)
      have hap : apexCol u = diagCol u := by
        fin_cases u <;> simp [apexCol, diagCol] at hev ⊢
      have hm1 : (some (u, a) : W6Vert k) ∈ B := (hmemB _).mpr hw6_diag
      have hm2 : (some (u, matchPartner a) : W6Vert k) ∈ B.erase (some (u, a)) := by
        refine Finset.mem_erase.mpr ⟨?_, (hmemB _).mpr hw6_diag⟩
        intro h; exact matchPartner_ne a (by simpa using h)
      have hFeq : F = insert none (insert (some (blockPair u, a))
          ((B.erase (some (u, a))).erase (some (u, matchPartner a)))) := by
        refine hF_eq _ fun y => ?_
        rw [hmemF]
        simp only [Finset.mem_insert, Finset.mem_erase]
        cases y with
        | none => simp [w6BlowCol, hap]
        | some p =>
          rcases p with ⟨v, b⟩
          rw [hmemB]
          simp only [reduceCtorEq, false_or, Option.some.injEq, Prod.mk.injEq, ne_eq, w6BlowCol, diagCol]
          constructor
          · rintro ⟨hne, hcol⟩
            by_cases hrep1 : a = b ∧ v = blockPair u
            · exact Or.inl ⟨hrep1.2, hrep1.1.symm⟩
            · rw [if_neg hrep1] at hcol
              by_cases hrep2 : u = v ∧ u.val % 2 = 0 ∧ b = matchPartner a
              · rw [if_pos hrep2] at hcol; exact (hne_pair hcol.symm).elim
              · rw [if_neg hrep2] at hcol
                refine Or.inr ⟨?_, hne, hcol⟩
                rintro ⟨hv, hb⟩; exact hrep2 ⟨hv.symm, hev, hb⟩
          · rintro (⟨rfl, rfl⟩ | ⟨hne2, hne1, hw⟩)
            · exact ⟨fun h => hbp_ne h.1, by simp⟩
            · refine ⟨hne1, ?_⟩
              have hnot1 : ¬ (a = b ∧ v = blockPair u) := fun h => hne_pair (hw.symm.trans (h.2 ▸ hw6_bp))
              have hnot2 : ¬ (u = v ∧ u.val % 2 = 0 ∧ b = matchPartner a) := fun h => hne2 ⟨h.1.symm, h.2.2⟩
              rw [if_neg hnot1, if_neg hnot2, hw]
      have hnot_bp : (some (blockPair u, a) : W6Vert k) ∉
          (B.erase (some (u, a))).erase (some (u, matchPartner a)) := by
        intro h
        have hB := (hmemB _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
        dsimp only at hB
        rw [hw6_bp] at hB
        exact hne_pair hB.symm
      have hnot_none : (none : W6Vert k) ∉ insert (some (blockPair u, a))
          ((B.erase (some (u, a))).erase (some (u, matchPartner a))) := by
        simp only [Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_erase, ne_eq, not_and]
        intro _ _ h; exact (hmemB none).mp h
      rw [hFeq, Finset.card_insert_of_notMem hnot_none, Finset.card_insert_of_notMem hnot_bp,
        Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1]
      have h2le : 2 ≤ B.card := by
        have := Finset.card_le_card (show ({some (u, a), some (u, matchPartner a)} : Finset (W6Vert k)) ⊆ B by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hm1
          · rw [Finset.mem_singleton.mp hx']; exact (Finset.mem_erase.mp hm2).2)
        rw [Finset.card_pair (fun h => matchPartner_ne a (by simpa using h.symm))] at this
        exact this
      omega
    · -- Odd u: remove self (u,a), add repair (blockPair u, a)
      have hap : apexCol u ≠ diagCol u := by
        fin_cases u <;> simp [apexCol, diagCol] at hev ⊢
      have hm1 : (some (u, a) : W6Vert k) ∈ B := (hmemB _).mpr hw6_diag
      have hFeq : F = insert (some (blockPair u, a)) (B.erase (some (u, a))) := by
        refine hF_eq _ fun y => ?_
        rw [hmemF]
        simp only [Finset.mem_insert, Finset.mem_erase]
        cases y with
        | none =>
          rw [hmemB]
          simp [w6BlowCol, hap]
        | some p =>
          rcases p with ⟨v, b⟩
          rw [hmemB]
          simp only [Option.some.injEq, Prod.mk.injEq, ne_eq, w6BlowCol, diagCol]
          constructor
          · rintro ⟨hne, hcol⟩
            by_cases hrep1 : a = b ∧ v = blockPair u
            · exact Or.inl ⟨hrep1.2, hrep1.1.symm⟩
            · rw [if_neg hrep1, if_neg (fun h => hev h.2.1)] at hcol
              exact Or.inr ⟨hne, hcol⟩
          · rintro (⟨rfl, rfl⟩ | ⟨hne, hw⟩)
            · exact ⟨fun h => hbp_ne h.1, by simp⟩
            · refine ⟨hne, ?_⟩
              have hnot1 : ¬ (a = b ∧ v = blockPair u) := fun h => hne_pair (hw.symm.trans (h.2 ▸ hw6_bp))
              rw [if_neg hnot1, if_neg (fun h => hev h.2.1), hw]
      have hnot_bp : (some (blockPair u, a) : W6Vert k) ∉ B.erase (some (u, a)) := by
        intro h
        have hB := (hmemB _).mp (Finset.mem_erase.mp h).2
        dsimp only at hB
        rw [hw6_bp] at hB
        exact hne_pair hB.symm
      rw [hFeq, Finset.card_insert_of_notMem hnot_bp, Finset.card_erase_of_mem hm1]
      have h1le : 1 ≤ B.card := Finset.card_pos.mpr ⟨_, hm1⟩
      omega
  · -- Case 2: col = pairCol u
    by_cases hev : u.val % 2 = 0
    · -- Even u: remove (blockPair u, a), add (u, matchPartner a)
      have hap : apexCol u ≠ pairCol u := by
        fin_cases u <;> simp [apexCol, pairCol] at hev ⊢
      have hm1 : (some (blockPair u, a) : W6Vert k) ∈ B := (hmemB _).mpr hw6_bp
      have hFeq : F = insert (some (u, matchPartner a)) (B.erase (some (blockPair u, a))) := by
        refine hF_eq _ fun y => ?_
        rw [hmemF]
        simp only [Finset.mem_insert, Finset.mem_erase]
        cases y with
        | none =>
          rw [hmemB]
          simp [w6BlowCol, hap]
        | some p =>
          rcases p with ⟨v, b⟩
          rw [hmemB]
          simp only [Option.some.injEq, Prod.mk.injEq, ne_eq, w6BlowCol, pairCol]
          constructor
          · rintro ⟨_, hcol⟩
            by_cases hrep1 : a = b ∧ v = blockPair u
            · rw [if_pos hrep1] at hcol; exact (hne_pair hcol).elim
            · rw [if_neg hrep1] at hcol
              by_cases hrep2 : u = v ∧ u.val % 2 = 0 ∧ b = matchPartner a
              · exact Or.inl ⟨hrep2.1.symm, hrep2.2.2⟩
              · rw [if_neg hrep2] at hcol
                refine Or.inr ⟨?_, hcol⟩
                rintro ⟨hv, hb⟩; exact hrep1 ⟨hb.symm, hv⟩
          · rintro (⟨rfl, rfl⟩ | ⟨hne_bp, hw⟩)
            · refine ⟨fun h => matchPartner_ne a h.2, ?_⟩
              rw [if_neg (fun h => hbp_ne h.2.symm), if_pos ⟨rfl, hev, rfl⟩]
            · refine ⟨fun h => hne_pair ((hw.symm.trans (h.1 ▸ hw6_diag)).symm), ?_⟩
              have hnot1 : ¬ (a = b ∧ v = blockPair u) := fun h => hne_bp ⟨h.2, h.1.symm⟩
              have hnot2 : ¬ (u = v ∧ u.val % 2 = 0 ∧ b = matchPartner a) := fun h =>
                hne_pair (hw.symm.trans (h.1 ▸ hw6_diag)).symm
              rw [if_neg hnot1, if_neg hnot2, hw]
      have hnot_m : (some (u, matchPartner a) : W6Vert k) ∉ B.erase (some (blockPair u, a)) := by
        intro h
        have hB := (hmemB _).mp (Finset.mem_erase.mp h).2
        dsimp only at hB
        rw [hw6_diag] at hB
        exact hne_pair hB
      rw [hFeq, Finset.card_insert_of_notMem hnot_m, Finset.card_erase_of_mem hm1]
      have h1le : 1 ≤ B.card := Finset.card_pos.mpr ⟨_, hm1⟩
      omega
    · -- Odd u: remove (blockPair u, a), add apex none
      have hap : apexCol u = pairCol u := by
        fin_cases u <;> simp [apexCol, pairCol] at hev ⊢
      have hm1 : (some (blockPair u, a) : W6Vert k) ∈ B := (hmemB _).mpr hw6_bp
      have hFeq : F = insert none (B.erase (some (blockPair u, a))) := by
        refine hF_eq _ fun y => ?_
        rw [hmemF]
        simp only [Finset.mem_insert, Finset.mem_erase]
        cases y with
        | none => simp [w6BlowCol, hap]
        | some p =>
          rcases p with ⟨v, b⟩
          rw [hmemB]
          simp only [reduceCtorEq, false_or, Option.some.injEq, Prod.mk.injEq, ne_eq, w6BlowCol, pairCol]
          constructor
          · rintro ⟨_, hcol⟩
            by_cases hrep1 : a = b ∧ v = blockPair u
            · rw [if_pos hrep1] at hcol; exact (hne_pair hcol).elim
            · rw [if_neg hrep1, if_neg (fun h => hev h.2.1)] at hcol
              refine ⟨?_, hcol⟩
              rintro ⟨hv, hb⟩; exact hrep1 ⟨hb.symm, hv⟩
          · rintro ⟨hne_bp, hw⟩
            refine ⟨fun h => hne_pair ((hw.symm.trans (h.1 ▸ hw6_diag)).symm), ?_⟩
            have hnot1 : ¬ (a = b ∧ v = blockPair u) := fun h => hne_bp ⟨h.2, h.1.symm⟩
            rw [if_neg hnot1, if_neg (fun h => hev h.2.1), hw]
      have hnot_none : (none : W6Vert k) ∉ B.erase (some (blockPair u, a)) := by
        simp only [Finset.mem_erase, ne_eq, not_and]
        intro _ h; exact (hmemB none).mp h
      rw [hFeq, Finset.card_insert_of_notMem hnot_none, Finset.card_erase_of_mem hm1]
      have h1le : 1 ≤ B.card := Finset.card_pos.mpr ⟨_, hm1⟩
      omega
  · -- Case 3: col ∉ {diagCol u, pairCol u} -> F = B identically!
    have hap : apexCol u ≠ col := by
      fin_cases u <;> simp [apexCol, diagCol, pairCol] at hc1 hc2 ⊢ <;>
        first | exact Ne.symm hc1 | exact Ne.symm hc2
    have hFeq : F = B := by
      refine hF_eq _ fun y => ?_
      rw [hmemF, hmemB]
      cases y with
      | none => simp [w6BlowCol, hap]
      | some p =>
        rcases p with ⟨v, b⟩
        simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, w6BlowCol]
        constructor
        · rintro ⟨_, hcol⟩
          by_cases hrep1 : a = b ∧ v = blockPair u
          · rw [if_pos hrep1] at hcol; exact (hc1 hcol.symm).elim
          · rw [if_neg hrep1] at hcol
            by_cases hrep2 : u = v ∧ u.val % 2 = 0 ∧ b = matchPartner a
            · rw [if_pos hrep2] at hcol; exact (hc2 hcol.symm).elim
            · rw [if_neg hrep2] at hcol; exact hcol
        · intro hw
          have hv1 := hsub_ne v hw hc1
          have hv2 := hsub_bp v hw hc2
          exact ⟨fun h => hv1 h.1, by rw [if_neg (fun h => hv2 h.2), if_neg (fun h => hv1 h.1.symm), hw]⟩
    rw [hFeq]

/-- **Exact Balanced `W_6` Blowup Coloring on `K_{6(2k)+1}` (`∀ k ≥ 1`).** -/
noncomputable def w6BlowupColoring (k : ℕ) (_hk : 1 ≤ k) :
    BalancedColoring (6 * (2 * k) + 1) 6 (2 * k) := by
  let eV : W6Vert k ≃ Fin (6 * (2 * k) + 1) := Fintype.equivFinOfCardEq (card_W6Vert k)
  refine {
    color := fun i j => w6BlowCol (eV.symm i) (eV.symm j)
    symm := fun i j => w6BlowCol_symm _ _
    deg_eq := fun i col => ?_
  }
  have hbij : (Finset.univ.filter (fun j : Fin (6 * (2 * k) + 1) =>
      j ≠ i ∧ w6BlowCol (eV.symm i) (eV.symm j) = col)).card =
      (Finset.univ.filter (fun y : W6Vert k =>
      y ≠ eV.symm i ∧ w6BlowCol (eV.symm i) y = col)).card := by
    refine Finset.card_bij (fun j _ => eV.symm j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨fun h => hj.1 (eV.symm.injective h), hj.2⟩
    · intro j1 _ j2 _ h; exact eV.symm.injective h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨eV y, by simp [hy.2, show eV y ≠ i from fun h => hy.1 (by rw [← h]; simp)], by simp⟩
  rw [hbij]
  cases hx : eV.symm i with
  | none => exact card_w6BlowCol_none col
  | some p => exact card_w6BlowCol_some p.1 p.2 col

/-! ### Section 2: Exact `m = 6` Zero-Density Barriers (`Bowtie`, `2K_3`), `m ∈ {6,7,8}` & Witnesses -/

/-- Ordered pair `(x, y)` is a repair edge of `w6BlowCol` (apex-incident or changed from `w6Color`). -/
def isW6Repair {k : ℕ} (x y : W6Vert k) : Prop :=
  match x, y with
  | none, _ => True
  | _, none => True
  | some (u, a), some (v, b) =>
    (a = b ∧ v = blockPair u) ∨ (u = v ∧ u.val % 2 = 0 ∧ b = matchPartner a)

instance {k : ℕ} : DecidableRel (@isW6Repair k) := fun x y => by
  cases x <;> cases y <;> dsimp [isW6Repair] <;> infer_instance

lemma w6BlowCol_eq_w6Color_of_not_repair {k : ℕ} {u v : Fin 6} {a b : Fin (2 * k)}
    (h : ¬ isW6Repair (some (u, a)) (some (v, b))) :
    w6BlowCol (some (u, a)) (some (v, b)) = w6Color u v := by
  simp only [isW6Repair, not_or] at h
  simp only [w6BlowCol, if_neg h.1, if_neg h.2]

lemma card_w6Repair_le (k : ℕ) :
    (Finset.univ.filter (fun p : W6Vert k × W6Vert k => isW6Repair p.1 p.2)).card ≤
      4 * (6 * (2 * k) + 1) := by
  let S1 := (Finset.univ : Finset (W6Vert k)).image (fun y => ((none : W6Vert k), y))
  let S2 := (Finset.univ : Finset (W6Vert k)).image (fun x => (x, (none : W6Vert k)))
  let S3 := (Finset.univ : Finset (Fin 6 × Fin (2 * k))).image
    (fun p => ((some p : W6Vert k), some (blockPair p.1, p.2)))
  let S4 := (Finset.univ : Finset (Fin 6 × Fin (2 * k))).image
    (fun p => ((some p : W6Vert k), some (p.1, matchPartner p.2)))
  have hsub : Finset.univ.filter (fun p : W6Vert k × W6Vert k => isW6Repair p.1 p.2) ⊆
      S1 ∪ S2 ∪ S3 ∪ S4 := by
    rintro ⟨x, y⟩ hp
    have hr := (Finset.mem_filter.mp hp).2
    cases x with
    | none =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩)))
    | some p =>
      cases y with
      | none =>
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨some p, Finset.mem_univ _, rfl⟩)))
      | some q =>
        rcases p with ⟨u, a⟩; rcases q with ⟨v, b⟩
        rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, _, rfl⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(u, a), Finset.mem_univ _, rfl⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(u, a), Finset.mem_univ _, rfl⟩)
  have h1 : S1.card ≤ 6 * (2 * k) + 1 := Finset.card_image_le.trans (by simp)
  have h2 : S2.card ≤ 6 * (2 * k) + 1 := Finset.card_image_le.trans (by simp)
  have h3 : S3.card ≤ 6 * (2 * k) := Finset.card_image_le.trans (by simp)
  have h4 : S4.card ≤ 6 * (2 * k) := Finset.card_image_le.trans (by simp)
  calc (Finset.univ.filter (fun p : W6Vert k × W6Vert k => isW6Repair p.1 p.2)).card
      ≤ (S1 ∪ S2 ∪ S3 ∪ S4).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card + S3.card + S4.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
    _ ≤ 4 * (6 * (2 * k) + 1) := by omega

/-- No two triples in `classAPalettes` are disjoint in `Fin 6`. -/
lemma classAPalettes_no_disjoint_pair :
    ∀ p ∈ classAPalettes, ∀ q ∈ classAPalettes,
      p.1 = q.1 ∨ p.1 = q.2.1 ∨ p.1 = q.2.2 ∨
      p.2.1 = q.1 ∨ p.2.1 = q.2.1 ∨ p.2.1 = q.2.2 ∨
      p.2.2 = q.1 ∨ p.2.2 = q.2.1 ∨ p.2.2 = q.2.2 := by
  decide +kernel

/-- Helper: two color-disjoint rainbow triangles in `w6BlowCol` must hit a repair edge. -/
private lemma two_disjoint_rain_tri_hits_repair {k : ℕ}
    (x1 y1 z1 x2 y2 z2 : W6Vert k)
    (h12 : w6BlowCol x1 y1 ≠ w6BlowCol x1 z1)
    (h13 : w6BlowCol x1 y1 ≠ w6BlowCol y1 z1)
    (h23 : w6BlowCol x1 z1 ≠ w6BlowCol y1 z1)
    (h45 : w6BlowCol x2 y2 ≠ w6BlowCol x2 z2)
    (h46 : w6BlowCol x2 y2 ≠ w6BlowCol y2 z2)
    (h56 : w6BlowCol x2 z2 ≠ w6BlowCol y2 z2)
    (hdj : ∀ a ∈ ({w6BlowCol x1 y1, w6BlowCol x1 z1, w6BlowCol y1 z1} : Finset (Fin 6)),
           a ∉ ({w6BlowCol x2 y2, w6BlowCol x2 z2, w6BlowCol y2 z2} : Finset (Fin 6))) :
    isW6Repair x1 y1 ∨ isW6Repair x1 z1 ∨ isW6Repair y1 z1 ∨
    isW6Repair x2 y2 ∨ isW6Repair x2 z2 ∨ isW6Repair y2 z2 := by
  by_contra h
  push Not at h
  rcases h with ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩
  cases x1 with
  | none => exact hr1 trivial
  | some p1 => cases y1 with
    | none => exact hr1 trivial
    | some q1 => cases z1 with
      | none => exact hr2 trivial
      | some r1 => cases x2 with
        | none => exact hr4 trivial
        | some p2 => cases y2 with
          | none => exact hr4 trivial
          | some q2 => cases z2 with
            | none => exact hr5 trivial
            | some r2 =>
              rcases p1 with ⟨u1, a1⟩; rcases q1 with ⟨v1, b1⟩; rcases r1 with ⟨w1, c1⟩
              rcases p2 with ⟨u2, a2⟩; rcases q2 with ⟨v2, b2⟩; rcases r2 with ⟨w2, c2⟩
              simp only [w6BlowCol_eq_w6Color_of_not_repair hr1, w6BlowCol_eq_w6Color_of_not_repair hr2,
                  w6BlowCol_eq_w6Color_of_not_repair hr3, w6BlowCol_eq_w6Color_of_not_repair hr4,
                  w6BlowCol_eq_w6Color_of_not_repair hr5, w6BlowCol_eq_w6Color_of_not_repair hr6]
                  at h12 h13 h23 h45 h46 h56 hdj
              have hA1 := w6_in_classA u1 v1 w1 h12 h13 h23
              have hA2 := w6_in_classA u2 v2 w2 h45 h46 h56
              have hmem_s3 : ∀ a b c : Fin 6,
                  (sort3 a b c).1 ∈ ({a, b, c} : Finset (Fin 6)) ∧
                  (sort3 a b c).2.1 ∈ ({a, b, c} : Finset (Fin 6)) ∧
                  (sort3 a b c).2.2 ∈ ({a, b, c} : Finset (Fin 6)) := by
                intro a b c
                unfold sort3
                simp only [Finset.mem_insert, Finset.mem_singleton]
                split_ifs <;> simp
              have m1 := hmem_s3 (w6Color u1 v1) (w6Color u1 w1) (w6Color v1 w1)
              have m2 := hmem_s3 (w6Color u2 v2) (w6Color u2 w2) (w6Color v2 w2)
              rcases classAPalettes_no_disjoint_pair _ hA1 _ hA2 with
                he | he | he | he | he | he | he | he | he
              · exact hdj _ m1.1 (he ▸ m2.1)
              · exact hdj _ m1.1 (he ▸ m2.2.1)
              · exact hdj _ m1.1 (he ▸ m2.2.2)
              · exact hdj _ m1.2.1 (he ▸ m2.1)
              · exact hdj _ m1.2.1 (he ▸ m2.2.1)
              · exact hdj _ m1.2.1 (he ▸ m2.2.2)
              · exact hdj _ m1.2.2 (he ▸ m2.1)
              · exact hdj _ m1.2.2 (he ▸ m2.2.1)
              · exact hdj _ m1.2.2 (he ▸ m2.2.2)

/-- General upper bound: if every rainbow embedding of a `6`-edge graph `H` on `Fin v`
into `w6BlowCol` hits a repair edge, then `#(rainbowEmbeddings (w6BlowupColoring k hk) H) ≤ 48 * n^(v-1)`. -/
private lemma card_rainbowEmbeddings_w6_le {k v : ℕ} (hk : 1 ≤ k) (hv : 2 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (he : H.edgeFinset.card = 6)
    (hhits : ∀ g : Fin v → W6Vert k,
      (∀ u₁ v₁ u₂ v₂ : Fin v, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
        w6BlowCol (g u₁) (g v₁) = w6BlowCol (g u₂) (g v₂) → s(u₁, v₁) = s(u₂, v₂)) →
      ∃ u w : Fin v, H.Adj u w ∧ isW6Repair (g u) (g w)) :
    (rainbowEmbeddings (w6BlowupColoring k hk) H).card ≤
      48 * (6 * (2 * k) + 1) ^ (v - 1) := by
  let n := 6 * (2 * k) + 1
  let eV : W6Vert k ≃ Fin n := Fintype.equivFinOfCardEq (card_W6Vert k)
  let R : Finset (W6Vert k × W6Vert k) := Finset.univ.filter (fun p => isW6Repair p.1 p.2)
  let E_ord : Finset (Fin v × Fin v) := Finset.univ.filter (fun p => H.Adj p.1 p.2)
  have hcov : (rainbowEmbeddings (w6BlowupColoring k hk) H).card ≤
      ∑ uw ∈ E_ord, ∑ p ∈ R,
        (Finset.univ.filter (fun g : Fin v → W6Vert k => g uw.1 = p.1 ∧ g uw.2 = p.2)).card := by
    have hmap : (rainbowEmbeddings (w6BlowupColoring k hk) H).card =
        ((rainbowEmbeddings (w6BlowupColoring k hk) H).image (fun f u => eV.symm (f u))).card := by
      symm; exact Finset.card_image_of_injective _ fun f₁ f₂ h =>
        funext fun u => eV.symm.injective (congrFun h u)
    rw [hmap]
    let bigU : Finset (Fin v → W6Vert k) :=
      E_ord.biUnion fun uw => R.biUnion fun p =>
        Finset.univ.filter (fun g : Fin v → W6Vert k => g uw.1 = p.1 ∧ g uw.2 = p.2)
    have hsub : (rainbowEmbeddings (w6BlowupColoring k hk) H).image (fun f u => eV.symm (f u)) ⊆ bigU := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
      have hrain := (Finset.mem_filter.mp hf).2.2
      rcases hhits (fun u => eV.symm (f u)) hrain with ⟨u, w, huw, hrep⟩
      exact Finset.mem_biUnion.mpr ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩,
        Finset.mem_biUnion.mpr ⟨(eV.symm (f u), eV.symm (f w)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep⟩, by simp⟩⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
  have hfib : ∀ uw ∈ E_ord, ∀ p ∈ R,
      (Finset.univ.filter (fun g : Fin v → W6Vert k => g uw.1 = p.1 ∧ g uw.2 = p.2)).card ≤
        n ^ (v - 2) := by
    intro uw huw p _
    have hne : uw.1 ≠ uw.2 := H.ne_of_adj (Finset.mem_filter.mp huw).2
    let rem : Finset (Fin v) := (Finset.univ.erase uw.1).erase uw.2
    have hrem : rem.card = v - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hle : (Finset.univ.filter (fun g : Fin v → W6Vert k => g uw.1 = p.1 ∧ g uw.2 = p.2)).card ≤
        Fintype.card ({x : Fin v // x ∈ rem} → W6Vert k) := by
      refine Finset.card_le_card_of_injOn (fun g x => g x.1) (fun _ _ => Finset.mem_univ _) ?_
      intro g₁ hg₁ g₂ hg₂ heq
      have h1 := (Finset.mem_filter.mp hg₁).2
      have h2 := (Finset.mem_filter.mp hg₂).2
      funext u
      by_cases hu1 : u = uw.1
      · rw [hu1, h1.1, h2.1]
      · by_cases hu2 : u = uw.2
        · rw [hu2, h1.2, h2.2]
        · exact congrFun heq ⟨u, Finset.mem_erase.mpr ⟨hu2, Finset.mem_erase.mpr ⟨hu1, Finset.mem_univ _⟩⟩⟩
    exact hle.trans (by simp [hrem, n])
  have hE_card : E_ord.card = 12 := by
    have h := H.sum_degrees_eq_twice_card_edges
    have hsum : E_ord.card = ∑ u : Fin v, H.degree u := by
      have : E_ord = Finset.univ.biUnion fun u => (Finset.univ.filter (H.Adj u)).image (fun w => (u, w)) := by
        ext ⟨u, w⟩; simp [E_ord]
      rw [this, Finset.card_biUnion (fun u1 _ u2 _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
        exact hne (congrArg Prod.fst h2').symm)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), SimpleGraph.degree]
      congr 1; ext w; simp
    rw [hsum, h, he]
  have hR_le : R.card ≤ 4 * n := card_w6Repair_le k
  calc (rainbowEmbeddings (w6BlowupColoring k hk) H).card
      ≤ ∑ uw ∈ E_ord, ∑ p ∈ R, n ^ (v - 2) :=
          hcov.trans (Finset.sum_le_sum fun uw huw => Finset.sum_le_sum fun p hp => hfib uw huw p hp)
    _ = E_ord.card * (R.card * n ^ (v - 2)) := by simp [Finset.sum_const, smul_eq_mul]
    _ = 12 * (R.card * n ^ (v - 2)) := by rw [hE_card]
    _ ≤ 12 * ((4 * n) * n ^ (v - 2)) := Nat.mul_le_mul_left 12 (Nat.mul_le_mul_right _ hR_le)
    _ = 48 * (n * n ^ (v - 2)) := by ring
    _ = 48 * n ^ (v - 1) := by rw [← pow_succ', show v - 2 + 1 = v - 1 by omega]

theorem card_rainbowEmbeddings_w6Blowup_Bowtie_le (k : ℕ) (hk : 1 ≤ k) :
    (rainbowEmbeddings (w6BlowupColoring k hk) graphBowtie).card ≤
      48 * (6 * (2 * k) + 1) ^ 4 := by
  refine card_rainbowEmbeddings_w6_le hk (by decide) graphBowtie card_edges_Bowtie fun g hrain => ?_
  have hne : ∀ u1 v1 u2 v2 : Fin 5, graphBowtie.Adj u1 v1 → graphBowtie.Adj u2 v2 →
      s(u1, v1) ≠ s(u2, v2) → w6BlowCol (g u1) (g v1) ≠ w6BlowCol (g u2) (g v2) :=
    fun u1 v1 u2 v2 h1 h2 hs hc => hs (hrain u1 v1 u2 v2 h1 h2 hc)
  have hhit := two_disjoint_rain_tri_hits_repair (g 0) (g 1) (g 2) (g 0) (g 3) (g 4)
    (hne 0 1 0 2 (by decide) (by decide) (by decide))
    (hne 0 1 1 2 (by decide) (by decide) (by decide))
    (hne 0 2 1 2 (by decide) (by decide) (by decide))
    (hne 0 3 0 4 (by decide) (by decide) (by decide))
    (hne 0 3 3 4 (by decide) (by decide) (by decide))
    (hne 0 4 3 4 (by decide) (by decide) (by decide))
    (by
      intro a ha1 ha2
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2
      rcases ha1 with rfl | rfl | rfl <;> rcases ha2 with h | h | h
      · exact hne 0 1 0 3 (by decide) (by decide) (by decide) h
      · exact hne 0 1 0 4 (by decide) (by decide) (by decide) h
      · exact hne 0 1 3 4 (by decide) (by decide) (by decide) h
      · exact hne 0 2 0 3 (by decide) (by decide) (by decide) h
      · exact hne 0 2 0 4 (by decide) (by decide) (by decide) h
      · exact hne 0 2 3 4 (by decide) (by decide) (by decide) h
      · exact hne 1 2 0 3 (by decide) (by decide) (by decide) h
      · exact hne 1 2 0 4 (by decide) (by decide) (by decide) h
      · exact hne 1 2 3 4 (by decide) (by decide) (by decide) h)
  rcases hhit with h | h | h | h | h | h
  · exact ⟨0, 1, by decide, h⟩
  · exact ⟨0, 2, by decide, h⟩
  · exact ⟨1, 2, by decide, h⟩
  · exact ⟨0, 3, by decide, h⟩
  · exact ⟨0, 4, by decide, h⟩
  · exact ⟨3, 4, by decide, h⟩

theorem card_rainbowEmbeddings_w6Blowup_2K3_le (k : ℕ) (hk : 1 ≤ k) :
    (rainbowEmbeddings (w6BlowupColoring k hk) graph2K3).card ≤
      48 * (6 * (2 * k) + 1) ^ 5 := by
  refine card_rainbowEmbeddings_w6_le hk (by decide) graph2K3 card_edges_2K3 fun g hrain => ?_
  have hne : ∀ u1 v1 u2 v2 : Fin 6, graph2K3.Adj u1 v1 → graph2K3.Adj u2 v2 →
      s(u1, v1) ≠ s(u2, v2) → w6BlowCol (g u1) (g v1) ≠ w6BlowCol (g u2) (g v2) :=
    fun u1 v1 u2 v2 h1 h2 hs hc => hs (hrain u1 v1 u2 v2 h1 h2 hc)
  have hhit := two_disjoint_rain_tri_hits_repair (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)
    (hne 0 1 0 2 (by decide) (by decide) (by decide))
    (hne 0 1 1 2 (by decide) (by decide) (by decide))
    (hne 0 2 1 2 (by decide) (by decide) (by decide))
    (hne 3 4 3 5 (by decide) (by decide) (by decide))
    (hne 3 4 4 5 (by decide) (by decide) (by decide))
    (hne 3 5 4 5 (by decide) (by decide) (by decide))
    (by
      intro a ha1 ha2
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2
      rcases ha1 with rfl | rfl | rfl <;> rcases ha2 with h | h | h
      · exact hne 0 1 3 4 (by decide) (by decide) (by decide) h
      · exact hne 0 1 3 5 (by decide) (by decide) (by decide) h
      · exact hne 0 1 4 5 (by decide) (by decide) (by decide) h
      · exact hne 0 2 3 4 (by decide) (by decide) (by decide) h
      · exact hne 0 2 3 5 (by decide) (by decide) (by decide) h
      · exact hne 0 2 4 5 (by decide) (by decide) (by decide) h
      · exact hne 1 2 3 4 (by decide) (by decide) (by decide) h
      · exact hne 1 2 3 5 (by decide) (by decide) (by decide) h
      · exact hne 1 2 4 5 (by decide) (by decide) (by decide) h)
  rcases hhit with h | h | h | h | h | h
  · exact ⟨0, 1, by decide, h⟩
  · exact ⟨0, 2, by decide, h⟩
  · exact ⟨1, 2, by decide, h⟩
  · exact ⟨3, 4, by decide, h⟩
  · exact ⟨3, 5, by decide, h⟩
  · exact ⟨4, 5, by decide, h⟩

/-- **Exact `m = 6` Zero-Density Barrier for `Bowtie` (`W_6` blowup):**
rules out ALL positive-density (Flag Algebra `OPT > 0`) proofs for `Bowtie` at `m = 6`! -/
theorem not_hasPositiveRainbowDensityAt_Bowtie_m6 :
    ¬ HasPositiveRainbowDensityAt graphBowtie 6 := by
  rintro ⟨ε, hε, t₀, hbound⟩
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (48 / ε)
  let k' := max (max t₀ 1) k
  have hk1 : 1 ≤ k' := le_trans (le_max_right t₀ 1) (le_max_left _ _)
  have ht : t₀ ≤ 2 * k' := by omega
  have hlb := hbound (2 * k') ht (w6BlowupColoring k' hk1)
  have hub : ((rainbowEmbeddings (w6BlowupColoring k' hk1) graphBowtie).card : ℝ) ≤
      48 * ((6 * (2 * k') + 1 : ℕ) : ℝ) ^ 4 := by
    exact_mod_cast card_rainbowEmbeddings_w6Blowup_Bowtie_le k' hk1
  have hcomb : ε * ((6 * (2 * k') + 1 : ℕ) : ℝ) ^ 5 ≤ 48 * ((6 * (2 * k') + 1 : ℕ) : ℝ) ^ 4 :=
    hlb.trans hub
  have hpos : (0 : ℝ) < ((6 * (2 * k') + 1 : ℕ) : ℝ) ^ 4 := by positivity
  have hlin : ε * ((6 * (2 * k') + 1 : ℕ) : ℝ) ≤ 48 := by
    have : (ε * ((6 * (2 * k') + 1 : ℕ) : ℝ)) * ((6 * (2 * k') + 1 : ℕ) : ℝ) ^ 4 ≤
        48 * ((6 * (2 * k') + 1 : ℕ) : ℝ) ^ 4 := by
      calc _ = ε * ((6 * (2 * k') + 1 : ℕ) : ℝ) ^ 5 := by ring
        _ ≤ _ := hcomb
    exact le_of_mul_le_mul_right this hpos
  have hbig : 48 < ε * ((6 * (2 * k') + 1 : ℕ) : ℝ) := by
    have hk_r : (k : ℝ) ≤ (k' : ℝ) := by exact_mod_cast le_max_right _ _
    have hn_gt : (k : ℝ) < ((6 * (2 * k') + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := (div_lt_iff₀ hε).mp (lt_trans hk_gt hn_gt)
    linarith
  linarith

private lemma not_hasPosDens_of_edgeCard {v m : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hm : H.edgeFinset.card = m) (hnot : ¬ HasPositiveRainbowDensityAt H m) :
    ¬ HasPositiveRainbowDensity H := by
  rw [HasPositiveRainbowDensity, hm]
  exact hnot

theorem not_hasPositiveRainbowDensity_Bowtie :
    ¬ HasPositiveRainbowDensity graphBowtie :=
  not_hasPosDens_of_edgeCard graphBowtie card_edges_Bowtie not_hasPositiveRainbowDensityAt_Bowtie_m6

/-- **Exact `m = 6` Zero-Density Barrier for `2K_3` (`W_6` blowup):** -/
theorem not_hasPositiveRainbowDensityAt_2K3_m6 :
    ¬ HasPositiveRainbowDensityAt graph2K3 6 := by
  rintro ⟨ε, hε, t₀, hbound⟩
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (48 / ε)
  let k' := max (max t₀ 1) k
  have hk1 : 1 ≤ k' := le_trans (le_max_right t₀ 1) (le_max_left _ _)
  have ht : t₀ ≤ 2 * k' := by omega
  have hlb := hbound (2 * k') ht (w6BlowupColoring k' hk1)
  have hub : ((rainbowEmbeddings (w6BlowupColoring k' hk1) graph2K3).card : ℝ) ≤
      48 * ((6 * (2 * k') + 1 : ℕ) : ℝ) ^ 5 := by
    exact_mod_cast card_rainbowEmbeddings_w6Blowup_2K3_le k' hk1
  have hcomb : ε * ((6 * (2 * k') + 1 : ℕ) : ℝ) ^ 6 ≤ 48 * ((6 * (2 * k') + 1 : ℕ) : ℝ) ^ 5 :=
    hlb.trans hub
  have hpos : (0 : ℝ) < ((6 * (2 * k') + 1 : ℕ) : ℝ) ^ 5 := by positivity
  have hlin : ε * ((6 * (2 * k') + 1 : ℕ) : ℝ) ≤ 48 := by
    have : (ε * ((6 * (2 * k') + 1 : ℕ) : ℝ)) * ((6 * (2 * k') + 1 : ℕ) : ℝ) ^ 5 ≤
        48 * ((6 * (2 * k') + 1 : ℕ) : ℝ) ^ 5 := by
      calc _ = ε * ((6 * (2 * k') + 1 : ℕ) : ℝ) ^ 6 := by ring
        _ ≤ _ := hcomb
    exact le_of_mul_le_mul_right this hpos
  have hbig : 48 < ε * ((6 * (2 * k') + 1 : ℕ) : ℝ) := by
    have hk_r : (k : ℝ) ≤ (k' : ℝ) := by exact_mod_cast le_max_right _ _
    have hn_gt : (k : ℝ) < ((6 * (2 * k') + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := (div_lt_iff₀ hε).mp (lt_trans hk_gt hn_gt)
    linarith
  linarith

theorem not_hasPositiveRainbowDensity_2K3 :
    ¬ HasPositiveRainbowDensity graph2K3 :=
  not_hasPosDens_of_edgeCard graph2K3 card_edges_2K3 not_hasPositiveRainbowDensityAt_2K3_m6

/-- Helper: `f2_3_lexPow k` rules out positive rainbow density at `m = 7`. -/
private lemma not_pos_dens_m7_of_f23 {v : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hno : ∀ k : ℕ, ¬ HasRainbow (f2_3_lexPow k) H) :
    ¬ HasPositiveRainbowDensityAt H 7 := by
  rintro ⟨ε, hε, t₀, hb⟩
  have ht : t₀ ≤ t_f23 t₀ := le_trans (Nat.le_succ t₀) (t_f23_ge_succ t₀)
  let c₀ : BalancedColoring (7 * t_f23 t₀ + 1) 7 (t_f23 t₀) := {
    color := fun i j => (f2_3_lexPow t₀).color
      (Fin.cast (pow8_eq_f23 t₀).symm i) (Fin.cast (pow8_eq_f23 t₀).symm j)
    symm := fun i j => (f2_3_lexPow t₀).symm _ _
    deg_eq := fun i col => by
      have hbij : (Finset.univ.filter (fun j : Fin (7 * t_f23 t₀ + 1) =>
          j ≠ i ∧ (f2_3_lexPow t₀).color (Fin.cast (pow8_eq_f23 t₀).symm i)
            (Fin.cast (pow8_eq_f23 t₀).symm j) = col)).card =
          (Finset.univ.filter (fun j : Fin (8 ^ (t₀ + 1)) =>
          j ≠ Fin.cast (pow8_eq_f23 t₀).symm i ∧
            (f2_3_lexPow t₀).color (Fin.cast (pow8_eq_f23 t₀).symm i) j = col)).card := by
        refine Finset.card_bij (fun j _ => Fin.cast (pow8_eq_f23 t₀).symm j) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨fun h => hj.1 (Fin.cast_injective _ h), hj.2⟩
        · intro j1 _ j2 _ h; exact Fin.cast_injective _ h
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨Fin.cast (pow8_eq_f23 t₀) j, by
            simp [hj.2, show Fin.cast (pow8_eq_f23 t₀) j ≠ i from fun h =>
              hj.1 (by rw [← h]; simp)], by simp⟩
      rw [hbij]; exact (f2_3_lexPow t₀).deg_eq _ col
  }
  have hlb := hb (t_f23 t₀) ht c₀
  have hemp : rainbowEmbeddings c₀ H = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨hinj, hrain⟩
    exact hno t₀ ⟨⟨fun i => Fin.cast (pow8_eq_f23 t₀).symm (f i),
        (Fin.cast_injective _).comp hinj⟩,
      fun u₁ v₁ u₂ v₂ h1 h2 hc => hrain u₁ v₁ u₂ v₂ h1 h2 hc⟩
  rw [hemp] at hlb
  have hpos : (0 : ℝ) < ε * ((7 * t_f23 t₀ + 1 : ℕ) : ℝ) ^ v := by positivity
  simp only [Finset.card_empty, Nat.cast_zero] at hlb
  linarith

/-- **Unified `m ∈ {6, 7, 8}` Zero-Density Theorem for `Bowtie`:**
`Bowtie` has ZERO positive rainbow density at ALL three palette sizes `m = 6, 7, 8`! -/
theorem bowtie_zero_density_m6_m7_m8 :
    ¬ HasPositiveRainbowDensityAt graphBowtie 6 ∧
    ¬ HasPositiveRainbowDensityAt graphBowtie 7 ∧
    ¬ HasPositiveRainbowDensityAt graphBowtie 8 :=
  ⟨not_hasPositiveRainbowDensityAt_Bowtie_m6,
   not_pos_dens_m7_of_f23 graphBowtie f2_3_lexPow_no_Bowtie,
   not_hasPositiveRainbowDensityAt_Bowtie_m8⟩

/-- **Unified `m ∈ {6, 7, 8}` Zero-Density Theorem for `2K_3`:** -/
theorem twoK3_zero_density_m6_m7_m8 :
    ¬ HasPositiveRainbowDensityAt graph2K3 6 ∧
    ¬ HasPositiveRainbowDensityAt graph2K3 7 ∧
    ¬ HasPositiveRainbowDensityAt graph2K3 8 :=
  ⟨not_hasPositiveRainbowDensityAt_2K3_m6,
   not_pos_dens_m7_of_f23 graph2K3 f2_3_lexPow_no_2K3,
   not_hasPositiveRainbowDensityAt_2K3_m8⟩

/-- Reusable Bowtie rainbow builder from 5 distinct vertices with 6 distinct edge colors. -/
private lemma bowtie_of_five {n t : ℕ} (c : BalancedColoring n 6 t)
    (v0 v1 v2 v3 v4 : Fin n)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
    (c01_02 : c.color v0 v1 ≠ c.color v0 v2) (c01_12 : c.color v0 v1 ≠ c.color v1 v2)
    (c01_03 : c.color v0 v1 ≠ c.color v0 v3) (c01_04 : c.color v0 v1 ≠ c.color v0 v4)
    (c01_34 : c.color v0 v1 ≠ c.color v3 v4)
    (c02_12 : c.color v0 v2 ≠ c.color v1 v2) (c02_03 : c.color v0 v2 ≠ c.color v0 v3)
    (c02_04 : c.color v0 v2 ≠ c.color v0 v4) (c02_34 : c.color v0 v2 ≠ c.color v3 v4)
    (c12_03 : c.color v1 v2 ≠ c.color v0 v3) (c12_04 : c.color v1 v2 ≠ c.color v0 v4)
    (c12_34 : c.color v1 v2 ≠ c.color v3 v4)
    (c03_04 : c.color v0 v3 ≠ c.color v0 v4) (c03_34 : c.color v0 v3 ≠ c.color v3 v4)
    (c04_34 : c.color v0 v4 ≠ c.color v3 v4) :
    HasRainbow c graphBowtie := by
  let f : Fin 5 → Fin n | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢
    all_goals first
      | rfl | exact (h01 hij).elim | exact (h01 hij.symm).elim
      | exact (h02 hij).elim | exact (h02 hij.symm).elim | exact (h03 hij).elim | exact (h03 hij.symm).elim
      | exact (h04 hij).elim | exact (h04 hij.symm).elim | exact (h12 hij).elim | exact (h12 hij.symm).elim
      | exact (h13 hij).elim | exact (h13 hij.symm).elim | exact (h14 hij).elim | exact (h14 hij.symm).elim
      | exact (h23 hij).elim | exact (h23 hij.symm).elim | exact (h24 hij).elim | exact (h24 hij.symm).elim
      | exact (h34 hij).elim | exact (h34 hij.symm).elim
  have hcanon : ∀ (i j : Fin 5), graphBowtie.Adj i j →
      (s(i, j) = s(0, 1) ∧ c.color (f i) (f j) = c.color v0 v1) ∨
      (s(i, j) = s(0, 2) ∧ c.color (f i) (f j) = c.color v0 v2) ∨
      (s(i, j) = s(1, 2) ∧ c.color (f i) (f j) = c.color v1 v2) ∨
      (s(i, j) = s(0, 3) ∧ c.color (f i) (f j) = c.color v0 v3) ∨
      (s(i, j) = s(0, 4) ∧ c.color (f i) (f j) = c.color v0 v4) ∨
      (s(i, j) = s(3, 4) ∧ c.color (f i) (f j) = c.color v3 v4) := by
    intro i j hij
    have e01 : c.color v0 v1 = c.color v0 v1 := rfl
    have e10 : c.color v1 v0 = c.color v0 v1 := c.symm v1 v0
    have e02 : c.color v0 v2 = c.color v0 v2 := rfl
    have e20 : c.color v2 v0 = c.color v0 v2 := c.symm v2 v0
    have e12 : c.color v1 v2 = c.color v1 v2 := rfl
    have e21 : c.color v2 v1 = c.color v1 v2 := c.symm v2 v1
    have e03 : c.color v0 v3 = c.color v0 v3 := rfl
    have e30 : c.color v3 v0 = c.color v0 v3 := c.symm v3 v0
    have e04 : c.color v0 v4 = c.color v0 v4 := rfl
    have e40 : c.color v4 v0 = c.color v0 v4 := c.symm v4 v0
    have e34 : c.color v3 v4 = c.color v3 v4 := rfl
    have e43 : c.color v4 v3 = c.color v3 v4 := c.symm v4 v3
    fin_cases i <;> fin_cases j <;> try (exact absurd hij (by decide))
    · exact Or.inl ⟨by decide, e01⟩
    · exact Or.inr (Or.inl ⟨by decide, e02⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, e03⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, e04⟩))))
    · exact Or.inl ⟨by decide, e10⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by decide, e12⟩))
    · exact Or.inr (Or.inl ⟨by decide, e20⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by decide, e21⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, e30⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, e34⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, e40⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, e43⟩))))
  refine ⟨⟨f, hfinj⟩, ?_⟩
  intro i1 j1 i2 j2 hi1 hi2 hc
  rcases hcanon i1 j1 hi1 with ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ <;>
  rcases hcanon i2 j2 hi2 with ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩
  all_goals first
    | exact s1.trans s2.symm
    | (change c.color (f i1) (f j1) = c.color (f i2) (f j2) at hc; rw [e1, e2] at hc;
       first
        | exact (c01_02 hc).elim | exact (c01_02 hc.symm).elim | exact (c01_12 hc).elim | exact (c01_12 hc.symm).elim
        | exact (c01_03 hc).elim | exact (c01_03 hc.symm).elim | exact (c01_04 hc).elim | exact (c01_04 hc.symm).elim
        | exact (c01_34 hc).elim | exact (c01_34 hc.symm).elim | exact (c02_12 hc).elim | exact (c02_12 hc.symm).elim
        | exact (c02_03 hc).elim | exact (c02_03 hc.symm).elim | exact (c02_04 hc).elim | exact (c02_04 hc.symm).elim
        | exact (c02_34 hc).elim | exact (c02_34 hc.symm).elim | exact (c12_03 hc).elim | exact (c12_03 hc.symm).elim
        | exact (c12_04 hc).elim | exact (c12_04 hc.symm).elim | exact (c12_34 hc).elim | exact (c12_34 hc.symm).elim
        | exact (c03_04 hc).elim | exact (c03_04 hc.symm).elim | exact (c03_34 hc).elim | exact (c03_34 hc.symm).elim
        | exact (c04_34 hc).elim | exact (c04_34 hc.symm).elim)

/-- **Constructive 1-Repair-Edge Rainbow `Bowtie` in `w6BlowupColoring k` (`∀ k ≥ 1`).** -/
theorem w6Blowup_hasRainbow_Bowtie (k : ℕ) (hk : 1 ≤ k) :
    HasRainbow (w6BlowupColoring k hk) graphBowtie := by
  let eV : W6Vert k ≃ Fin (6 * (2 * k) + 1) := Fintype.equivFinOfCardEq (card_W6Vert k)
  let a0 : Fin (2 * k) := ⟨0, by omega⟩
  let a1 : Fin (2 * k) := ⟨1, by omega⟩
  have h01 : a0 ≠ a1 := by intro h; have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
  have hmp0 : matchPartner a0 = a1 := by unfold matchPartner; simp [a0, a1]
  have he : ∀ x y : W6Vert k, (w6BlowupColoring k hk).color (eV x) (eV y) = w6BlowCol x y := by
    intro x y; change w6BlowCol (eV.symm (eV x)) (eV.symm (eV y)) = _; simp
  let v0 := eV (some (0, a0)); let v1 := eV (some (1, a0)); let v2 := eV (some (2, a0))
  let v3 := eV (some (1, a1)); let v4 := eV (some (4, a0))
  have e01 : (w6BlowupColoring k hk).color v0 v1 = 3 := by rw [he]; simp [w6BlowCol, blockPair]
  have e02 : (w6BlowupColoring k hk).color v0 v2 = 2 := by rw [he]; simp [w6BlowCol, blockPair]; decide
  have e12 : (w6BlowupColoring k hk).color v1 v2 = 5 := by rw [he]; simp [w6BlowCol, blockPair]; decide
  have e03 : (w6BlowupColoring k hk).color v0 v3 = 0 := by rw [he]; simp [w6BlowCol, blockPair, h01]; decide
  have e04 : (w6BlowupColoring k hk).color v0 v4 = 1 := by rw [he]; simp [w6BlowCol, blockPair]; decide
  have e34 : (w6BlowupColoring k hk).color v3 v4 = 4 := by rw [he]; simp [w6BlowCol, blockPair]; decide
  refine bowtie_of_five (w6BlowupColoring k hk) v0 v1 v2 v3 v4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (intro h; have := eV.injective h; simp [h01, h01.symm] at this)
    | (rw [e01, e02]; decide) | (rw [e01, e12]; decide) | (rw [e01, e03]; decide)
    | (rw [e01, e04]; decide) | (rw [e01, e34]; decide) | (rw [e02, e12]; decide)
    | (rw [e02, e03]; decide) | (rw [e02, e04]; decide) | (rw [e02, e34]; decide)
    | (rw [e12, e03]; decide) | (rw [e12, e04]; decide) | (rw [e12, e34]; decide)
    | (rw [e03, e04]; decide) | (rw [e03, e34]; decide) | (rw [e04, e34]; decide)

/-- **Constructive 1-Repair-Edge Rainbow `2K_3` in `w6BlowupColoring k` (`∀ k ≥ 2`).** -/
theorem w6Blowup_hasRainbow_2K3 (k : ℕ) (hk : 2 ≤ k) :
    HasRainbow (w6BlowupColoring k (by omega)) graph2K3 := by
  let eV : W6Vert k ≃ Fin (6 * (2 * k) + 1) := Fintype.equivFinOfCardEq (card_W6Vert k)
  let a0 : Fin (2 * k) := ⟨0, by omega⟩
  let a1 : Fin (2 * k) := ⟨1, by omega⟩
  let a2 : Fin (2 * k) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := by intro h; have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
  have h02 : a0 ≠ a2 := by intro h; have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
  have h12 : a1 ≠ a2 := by intro h; have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
  have he : ∀ x y : W6Vert k, (w6BlowupColoring k (by omega)).color (eV x) (eV y) = w6BlowCol x y := by
    intro x y; change w6BlowCol (eV.symm (eV x)) (eV.symm (eV y)) = _; simp
  let g : Fin 6 → W6Vert k
    | 0 => some (0, a0) | 1 => some (1, a0) | 2 => some (2, a0)
    | 3 => some (0, a1) | 4 => some (1, a2) | 5 => some (4, a0)
  have hginj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [g, h01, h01.symm, h02, h02.symm, h12, h12.symm] at hij ⊢
  have e01 : w6BlowCol (g 0) (g 1) = 3 := by simp [g, w6BlowCol, blockPair]
  have e02 : w6BlowCol (g 0) (g 2) = 2 := by simp [g, w6BlowCol, blockPair]; decide
  have e12 : w6BlowCol (g 1) (g 2) = 5 := by simp [g, w6BlowCol, blockPair]; decide
  have e34 : w6BlowCol (g 3) (g 4) = 0 := by simp [g, w6BlowCol, blockPair, h12]; decide
  have e35 : w6BlowCol (g 3) (g 5) = 1 := by simp [g, w6BlowCol, blockPair]; decide
  have e45 : w6BlowCol (g 4) (g 5) = 4 := by simp [g, w6BlowCol, blockPair]; decide
  have hcanon : ∀ (i j : Fin 6), graph2K3.Adj i j →
      (s(i, j) = s(0, 1) ∧ w6BlowCol (g i) (g j) = 3) ∨
      (s(i, j) = s(0, 2) ∧ w6BlowCol (g i) (g j) = 2) ∨
      (s(i, j) = s(1, 2) ∧ w6BlowCol (g i) (g j) = 5) ∨
      (s(i, j) = s(3, 4) ∧ w6BlowCol (g i) (g j) = 0) ∨
      (s(i, j) = s(3, 5) ∧ w6BlowCol (g i) (g j) = 1) ∨
      (s(i, j) = s(4, 5) ∧ w6BlowCol (g i) (g j) = 4) := by
    intro i j hij
    have e10 : w6BlowCol (g 1) (g 0) = 3 := by rw [w6BlowCol_symm]; exact e01
    have e20 : w6BlowCol (g 2) (g 0) = 2 := by rw [w6BlowCol_symm]; exact e02
    have e21 : w6BlowCol (g 2) (g 1) = 5 := by rw [w6BlowCol_symm]; exact e12
    have e43 : w6BlowCol (g 4) (g 3) = 0 := by rw [w6BlowCol_symm]; exact e34
    have e53 : w6BlowCol (g 5) (g 3) = 1 := by rw [w6BlowCol_symm]; exact e35
    have e54 : w6BlowCol (g 5) (g 4) = 4 := by rw [w6BlowCol_symm]; exact e45
    fin_cases i <;> fin_cases j <;> try (exact absurd hij (by decide))
    · exact Or.inl ⟨by decide, e01⟩
    · exact Or.inr (Or.inl ⟨by decide, e02⟩)
    · exact Or.inl ⟨by decide, e10⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by decide, e12⟩))
    · exact Or.inr (Or.inl ⟨by decide, e20⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by decide, e21⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, e34⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, e35⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, e43⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, e45⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, e53⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, e54⟩))))
  refine ⟨⟨fun i => eV (g i), eV.injective.comp hginj⟩, ?_⟩
  intro u1 v1 u2 v2 h1 h2 hc
  change (w6BlowupColoring k (by omega)).color (eV (g u1)) (eV (g v1)) =
         (w6BlowupColoring k (by omega)).color (eV (g u2)) (eV (g v2)) at hc
  rw [he, he] at hc
  rcases hcanon u1 v1 h1 with ⟨s1, c1⟩ | ⟨s1, c1⟩ | ⟨s1, c1⟩ | ⟨s1, c1⟩ | ⟨s1, c1⟩ | ⟨s1, c1⟩ <;>
  rcases hcanon u2 v2 h2 with ⟨s2, c2⟩ | ⟨s2, c2⟩ | ⟨s2, c2⟩ | ⟨s2, c2⟩ | ⟨s2, c2⟩ | ⟨s2, c2⟩ <;>
  (rw [c1, c2] at hc) <;> first | exact s1.trans s2.symm | (exfalso; revert hc; decide)

/-! ### Section 3: Finite `W_6` Compatibility, 8-Bijection Rigidity & 48 Explosive Templates -/

/-- Whether two colors `(c1, c2, c3)` are pairwise distinct and have a complementary
rainbow triangle visible at `u` inside `w6Color`. -/
def hasCompPalAt (u c1 c2 c3 : Fin 6) : Bool :=
  (c1 != c2) && (c1 != c3) && (c2 != c3) &&
  (List.finRange 6).any fun a => (List.finRange 6).any fun b =>
    let d1 := w6Color u a
    let d2 := w6Color u b
    let d3 := w6Color a b
    (d1 != d2) && (d1 != d3) && (d2 != d3) &&
    (d1 != c1) && (d1 != c2) && (d1 != c3) &&
    (d2 != c1) && (d2 != c2) && (d2 != c3) &&
    (d3 != c1) && (d3 != c2) && (d3 != c3)

/-- Compatibility relation on `Fin 6 × Fin 6` pairs `(u, k)` for dirty vertices around `W_6`. -/
def w6Compat (u k v l : Fin 6) : Bool :=
  let c3 := w6Color u v
  !hasCompPalAt u k l c3 && !hasCompPalAt v k l c3

/-- The exact 8 maximal Bowtie-safe bijections around `W_6`: `0..5` = rows of `W_6`, `6` = `A_+`, `7` = `A_-`. -/
def prof8 (i : Fin 8) (u : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => w6Color 0 u | 1 => w6Color 1 u | 2 => w6Color 2 u
  | 3 => w6Color 3 u | 4 => w6Color 4 u | 5 => w6Color 5 u
  | 6 => match u.val with | 0 => 3 | 1 => 0 | 2 => 4 | 3 => 1 | 4 => 5 | _ => 2
  | _ => match u.val with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 4 | 4 => 2 | _ => 5

/-- Pairs of the 8 bijection types whose base `W_6` color lies in `{0, 1, 2}`
(forcing any edge of color `{3, 4, 5}` between them to be explosive!). -/
def isBase012Pair (i j : Fin 8) : Bool :=
  if h1 : i.val < 6 ∧ j.val < 6 then (w6Color ⟨i.val, h1.1⟩ ⟨j.val, h1.2⟩).val < 3
  else if i.val == 6 && j.val < 6 then j.val == 1 || j.val == 3 || j.val == 5
  else if j.val == 6 && i.val < 6 then i.val == 1 || i.val == 3 || i.val == 5
  else if i.val == 7 && j.val < 6 then j.val == 0 || j.val == 2 || j.val == 4
  else if j.val == 7 && i.val < 6 then i.val == 0 || i.val == 2 || i.val == 4
  else (i.val == 6 && j.val == 7) || (i.val == 7 && j.val == 6)

/-- Exact check: all `6! = 720` permutations compatible with `w6Compat` are among `prof8`. -/
private def checkAllPermsW6 : Bool :=
  let all6 : List (Fin 6) := [0, 1, 2, 3, 4, 5]
  all6.all fun p0 => all6.all fun p1 => p1 == p0 || (all6.all fun p2 => p2 == p0 || p2 == p1 ||
  (all6.all fun p3 => p3 == p0 || p3 == p1 || p3 == p2 ||
  (all6.all fun p4 => p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
  (all6.all fun p5 => p5 == p0 || p5 == p1 || p5 == p2 || p5 == p3 || p5 == p4 ||
    let f : Fin 6 → Fin 6 | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4 | 5 => p5
    let ok := all6.all fun u => all6.all fun v => w6Compat u (f u) v (f v)
    !ok || (List.finRange 8).any (fun i => all6.all fun u => f u == prof8 i u)))))

private lemma checkAllPermsW6_true : checkAllPermsW6 = true := by decide +kernel

theorem w6Compat_perm_eq_prof8 (σ : Equiv.Perm (Fin 6))
    (h : ∀ u v : Fin 6, w6Compat u (σ u) v (σ v) = true) :
    ∃ i : Fin 8, ∀ u : Fin 6, σ u = prof8 i u := by
  have hc := checkAllPermsW6_true
  unfold checkAllPermsW6 at hc
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at hc
  have hmem : ∀ x : Fin 6, x ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := fun x => by fin_cases x <;> decide
  have hne : ∀ a b : Fin 6, a ≠ b → σ a ≠ σ b := fun a b h' he => h' (σ.injective he)
  have step := hc (σ 0) (hmem _) (σ 1) (hmem _)
  rcases step with e | s2; · exact (hne 1 0 (by decide) e).elim
  rcases s2 (σ 2) (hmem _) with (e | e) | s3
  · exact (hne 2 0 (by decide) e).elim
  · exact (hne 2 1 (by decide) e).elim
  rcases s3 (σ 3) (hmem _) with ((e | e) | e) | s4
  · exact (hne 3 0 (by decide) e).elim
  · exact (hne 3 1 (by decide) e).elim
  · exact (hne 3 2 (by decide) e).elim
  rcases s4 (σ 4) (hmem _) with (((e | e) | e) | e) | s5
  · exact (hne 4 0 (by decide) e).elim
  · exact (hne 4 1 (by decide) e).elim
  · exact (hne 4 2 (by decide) e).elim
  · exact (hne 4 3 (by decide) e).elim
  rcases s5 (σ 5) (hmem _) with ((((e | e) | e) | e) | e) | final
  · exact (hne 5 0 (by decide) e).elim
  · exact (hne 5 1 (by decide) e).elim
  · exact (hne 5 2 (by decide) e).elim
  · exact (hne 5 3 (by decide) e).elim
  · exact (hne 5 4 (by decide) e).elim
  rcases final with hbad | ⟨i, _, hi⟩
  · exfalso
    have hok : ∀ u ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)),
        ∀ v ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)),
          w6Compat u ((fun | 0 => σ 0 | 1 => σ 1 | 2 => σ 2 | 3 => σ 3 | 4 => σ 4 | 5 => σ 5) u)
            v ((fun | 0 => σ 0 | 1 => σ 1 | 2 => σ 2 | 3 => σ 3 | 4 => σ 4 | 5 => σ 5) v) = true := by
      intro u _ v _
      have heq : ∀ x : Fin 6, (fun | 0 => σ 0 | 1 => σ 1 | 2 => σ 2 | 3 => σ 3 | 4 => σ 4 | 5 => σ 5) x = σ x :=
        fun x => by fin_cases x <;> rfl
      rw [heq u, heq v]; exact h u v
    have htrue : (([0, 1, 2, 3, 4, 5] : List (Fin 6)).all fun u =>
        ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all fun v =>
          w6Compat u ((fun | 0 => σ 0 | 1 => σ 1 | 2 => σ 2 | 3 => σ 3 | 4 => σ 4 | 5 => σ 5) u)
            v ((fun | 0 => σ 0 | 1 => σ 1 | 2 => σ 2 | 3 => σ 3 | 4 => σ 4 | 5 => σ 5) v)) = true :=
      List.all_eq_true.mpr fun u hu => List.all_eq_true.mpr fun v hv => hok u hu v hv
    rw [htrue] at hbad; cases hbad
  · refine ⟨i, fun u => ?_⟩
    have := hi u (hmem u)
    fin_cases u <;> exact this

/-- All `C(8, 2) = 28` pairs of distinct profiles in `prof8` are pairwise incompatible. -/
theorem prof8_pairwise_incompat :
    ∀ i j : Fin 8, i ≠ j → ∃ u v : Fin 6, w6Compat u (prof8 i u) v (prof8 j v) = false := by
  decide +kernel

/-- Off-bijection compatibility predicate `isExtEntry i u k`. -/
def isExtEntry (i : Fin 8) (u k : Fin 6) : Bool :=
  (k != prof8 i u) && (List.finRange 6).all fun v => w6Compat u k v (prof8 i v)

/-- For `i ∈ {0..5}`, exact acyclic `Ext(prof8 i)` structure (rows outside `{r0, r1}` empty,
col `c0` empty, col `c1` / `c2` contain only `r0`, cols `c3` / `c4` contain only `r0, r1`). -/
private lemma prof8_ext_cols_V_aux : ∀ i : Fin 8,
    if hi : i.val < 6 then
      let r0 : Fin 6 := ⟨i.val, hi⟩
      let r1 : Fin 6 := blockPair r0
      (∀ u k : Fin 6, u ≠ r0 → u ≠ r1 → isExtEntry i u k = false) ∧
      (∀ u : Fin 6, isExtEntry i u (prof8 i r0) = false) ∧
      (∀ u k : Fin 6, u ≠ r0 → u ≠ r1 → isExtEntry i u k = false) ∧
      (∀ u : Fin 6, u ≠ r0 → isExtEntry i u (prof8 i r1) = false) ∧
      (∀ k : Fin 6, k ≠ prof8 i r0 → k ≠ prof8 i r1 → k.val ≥ 3 →
        ∀ u : Fin 6, u ≠ r0 → isExtEntry i u k = false)
    else True := by
  decide +kernel

theorem prof8_ext_cols_V (i : Fin 8) (hi : i.val < 6) :
    let r0 : Fin 6 := ⟨i.val, hi⟩
    let r1 : Fin 6 := blockPair r0
    (∀ u k : Fin 6, u ≠ r0 → u ≠ r1 → isExtEntry i u k = false) ∧
    (∀ u : Fin 6, isExtEntry i u (prof8 i r0) = false) ∧
    (∀ u k : Fin 6, u ≠ r0 → u ≠ r1 → isExtEntry i u k = false) ∧
    (∀ u : Fin 6, u ≠ r0 → isExtEntry i u (prof8 i r1) = false) ∧
    (∀ k : Fin 6, k ≠ prof8 i r0 → k ≠ prof8 i r1 → k.val ≥ 3 →
      ∀ u : Fin 6, u ≠ r0 → isExtEntry i u k = false) := by
  have h := prof8_ext_cols_V_aux i
  rw [dif_pos hi] at h
  exact h

/-- For `i ∈ {6, 7}` (`A_+`, `A_-`), odd/even rows have zero `Ext` entries and colors `{3,4,5}` have zero `Ext` entries. -/
theorem prof8_ext_cols_A (i : Fin 8) (hi : 6 ≤ i.val) :
    (∀ u k : Fin 6, 3 ≤ k.val → isExtEntry i u k = false) ∧
    (∀ u k : Fin 6, prof8 i u < 3 → isExtEntry i u k = false) := by
  fin_cases i
  · exfalso; dsimp at hi; omega
  · exfalso; dsimp at hi; omega
  · exfalso; dsimp at hi; omega
  · exfalso; dsimp at hi; omega
  · exfalso; dsimp at hi; omega
  · exfalso; dsimp at hi; omega
  · decide +kernel
  · decide +kernel

/-- Check: given `(i, j)` a base-`{0,1,2}` pair and `k ∈ {3,4,5}`, there exist
`w, a, b : Fin 6` and `role : Fin 3` forming a 6-color rainbow Bowtie template. -/
def hasExplosiveTpl (i j : Fin 8) (k : Fin 6) : Bool :=
  (List.finRange 6).any fun w =>
    let c1 := k; let c2 := prof8 i w; let c3 := prof8 j w
    (c1 != c2) && (c1 != c3) && (c2 != c3) &&
    (List.finRange 3).any fun role =>
      let ctr : Fin 8 := if role == 0 then i else if role == 1 then j else ⟨w.val, by omega⟩
      (List.finRange 6).any fun a => (List.finRange 6).any fun b =>
        let d1 := prof8 ctr a; let d2 := prof8 ctr b; let d3 := w6Color a b
        (d1 != d2) && (d1 != d3) && (d2 != d3) &&
        (d1 != c1) && (d1 != c2) && (d1 != c3) &&
        (d2 != c1) && (d2 != c2) && (d2 != c3) &&
        (d3 != c1) && (d3 != c2) && (d3 != c3)

/-- **All `16 × 3 = 48` Explosive-Edge Cases Yield a Valid 6-Color Bowtie Template!** -/
theorem prof8_explosive_template :
    ∀ i j : Fin 8, isBase012Pair i j = true →
      ∀ k : Fin 6, 3 ≤ k.val → hasExplosiveTpl i j k = true := by
  decide +kernel

/-! ### Section 4: Exact 8-Part Explosive-Edge Pigeonhole Theorem (`∀ t ≥ 1`, zero exceptions) -/

/-- **Exact 8-Part Explosive-Edge Pigeonhole (`∀ t ≥ 1`, zero exceptions):**
Given ANY balanced 6-coloring `c` of `K_{6t+1}` and ANY vertex partition `τ : Fin n → Fin 8`
with both `τ⁻¹(0)` and `τ⁻¹(1)` nonempty, there exists an edge `{x, y}` with
`isBase012Pair (τ x) (τ y) = true` and `c.color x y ∈ {3, 4, 5}`. -/
theorem bowtie_w6_exists_explosive_edge {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t)
    (_ht : 1 ≤ t) (τ : Fin (6 * t + 1) → Fin 8)
    (h0 : ∃ x0, τ x0 = 0) (h1 : ∃ x1, τ x1 = 1) :
    ∃ x y : Fin (6 * t + 1), x ≠ y ∧ isBase012Pair (τ x) (τ y) = true ∧
      3 ≤ (c.color x y).val := by
  classical
  -- Exact complement-star partition: N_{345}(0) = {0,3,5,6}, N_{345}(1) = {1,2,4,7} are DISJOINT!
  let A : Finset (Fin 8) := {0, 3, 5, 6}
  let B : Finset (Fin 8) := {1, 2, 4, 7}
  have hA_exp : ∀ j : Fin 8, j ∉ A → isBase012Pair 0 j = true := by decide +kernel
  have hB_exp : ∀ j : Fin 8, j ∉ B → isBase012Pair 1 j = true := by decide +kernel
  by_contra hno
  push Not at hno
  rcases h0 with ⟨x0, hx0⟩
  rcases h1 with ⟨x1, hx1⟩
  have hdeg_in : ∀ (S : Finset (Fin 8)) (x : Fin (6 * t + 1)), τ x ∈ S →
      (∀ y : Fin (6 * t + 1), y ≠ x → τ y ∉ S → (c.color x y).val < 3) →
      3 * t + 1 ≤ (Finset.univ.filter (fun y => τ y ∈ S)).card := by
    intro S x hxS hcut
    let hi := Finset.univ.filter (fun y : Fin (6 * t + 1) => y ≠ x ∧ 3 ≤ (c.color x y).val)
    have hhi_card : hi.card = 3 * t := by
      have hpart : hi = (Finset.univ.filter fun y => y ≠ x ∧ c.color x y = 3) ∪
          (Finset.univ.filter fun y => y ≠ x ∧ c.color x y = 4) ∪
          (Finset.univ.filter fun y => y ≠ x ∧ c.color x y = 5) := by
        ext y; simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨hne, hge⟩
          have : (c.color x y).val = 3 ∨ (c.color x y).val = 4 ∨ (c.color x y).val = 5 := by omega
          rcases this with h | h | h
          · exact Or.inl (Or.inl ⟨hne, Fin.ext h⟩)
          · exact Or.inl (Or.inr ⟨hne, Fin.ext h⟩)
          · exact Or.inr ⟨hne, Fin.ext h⟩
        · rintro ((⟨hne, h⟩ | ⟨hne, h⟩) | ⟨hne, h⟩) <;> exact ⟨hne, by rw [h]; decide⟩
      have hd1 : Disjoint (Finset.univ.filter fun y => y ≠ x ∧ c.color x y = 3)
          (Finset.univ.filter fun y => y ≠ x ∧ c.color x y = 4) :=
        Finset.disjoint_left.mpr fun y h1 h2 => by
          have he := (Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2
          exact (by decide : (3 : Fin 6) ≠ 4) he
      have hd2 : Disjoint ((Finset.univ.filter fun y => y ≠ x ∧ c.color x y = 3) ∪
          (Finset.univ.filter fun y => y ≠ x ∧ c.color x y = 4))
          (Finset.univ.filter fun y => y ≠ x ∧ c.color x y = 5) :=
        Finset.disjoint_left.mpr fun y h1 h2 => by
          have h5 := (Finset.mem_filter.mp h2).2.2
          rcases Finset.mem_union.mp h1 with h3 | h4
          · exact (by decide : (3 : Fin 6) ≠ 5) ((Finset.mem_filter.mp h3).2.2.symm.trans h5)
          · exact (by decide : (4 : Fin 6) ≠ 5) ((Finset.mem_filter.mp h4).2.2.symm.trans h5)
      rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        c.deg_eq x 3, c.deg_eq x 4, c.deg_eq x 5]
      omega
    have hsub : insert x hi ⊆ Finset.univ.filter (fun y => τ y ∈ S) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩
      · rcases (Finset.mem_filter.mp hy').2 with ⟨hne, hge⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hnot
        have := hcut y hne hnot
        omega
    have hnx : x ∉ hi := by simp [hi]
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnx, hhi_card] at this
    omega
  have hA_lb : 3 * t + 1 ≤ (Finset.univ.filter (fun y => τ y ∈ A)).card :=
    hdeg_in A x0 (by rw [hx0]; decide) fun y hne hnot =>
      hno x0 y hne.symm (by rw [hx0]; exact hA_exp (τ y) hnot)
  have hB_lb : 3 * t + 1 ≤ (Finset.univ.filter (fun y => τ y ∈ B)).card :=
    hdeg_in B x1 (by rw [hx1]; decide) fun y hne hnot =>
      hno x1 y hne.symm (by rw [hx1]; exact hB_exp (τ y) hnot)
  have hdj : Disjoint (Finset.univ.filter (fun y => τ y ∈ A))
      (Finset.univ.filter (fun y => τ y ∈ B)) :=
    Finset.disjoint_left.mpr fun y h1 h2 => by
      have ha := (Finset.mem_filter.mp h1).2
      have hb := (Finset.mem_filter.mp h2).2
      generalize τ y = j at ha hb
      fin_cases j <;> simp [A, B] at ha hb
  have huniv_le : (Finset.univ.filter (fun y => τ y ∈ A)).card +
      (Finset.univ.filter (fun y => τ y ∈ B)).card ≤ 6 * t + 1 := by
    rw [← Finset.card_union_of_disjoint hdj]
    exact (Finset.card_le_univ _).trans (by simp)
  omega

/-! ### Section 5: Unconditional `L₁`-Stability + Defect-Harvesting Around `W_6` (`∀ t ≥ 601`) -/

/-- Ordered pairs `(x, y)` with `x ≠ y` disagreeing with `w6Color (part x) (part y)`. -/
def w6DefectPairs {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t)
    (part : Fin (6 * t + 1) → Fin 6) : Finset (Fin (6 * t + 1) × Fin (6 * t + 1)) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 p.2 ≠ w6Color (part p.1) (part p.2))

/-- Number of defect edges incident to vertex `x`. -/
def w6DefectDeg {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t)
    (part : Fin (6 * t + 1) → Fin 6) (x : Fin (6 * t + 1)) : ℕ :=
  (Finset.univ.filter (fun y => y ≠ x ∧ c.color x y ≠ w6Color (part x) (part y))).card

private lemma sum_w6DefectDeg {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t)
    (part : Fin (6 * t + 1) → Fin 6) :
    ∑ x : Fin (6 * t + 1), w6DefectDeg c part x = (w6DefectPairs c part).card := by
  unfold w6DefectDeg w6DefectPairs
  have h : (Finset.univ.filter (fun p : Fin (6 * t + 1) × Fin (6 * t + 1) =>
      p.1 ≠ p.2 ∧ c.color p.1 p.2 ≠ w6Color (part p.1) (part p.2))) =
      Finset.univ.biUnion (fun x =>
        (Finset.univ.filter (fun y => y ≠ x ∧ c.color x y ≠ w6Color (part x) (part y))).image
          (fun y => (x, y))) := by
    ext ⟨x, y⟩; simp [ne_comm]
  rw [h, Finset.card_biUnion (fun x1 _ x2 _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
    exact hne (congrArg Prod.fst h2').symm)]
  refine Finset.sum_congr rfl fun x _ => ?_
  symm
  exact Finset.card_image_of_injective _ fun _ _ h' => by
    exact congrArg Prod.snd h'

private lemma blockPair_ne (u : Fin 6) : u ≠ blockPair u := by
  fin_cases u <;> decide

private lemma prof8_injective (i : Fin 8) : Function.Injective (prof8 i) := by
  fin_cases i <;> intro a b h <;> fin_cases a <;> fin_cases b <;> simp [prof8, w6Color] at h ⊢

private lemma prof8_r0_ge3 (i : Fin 8) (hi : i.val < 6) : 3 ≤ (prof8 i ⟨i.val, hi⟩).val := by
  have h : ∀ j : Fin 8, if hj : j.val < 6 then 3 ≤ (prof8 j ⟨j.val, hj⟩).val else True := by decide +kernel
  have hj := h i; rw [dif_pos hi] at hj; exact hj

private lemma card_lt3_erase_prof8_r1 (i : Fin 8) (hi : i.val < 6) :
    ((Finset.univ.erase (prof8 i (blockPair ⟨i.val, hi⟩))).filter (fun k : Fin 6 => k.val < 3)).card = 2 := by
  have h : ∀ j : Fin 8, if hj : j.val < 6 then
      ((Finset.univ.erase (prof8 j (blockPair ⟨j.val, hj⟩))).filter (fun k : Fin 6 => k.val < 3)).card = 2
    else True := by decide +kernel
  have hj := h i; rw [dif_pos hi] at hj; exact hj

private lemma card_ge3_erase_prof8_r1 (i : Fin 8) (hi : i.val < 6) :
    ((Finset.univ.erase (prof8 i (blockPair ⟨i.val, hi⟩))).filter (fun k : Fin 6 => 3 ≤ k.val)).card = 3 := by
  have h : ∀ j : Fin 8, if hj : j.val < 6 then
      ((Finset.univ.erase (prof8 j (blockPair ⟨j.val, hj⟩))).filter (fun k : Fin 6 => 3 ≤ k.val)).card = 3
    else True := by decide +kernel
  have hj := h i; rw [dif_pos hi] at hj; exact hj

/-- Helper: color `k` degree of `z` into vertex subset `S`. -/
private def dzIn {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t)
    (z : Fin (6 * t + 1)) (S : Finset (Fin (6 * t + 1))) (k : Fin 6) : ℕ :=
  (S.filter (fun y => y ≠ z ∧ c.color z y = k)).card

/-- **Main Track 4 Stability + Defect-Harvesting Theorem (`∀ t ≥ 601`, NO `M = 0`!):**
Every balanced `6`-coloring of `K_{6t+1}` (`t ≥ 601`) whose `W_6` ordered defect count
satisfies `5000 * |w6DefectPairs c part| ≤ t²` (i.e. `L₁` defect density `≤ 1/180000`)
necessarily contains a rainbow `Bowtie` — with ZERO `M = 0` assumption and ZERO
part-size equality assumption! -/
theorem hasRainbow_Bowtie_of_near_W6 {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t)
    (part : Fin (6 * t + 1) → Fin 6) (ht : 601 ≤ t)
    (hdef : 5000 * (w6DefectPairs c part).card ≤ t * t) :
    HasRainbow c graphBowtie := by
  classical
  by_contra hno
  -- Step 1: Min-defect vertex x0 gives automatic part-size bounds t - d0 ≤ |B u| ≤ t + d0 + 1
  have hsum_d : ∑ x : Fin (6 * t + 1), w6DefectDeg c part x = (w6DefectPairs c part).card :=
    sum_w6DefectDeg c part
  have hex_x0 : ∃ x0 : Fin (6 * t + 1), 30000 * w6DefectDeg c part x0 ≤ t := by
    by_contra hall
    push Not at hall
    have h1 : (6 * t + 1) * (t + 1) ≤ ∑ x : Fin (6 * t + 1), 30000 * w6DefectDeg c part x := by
      calc (6 * t + 1) * (t + 1) = ∑ _x : Fin (6 * t + 1), (t + 1) := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∑ x : Fin (6 * t + 1), 30000 * w6DefectDeg c part x :=
              Finset.sum_le_sum fun x _ => hall x
    rw [← Finset.mul_sum, hsum_d] at h1
    nlinarith
  rcases hex_x0 with ⟨x0, hx0⟩
  let d0 := w6DefectDeg c part x0
  let B : Fin 6 → Finset (Fin (6 * t + 1)) := fun u => Finset.univ.filter (fun y => part y = u)
  have hB_bounds : ∀ u : Fin 6, t ≤ (B u).card + d0 ∧ (B u).card ≤ t + d0 + 1 := by
    intro u
    let col : Fin 6 := w6Color (part x0) u
    have huniq : ∀ v : Fin 6, w6Color (part x0) v = col ↔ v = u := by
      rcases w6_unique_partner (part x0) col with ⟨v0, _, hv⟩
      intro v; exact ⟨fun h => (hv v h).trans (hv u rfl).symm, fun h => h ▸ rfl⟩
    let D0 := Finset.univ.filter (fun y => y ≠ x0 ∧ c.color x0 y ≠ w6Color (part x0) (part y))
    have hD0_card : D0.card = d0 := rfl
    have hC0_card : (Finset.univ.filter (fun y => y ≠ x0 ∧ c.color x0 y = col)).card = t :=
      c.deg_eq x0 col
    have hlb : t ≤ (B u).card + d0 := by
      have hsub : Finset.univ.filter (fun y => y ≠ x0 ∧ c.color x0 y = col) ⊆ B u ∪ D0 := by
        intro y hy
        rcases (Finset.mem_filter.mp hy).2 with ⟨hne, hcy⟩
        by_cases hp : part y = u
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, ?_⟩)
          intro heq
          exact hp ((huniq (part y)).mp (heq.symm.trans hcy))
      calc t = (Finset.univ.filter (fun y => y ≠ x0 ∧ c.color x0 y = col)).card := hC0_card.symm
        _ ≤ (B u ∪ D0).card := Finset.card_le_card hsub
        _ ≤ (B u).card + D0.card := Finset.card_union_le _ _
        _ = (B u).card + d0 := by rw [hD0_card]
    have hub : (B u).card ≤ t + d0 + 1 := by
      have hsub : B u ⊆ insert x0 ((Finset.univ.filter (fun y => y ≠ x0 ∧ c.color x0 y = col)) ∪ D0) := by
        intro y hy
        by_cases hyx : y = x0
        · exact Finset.mem_insert.mpr (Or.inl hyx)
        · refine Finset.mem_insert.mpr (Or.inr ?_)
          have hp : part y = u := (Finset.mem_filter.mp hy).2
          by_cases hc : c.color x0 y = w6Color (part x0) (part y)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx, by simp only [col, ← hp]; exact hc⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx, hc⟩)
      calc (B u).card
          ≤ (insert x0 ((Finset.univ.filter (fun y => y ≠ x0 ∧ c.color x0 y = col)) ∪ D0)).card :=
              Finset.card_le_card hsub
        _ ≤ 1 + ((Finset.univ.filter (fun y => y ≠ x0 ∧ c.color x0 y = col)) ∪ D0).card := by
              have := Finset.card_insert_le x0
                ((Finset.univ.filter (fun y => y ≠ x0 ∧ c.color x0 y = col)) ∪ D0); omega
        _ ≤ 1 + (t + d0) := by
              have := Finset.card_union_le
                (Finset.univ.filter (fun y => y ≠ x0 ∧ c.color x0 y = col)) D0
              rw [hC0_card, hD0_card] at this; omega
        _ = t + d0 + 1 := by omega
    exact ⟨hlb, hub⟩
  -- Step 2: Core cleaning C u = {x ∈ B u | 200 * d(x) ≤ t}, R = V \ ⋃ C u, 25 * |R| ≤ t
  let R : Finset (Fin (6 * t + 1)) := Finset.univ.filter (fun x => t < 200 * w6DefectDeg c part x)
  let C : Fin 6 → Finset (Fin (6 * t + 1)) := fun u =>
    Finset.univ.filter (fun x => part x = u ∧ 200 * w6DefectDeg c part x ≤ t)
  have hR_le : 25 * R.card ≤ t := by
    have h1 : R.card * t ≤ ∑ x ∈ R, 200 * w6DefectDeg c part x := by
      calc R.card * t = ∑ _x ∈ R, t := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ R, 200 * w6DefectDeg c part x :=
            Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2.le
    have h2 : ∑ x ∈ R, 200 * w6DefectDeg c part x ≤ 200 * (w6DefectPairs c part).card := by
      rw [← Finset.mul_sum, ← hsum_d]
      exact Nat.mul_le_mul_left 200 (Finset.sum_le_sum_of_subset (Finset.subset_univ R))
    have h3 : 25 * R.card * t ≤ t * t := by nlinarith
    exact Nat.le_of_mul_le_mul_right h3 (by omega)
  have hC_lb : ∀ u : Fin 6, 30000 * (C u).card ≥ 28799 * t := by
    intro u
    have hsub : B u ⊆ C u ∪ R := by
      intro x hx
      have hp : part x = u := (Finset.mem_filter.mp hx).2
      by_cases hd : 200 * w6DefectDeg c part x ≤ t
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hd⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have hBU : (B u).card ≤ (C u).card + R.card := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hbl := (hB_bounds u).1
    omega
  have hC_ub : ∀ u : Fin 6, (C u).card ≤ (B u).card := fun u =>
    Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
  have hC_clean : ∀ u : Fin 6, ∀ x ∈ C u, 200 * w6DefectDeg c part x ≤ t :=
    fun u x hx => (Finset.mem_filter.mp hx).2.2
  have hC_part : ∀ u : Fin 6, ∀ x ∈ C u, part x = u :=
    fun u x hx => (Finset.mem_filter.mp hx).2.1
  have hC_disj : ∀ u v : Fin 6, u ≠ v → Disjoint (C u) (C v) := fun u v huv =>
    Finset.disjoint_left.mpr fun x hxu hxv => huv ((hC_part u x hxu).symm.trans (hC_part v x hxv))
  -- Helper: from a clean vertex x ∈ C u, pick a matching clean vertex in C a (avoiding a finset F of ≤ 4 verts)
  have hpick_clean_1 : ∀ (u a : Fin 6) (x : Fin (6 * t + 1)) (F : Finset (Fin (6 * t + 1))),
      x ∈ C u → F.card ≤ 4 →
      ∃ p ∈ C a, p ∉ F ∧ p ≠ x ∧ c.color x p = w6Color u a := by
    intro u a x F hx hF
    let bad := Finset.univ.filter (fun p => p ≠ x ∧ c.color x p ≠ w6Color (part x) (part p))
    have hbad : 200 * bad.card ≤ t := hC_clean u x hx
    let avail := C a \ (insert x (F ∪ bad))
    have hpos : 0 < avail.card := by
      have hcard_s : (C a).card ≤ avail.card + (insert x (F ∪ bad)).card := by
        have : C a ⊆ avail ∪ insert x (F ∪ bad) := fun p hp => by
          by_cases hm : p ∈ insert x (F ∪ bad)
          · exact Finset.mem_union_right _ hm
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hm⟩)
        exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
      have hins : (insert x (F ∪ bad)).card ≤ 1 + F.card + bad.card := by
        have h1 := Finset.card_insert_le x (F ∪ bad)
        have h2 := Finset.card_union_le F bad
        omega
      have hcl := hC_lb a
      omega
    rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
    have ⟨hpC, hpN⟩ := Finset.mem_sdiff.mp hp
    have hpx : p ≠ x := fun h => hpN (h ▸ Finset.mem_insert_self _ _)
    have hpF : p ∉ F := fun h => hpN (Finset.mem_insert.mpr (Or.inr (Finset.mem_union_left _ h)))
    have hpB : p ∉ bad := fun h => hpN (Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right _ h)))
    have hcol : c.color x p = w6Color u a := by
      by_contra hne
      exact hpB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpx, by
        rw [hC_part u x hx, hC_part a p hpC]; exact hne⟩)
    exact ⟨p, hpC, hpF, hpx, hcol⟩
  -- Helper: from ANY two clean vertices (x ∈ C u, y ∈ C v) with a complementary color pair,
  -- we can build a rainbow Bowtie centered at x using (x, y) as one edge of wing 1!
  have hno_bad_pair : ∀ (z : Fin (6 * t + 1)) (u v : Fin 6) (k l : Fin 6),
      t < 150 * dzIn c z (C u) k → t < 150 * dzIn c z (C v) l →
      w6Compat u k v l = true := by
    intro z u v k l hdu hdv
    by_contra hf
    have hfalse : w6Compat u k v l = false := Bool.eq_false_iff.mpr hf
    unfold w6Compat at hfalse
    -- Symmetric helper: given a complementary rainbow triangle (a, b) at ctr ∈ {u, v}, build Bowtie!
    have mk_bowtie : ∀ (p q : Fin (6 * t + 1)) (up uq kp kq : Fin 6),
        p ∈ C up → p ≠ z → c.color z p = kp →
        q ∈ C uq → q ≠ z → c.color z q = kq →
        p ≠ q → c.color p q = w6Color up uq →
        hasCompPalAt up kp kq (w6Color up uq) = true → False := by
      intro p q up uq kp kq hp hpz hzp hq hqz hzq hpq hcpq hpal
      unfold hasCompPalAt at hpal
      simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, List.mem_finRange, true_and] at hpal
      rcases hpal with ⟨⟨⟨h12, h13⟩, h23⟩, a, b,
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab1, hab2⟩, hab3⟩, da1⟩, da2⟩, da3⟩, db1⟩, db2⟩, db3⟩, dc1⟩, dc2⟩, dc3⟩⟩
      -- Pick clean r1 ∈ C a \ {z, p, q} matching p, then clean r2 ∈ C b \ {z, p, q, r1} matching p & r1!
      rcases hpick_clean_1 up a p {z, q} hp (by
        have := Finset.card_le_two (a := z) (b := q); omega) with ⟨r1, hr1C, hr1F, hr1p, hpr1⟩
      have hr1z : r1 ≠ z := fun h => hr1F (h ▸ by simp)
      have hr1q : r1 ≠ q := fun h => hr1F (h ▸ by simp)
      let bad_p := Finset.univ.filter (fun r => r ≠ p ∧ c.color p r ≠ w6Color (part p) (part r))
      let bad_r1 := Finset.univ.filter (fun r => r ≠ r1 ∧ c.color r1 r ≠ w6Color (part r1) (part r))
      have hbp : 200 * bad_p.card ≤ t := hC_clean up p hp
      have hbr1 : 200 * bad_r1.card ≤ t := hC_clean a r1 hr1C
      let excl : Finset (Fin (6 * t + 1)) := {z, p, q, r1} ∪ bad_p ∪ bad_r1
      have hpos2 : 0 < (C b \ excl).card := by
        have h1 : (C b).card ≤ (C b \ excl).card + excl.card :=
          (Finset.card_le_card fun r hr => by
            by_cases hm : r ∈ excl
            · exact Finset.mem_union_right _ hm
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hr, hm⟩)).trans
            (Finset.card_union_le _ _)
        have h2 : excl.card ≤ 4 + bad_p.card + bad_r1.card := by
          have ha : excl.card ≤ ({z, p, q, r1} ∪ bad_p).card + bad_r1.card :=
            Finset.card_union_le ({z, p, q, r1} ∪ bad_p) bad_r1
          have hb : ({z, p, q, r1} ∪ bad_p).card ≤ ({z, p, q, r1} : Finset (Fin (6 * t + 1))).card + bad_p.card :=
            Finset.card_union_le ({z, p, q, r1} : Finset (Fin (6 * t + 1))) bad_p
          have hc : ({z, p, q, r1} : Finset (Fin (6 * t + 1))).card ≤ 4 := by
            calc ({z, p, q, r1} : Finset (Fin (6 * t + 1))).card
                ≤ 1 + ({p, q, r1} : Finset _).card := by have := Finset.card_insert_le z {p, q, r1}; omega
              _ ≤ 1 + (1 + ({q, r1} : Finset _).card) := by have := Finset.card_insert_le p {q, r1}; omega
              _ ≤ 4 := by have := Finset.card_le_two (a := q) (b := r1); omega
          omega
        have hcl := hC_lb b
        have hex : 200 * excl.card ≤ 800 + 2 * t := by omega
        omega
      rcases Finset.card_pos.mp hpos2 with ⟨r2, hr2s⟩
      have ⟨hr2C, hr2N⟩ := Finset.mem_sdiff.mp hr2s
      have hr2z : r2 ≠ z := fun h => hr2N (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h])))
      have hr2p : r2 ≠ p := fun h => hr2N (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h])))
      have hr2q : r2 ≠ q := fun h => hr2N (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h])))
      have hr2r1 : r2 ≠ r1 := fun h => hr2N (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h])))
      have hpr2 : c.color p r2 = w6Color up b := by
        by_contra hne
        exact hr2N (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2p, by rw [hC_part up p hp, hC_part b r2 hr2C]; exact hne⟩)))
      have hr1r2 : c.color r1 r2 = w6Color a b := by
        by_contra hne
        exact hr2N (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2r1, by rw [hC_part a r1 hr1C, hC_part b r2 hr2C]; exact hne⟩))
      -- Bowtie centered at p: wing 1 = (z, q), wing 2 = (r1, r2)!
      have hzp' : c.color p z = kp := by rw [c.symm]; exact hzp
      exact hno (bowtie_of_five c p z q r1 r2
        hpz hpq hr1p.symm hr2p.symm hqz.symm hr1z.symm hr2z.symm hr1q.symm hr2q.symm hr2r1.symm
        (by rw [hzp', hcpq]; exact h13)
        (by rw [hzp', hzq]; exact h12)
        (by rw [hzp', hpr1]; exact da1.symm)
        (by rw [hzp', hpr2]; exact db1.symm)
        (by rw [hzp', hr1r2]; exact dc1.symm)
        (by rw [hcpq, hzq]; exact h23.symm)
        (by rw [hcpq, hpr1]; exact da3.symm)
        (by rw [hcpq, hpr2]; exact db3.symm)
        (by rw [hcpq, hr1r2]; exact dc3.symm)
        (by rw [hzq, hpr1]; exact da2.symm)
        (by rw [hzq, hpr2]; exact db2.symm)
        (by rw [hzq, hr1r2]; exact dc2.symm)
        (by rw [hpr1, hpr2]; exact hab1)
        (by rw [hpr1, hr1r2]; exact hab2)
        (by rw [hpr2, hr1r2]; exact hab3))
    -- Find a clean edge (p, q) between N_k(z) ∩ C u and N_l(z) ∩ C v with color w6Color u v!
    let Nu := (C u).filter (fun p => p ≠ z ∧ c.color z p = k)
    let Nv := (C v).filter (fun q => q ≠ z ∧ c.color z q = l)
    have hNu_card : t < 150 * Nu.card := hdu
    have hNv_card : t < 150 * Nv.card := hdv
    have hex_pq : ∃ p ∈ Nu, ∃ q ∈ Nv, p ≠ q ∧ c.color p q = w6Color u v := by
      -- Since 200 * d_def(p) ≤ t < 150 * |Nv| => |Nv| > d_def(p) + 1!
      rcases Finset.card_pos.mp (show 0 < Nu.card by omega) with ⟨p, hp⟩
      have hpC : p ∈ C u := (Finset.mem_filter.mp hp).1
      let badp := Finset.univ.filter (fun q => q ≠ p ∧ c.color p q ≠ w6Color (part p) (part q))
      have hbadp : 200 * badp.card ≤ t := hC_clean u p hpC
      have hpos : 0 < (Nv \ insert p badp).card := by
        have h1 : Nv.card ≤ (Nv \ insert p badp).card + (insert p badp).card :=
          (Finset.card_le_card fun q hq => by
            by_cases hm : q ∈ insert p badp
            · exact Finset.mem_union_right _ hm
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, hm⟩)).trans
            (Finset.card_union_le _ _)
        have h2 : (insert p badp).card ≤ 1 + badp.card := by
          have := Finset.card_insert_le p badp; omega
        omega
      rcases Finset.card_pos.mp hpos with ⟨q, hq⟩
      have ⟨hqNv, hqN⟩ := Finset.mem_sdiff.mp hq
      have hpq : p ≠ q := fun h => hqN (h ▸ Finset.mem_insert_self _ _)
      have hqC : q ∈ C v := (Finset.mem_filter.mp hqNv).1
      have hcol : c.color p q = w6Color u v := by
        by_contra hne
        exact hqN (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq.symm, by
          rw [hC_part u p hpC, hC_part v q hqC]; exact hne⟩)))
      exact ⟨p, hp, q, hqNv, hpq, hcol⟩
    rcases hex_pq with ⟨p, hp, q, hq, hpq, hcpq⟩
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false'] at hfalse
    rcases hfalse with h1 | h2
    · exact mk_bowtie p q u v k l
        (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
        (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2.1 (Finset.mem_filter.mp hq).2.2
        hpq hcpq h1
    · have h2' : hasCompPalAt v l k (w6Color v u) = true := by
        rw [w6_symm_and_balanced.1 v u]
        unfold hasCompPalAt at h2 ⊢
        simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, List.mem_finRange, true_and] at h2 ⊢
        rcases h2 with ⟨⟨⟨h12, h13⟩, h23⟩, a, b,
          ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab1, hab2⟩, hab3⟩, da1⟩, da2⟩, da3⟩, db1⟩, db2⟩, db3⟩, dc1⟩, dc2⟩, dc3⟩⟩
        exact ⟨⟨⟨h12.symm, h23⟩, h13⟩, a, b,
          ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab1, hab2⟩, hab3⟩, da2⟩, da1⟩, da3⟩, db2⟩, db1⟩, db3⟩, dc2⟩, dc1⟩, dc3⟩⟩
      exact mk_bowtie q p v u l k
        (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2.1 (Finset.mem_filter.mp hq).2.2
        (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
        hpq.symm (by rw [c.symm, w6_symm_and_balanced.1 v u]; exact hcpq) h2'
  -- Step 3–5: Every vertex z ∈ Fin (6t+1) maps uniquely to τ z : Fin 8 with 3*(|C u| - dz z u (prof8 (τ z) u)) ≤ t!
  have hall_tau : ∀ z : Fin (6 * t + 1),
      ∃ i : Fin 8, ∀ u : Fin 6, 3 * ((C u).card - dzIn c z (C u) (prof8 i u)) ≤ t := by
    intro z
    let rel (u k : Fin 6) : Prop := t < 150 * dzIn c z (C u) k
    have hsum_row : ∀ u : Fin 6, ∑ k : Fin 6, dzIn c z (C u) k = ((C u).erase z).card := by
      intro u
      have hpart : (C u).erase z =
          Finset.univ.biUnion fun k : Fin 6 => (C u).filter (fun y => y ≠ z ∧ c.color z y = k) := by
        ext y; simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨c.color z y, h2, h1, rfl⟩, fun ⟨_, h2, h1, _⟩ => ⟨h1, h2⟩⟩
      have hd : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6))
          (fun k => (C u).filter (fun y => y ≠ z ∧ c.color z y = k)) := fun k1 _ k2 _ hne =>
        Finset.disjoint_left.mpr fun y h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
      rw [hpart, Finset.card_biUnion hd]; rfl
    have hsum_col : ∀ k : Fin 6, ∑ u : Fin 6, dzIn c z (C u) k ≤ t := by
      intro k
      have hd : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6))
          (fun u => (C u).filter (fun y => y ≠ z ∧ c.color z y = k)) := fun u1 _ u2 _ hne =>
        Finset.disjoint_left.mpr fun y h1 h2 =>
          hne ((hC_part u1 y (Finset.mem_filter.mp h1).1).symm.trans
               (hC_part u2 y (Finset.mem_filter.mp h2).1))
      calc ∑ u : Fin 6, dzIn c z (C u) k
          = (Finset.univ.biUnion fun u : Fin 6 => (C u).filter (fun y => y ≠ z ∧ c.color z y = k)).card :=
              (Finset.card_biUnion hd).symm
        _ ≤ (Finset.univ.filter (fun y => y ≠ z ∧ c.color z y = k)).card :=
              Finset.card_le_card fun y hy => by
                rcases Finset.mem_biUnion.mp hy with ⟨u, _, hu⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
        _ = t := c.deg_eq z k
    -- Hall's condition: ∀ U ⊆ Fin 6, |U| ≤ |N_rel(U)|
    have hhall : ∀ U : Finset (Fin 6),
        U.card ≤ (Finset.univ.filter fun k : Fin 6 => ∃ u ∈ U, rel u k).card := by
      intro U
      let NU := Finset.univ.filter fun k : Fin 6 => ∃ u ∈ U, rel u k
      have htot_lb : U.card * (11 * t) ≤ 12 * ∑ u ∈ U, ∑ k ∈ NU, dzIn c z (C u) k := by
        have hrow_lb : ∀ u : Fin 6, 11 * t ≤ 12 * ∑ k ∈ NU, dzIn c z (C u) k ∨ u ∉ U := by
          intro u
          by_cases huU : u ∈ U
          · left
            have hmiss : ∑ k ∈ Finset.univ \ NU, dzIn c z (C u) k ≤ 5 * (t / 150) := by
              have hle : ∀ k ∈ Finset.univ \ NU, dzIn c z (C u) k ≤ t / 150 := by
                intro k hk
                have hnot : ¬ rel u k := fun hr =>
                  (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huU, hr⟩)
                dsimp [rel] at hnot
                omega
              have hcard_le : (Finset.univ \ NU).card ≤ 5 := by
                have hne : NU.Nonempty := by
                  -- Pick any k maximizing dzIn c z (C u) k: it satisfies 6 * max ≥ |C u| - 1 > t/25 => rel u k!
                  have hex : ∃ k : Fin 6, t < 150 * dzIn c z (C u) k := by
                    by_contra hall_le; push Not at hall_le
                    have hs := hsum_row u
                    have h6 : ∑ k : Fin 6, 150 * dzIn c z (C u) k ≤ 6 * t := by
                      calc _ ≤ ∑ _k : Fin 6, t := Finset.sum_le_sum fun k _ => hall_le k
                        _ = 6 * t := by simp
                    rw [← Finset.mul_sum, hs] at h6
                    have her : (C u).card - 1 ≤ ((C u).erase z).card := Finset.pred_card_le_card_erase
                    have hcl := hC_lb u
                    omega
                  rcases hex with ⟨k, hk⟩
                  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huU, hk⟩⟩
                have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ NU)
                have hpos : 1 ≤ NU.card := Finset.card_pos.mpr hne
                simp only [Finset.card_univ, Fintype.card_fin] at this
                omega
              exact (Finset.sum_le_sum hle).trans (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hcard_le)
            have hsplit : ∑ k ∈ NU, dzIn c z (C u) k + ∑ k ∈ Finset.univ \ NU, dzIn c z (C u) k =
                ((C u).erase z).card := by
              rw [← Finset.sum_union (Finset.disjoint_sdiff),
                Finset.union_sdiff_of_subset (Finset.subset_univ NU), hsum_row u]
            have her : (C u).card - 1 ≤ ((C u).erase z).card := Finset.pred_card_le_card_erase
            have hcl := hC_lb u
            omega
          · exact Or.inr huU
        calc U.card * (11 * t) = ∑ _u ∈ U, (11 * t) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ u ∈ U, 12 * ∑ k ∈ NU, dzIn c z (C u) k :=
              Finset.sum_le_sum fun u hu => (hrow_lb u).resolve_right (not_not.mpr hu)
          _ = 12 * ∑ u ∈ U, ∑ k ∈ NU, dzIn c z (C u) k := (Finset.mul_sum _ _ _).symm
      have htot_ub : ∑ u ∈ U, ∑ k ∈ NU, dzIn c z (C u) k ≤ NU.card * t := by
        rw [Finset.sum_comm]
        calc ∑ k ∈ NU, ∑ u ∈ U, dzIn c z (C u) k
            ≤ ∑ k ∈ NU, ∑ u : Fin 6, dzIn c z (C u) k :=
                Finset.sum_le_sum fun k _ => Finset.sum_le_sum_of_subset (Finset.subset_univ U)
          _ ≤ ∑ _k ∈ NU, t := Finset.sum_le_sum fun k _ => hsum_col k
          _ = NU.card * t := by rw [Finset.sum_const, smul_eq_mul]
      have hU_le6 : U.card ≤ 6 := (Finset.card_le_univ U).trans (by simp)
      have hmul : U.card * (11 * t) ≤ 12 * (NU.card * t) := htot_lb.trans (Nat.mul_le_mul_left 12 htot_ub)
      have hmul' : 11 * U.card ≤ 12 * NU.card := by
        have : (11 * U.card) * t ≤ (12 * NU.card) * t := by linarith
        exact Nat.le_of_mul_le_mul_right this (by omega)
      change U.card ≤ NU.card
      omega
    rcases (Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp (fun A => by convert hhall A) with ⟨f, hfinj, hfrel⟩
    let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hcomp : ∀ u v : Fin 6, w6Compat u (σ u) v (σ v) = true :=
      fun u v => hno_bad_pair z u v (σ u) (σ v) (hfrel u) (hfrel v)
    rcases w6Compat_perm_eq_prof8 σ hcomp with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    -- All entries (u, k) with isExtEntry i u k = false satisfy dzIn c z (C u) k ≤ t / 150!
    have hnon_ext : ∀ u k : Fin 6, k ≠ prof8 i u → isExtEntry i u k = false →
        dzIn c z (C u) k ≤ t / 150 := by
      intro u k hne hf
      by_contra hbig
      have hrel_uk : rel u k := by dsimp [rel]; omega
      unfold isExtEntry at hf
      simp only [Bool.and_eq_false_iff] at hf
      have hex : ∃ v : Fin 6, w6Compat u k v (prof8 i v) = false := by
        rcases hf with hbad | hbad
        · simp only [bne_eq_false_iff_eq] at hbad; exact (hne hbad).elim
        · have : ¬ ((List.finRange 6).all fun v => w6Compat u k v (prof8 i v)) = true := by
            intro ht'; rw [ht'] at hbad; cases hbad
          rw [List.all_eq_true] at this
          push Not at this
          rcases this with ⟨v, _, hv⟩
          exact ⟨v, Bool.eq_false_iff.mpr hv⟩
      rcases hex with ⟨v, hv⟩
      have hrel_v : rel v (prof8 i v) := by rw [← hi v]; exact hfrel v
      have := hno_bad_pair z u v k (prof8 i v) hrel_uk hrel_v
      rw [hv] at this; cases this
    -- Col sum lower bound helper: for any k with col_ext_free, dzIn z (C u0) k ≥ t - |R| - 5*(t/150)
    have hcol_lb_sub : ∀ (k : Fin 6) (u0 : Fin 6) (E : Finset (Fin 6)),
        u0 ∉ E → prof8 i u0 = k →
        (∀ u : Fin 6, u ≠ u0 → u ∉ E → dzIn c z (C u) k ≤ t / 150) →
        t - R.card - 5 * (t / 150) - ∑ u ∈ E, dzIn c z (C u) k ≤ dzIn c z (C u0) k := by
      intro k u0 E hu0E hpk hrest
      have htot_k : ∑ u : Fin 6, dzIn c z (C u) k + (R.filter (fun y => y ≠ z ∧ c.color z y = k)).card = t := by
        have hd : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6))
            (fun u => (C u).filter (fun y => y ≠ z ∧ c.color z y = k)) := fun u1 _ u2 _ hne =>
          Finset.disjoint_left.mpr fun y h1 h2 =>
            hne ((hC_part u1 y (Finset.mem_filter.mp h1).1).symm.trans
                 (hC_part u2 y (Finset.mem_filter.mp h2).1))
        have hdjR : Disjoint (Finset.univ.biUnion fun u : Fin 6 => (C u).filter (fun y => y ≠ z ∧ c.color z y = k))
            (R.filter (fun y => y ≠ z ∧ c.color z y = k)) :=
          Finset.disjoint_left.mpr fun y h1 h2 => by
            rcases Finset.mem_biUnion.mp h1 with ⟨u, _, hu⟩
            have hc := hC_clean u y (Finset.mem_filter.mp hu).1
            have hr := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
            omega
        have hun : (Finset.univ.biUnion fun u : Fin 6 => (C u).filter (fun y => y ≠ z ∧ c.color z y = k)) ∪
            (R.filter (fun y => y ≠ z ∧ c.color z y = k)) =
            Finset.univ.filter (fun y => y ≠ z ∧ c.color z y = k) := by
          ext y
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> exact h
          · intro hy
            by_cases hd : 200 * w6DefectDeg c part y ≤ t
            · left
              exact ⟨part y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hd⟩, hy⟩
            · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hy⟩
        simp only [dzIn]
        rw [← Finset.card_biUnion hd, ← Finset.card_union_of_disjoint hdjR, hun, c.deg_eq z k]
      have hR_k : (R.filter (fun y => y ≠ z ∧ c.color z y = k)).card ≤ R.card := Finset.card_filter_le _ _
      have hrem : ∑ u ∈ (Finset.univ.erase u0) \ E, dzIn c z (C u) k ≤ 5 * (t / 150) := by
        calc _ ≤ ∑ _u ∈ (Finset.univ.erase u0) \ E, (t / 150) :=
                Finset.sum_le_sum fun u hu => by
                  have ⟨h1, h2⟩ := Finset.mem_sdiff.mp hu
                  exact hrest u (Finset.mem_erase.mp h1).1 h2
          _ = ((Finset.univ.erase u0) \ E).card * (t / 150) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 5 * (t / 150) := Nat.mul_le_mul_right _ (by
                have := Finset.card_le_card (Finset.sdiff_subset (s := Finset.univ.erase u0) (t := E))
                rw [Finset.card_erase_of_mem (Finset.mem_univ u0), Finset.card_univ, Fintype.card_fin] at this
                exact this)
      have hsplit : ∑ u : Fin 6, dzIn c z (C u) k =
          dzIn c z (C u0) k + ∑ u ∈ E, dzIn c z (C u) k + ∑ u ∈ (Finset.univ.erase u0) \ E, dzIn c z (C u) k := by
        have h1 : ∑ u : Fin 6, dzIn c z (C u) k = dzIn c z (C u0) k + ∑ u ∈ Finset.univ.erase u0, dzIn c z (C u) k :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u0)).symm
        have hEsub : E ⊆ Finset.univ.erase u0 := fun u hu =>
          Finset.mem_erase.mpr ⟨fun he => hu0E (he ▸ hu), Finset.mem_univ u⟩
        have h2 : ∑ u ∈ Finset.univ.erase u0, dzIn c z (C u) k =
            ∑ u ∈ E, dzIn c z (C u) k + ∑ u ∈ (Finset.univ.erase u0) \ E, dzIn c z (C u) k := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hEsub]
        omega
      omega
    -- Now close ALL 8 cases i ∈ {0..7} in 5 lines each!
    by_cases hi6 : i.val < 6
    · have ⟨hrows, hcol0, _, hcol1, hcol345⟩ := prof8_ext_cols_V i hi6
      let r0 : Fin 6 := ⟨i.val, hi6⟩
      let r1 : Fin 6 := blockPair r0
      have hr01 : r0 ≠ r1 := blockPair_ne r0
      have hpinj : Function.Injective (prof8 i) := prof8_injective i
      -- For u ≠ r0, r1: row u has zero Ext entries -> |C u| - d(u, prof8 i u) ≤ 1 + 5*(t/150)
      have hrow_clean : ∀ u : Fin 6, u ≠ r0 → u ≠ r1 →
          (C u).card - dzIn c z (C u) (prof8 i u) ≤ 1 + 5 * (t / 150) := by
        intro u hu0 hu1
        have htot := hsum_row u
        have hsp : ∑ k : Fin 6, dzIn c z (C u) k =
            dzIn c z (C u) (prof8 i u) + ∑ k ∈ Finset.univ.erase (prof8 i u), dzIn c z (C u) k :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _)).symm
        have hrest : ∑ k ∈ Finset.univ.erase (prof8 i u), dzIn c z (C u) k ≤ 5 * (t / 150) := by
          calc _ ≤ ∑ _k ∈ Finset.univ.erase (prof8 i u), (t / 150) :=
                  Finset.sum_le_sum fun k hk => hnon_ext u k (Finset.mem_erase.mp hk).1 (hrows u k hu0 hu1)
            _ = 5 * (t / 150) := by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
        have her : (C u).card - 1 ≤ ((C u).erase z).card := Finset.pred_card_le_card_erase
        omega
      -- Col prof8 i r0 has zero Ext entries -> d(r0, prof8 i r0) ≥ t - R - 5*(t/150)
      have hr0_lb : t - R.card - 5 * (t / 150) ≤ dzIn c z (C r0) (prof8 i r0) := by
        have h := hcol_lb_sub (prof8 i r0) r0 ∅ (by simp) rfl fun u hu _ =>
          hnon_ext u _ (fun he => hu (hpinj he.symm)) (hcol0 u)
        simpa using h
      have hr0_gap : (C r0).card - dzIn c z (C r0) (prof8 i r0) ≤ R.card + d0 + 1 + 5 * (t / 150) := by
        have hub := (hB_bounds r0).2
        have hcu := hC_ub r0
        omega
      -- For row r1: split off-diag k ≠ prof8 i r1 into k < 3 (2 cols, ≤ R + d0 + 1 + 5*(t/150)) and k ≥ 3 (3 cols, ≤ t/150).
      have hr1_off_lt3 : ∀ k : Fin 6, k ≠ prof8 i r1 → k.val < 3 →
          dzIn c z (C r1) k ≤ R.card + d0 + 1 + 5 * (t / 150) := by
        intro k hk hk3
        have hk0 : k ≠ prof8 i r0 := by
          intro h; have := prof8_r0_ge3 i hi6; rw [← h] at this; omega
        have hex_uk : ∃ uk : Fin 6, prof8 i uk = k := by
          rcases Finite.injective_iff_surjective.mp hpinj k with ⟨uk, huk⟩; exact ⟨uk, huk⟩
        rcases hex_uk with ⟨uk, huk⟩
        have huk_r0 : uk ≠ r0 := fun h => hk0 (huk.symm.trans (h ▸ rfl))
        have huk_r1 : uk ≠ r1 := fun h => hk (huk.symm.trans (h ▸ rfl))
        have huk_lb := hrow_clean uk huk_r0 huk_r1
        rw [huk] at huk_lb
        have htot_k := hsum_col k
        have h3sum : dzIn c z (C r1) k + dzIn c z (C uk) k ≤ t := by
          have hsub : ({r1, uk} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset (f := fun u => dzIn c z (C u) k) hsub
          rw [Finset.sum_pair huk_r1.symm] at hle
          exact hle.trans htot_k
        have hBu_sub : B uk ⊆ C uk ∪ R := fun x hx => by
          by_cases hd : 200 * w6DefectDeg c part x ≤ t
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, hd⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        have hCu_lb : t ≤ (C uk).card + R.card + d0 := by
          have h1 := (hB_bounds uk).1
          have h2 := (Finset.card_le_card hBu_sub).trans (Finset.card_union_le _ _)
          omega
        omega
      have hr1_off_ge3 : ∀ k : Fin 6, k ≠ prof8 i r1 → 3 ≤ k.val →
          dzIn c z (C r1) k ≤ t / 150 := by
        intro k hk hk3
        by_cases hk0 : k = prof8 i r0
        · subst hk0; exact hnon_ext r1 (prof8 i r0) hk (hcol0 r1)
        · exact hnon_ext r1 k hk (hcol345 k hk0 hk hk3 r1 hr01.symm)
      have hr1_gap : (C r1).card - dzIn c z (C r1) (prof8 i r1) ≤
          3 + 2 * R.card + 2 * d0 + 13 * (t / 150) := by
        have htot := hsum_row r1
        have hsp := (Finset.add_sum_erase Finset.univ (fun c' => dzIn c z (C r1) c') (Finset.mem_univ (prof8 i r1))).symm
        rw [htot] at hsp
        let S_lt := (Finset.univ.erase (prof8 i r1)).filter (fun k : Fin 6 => k.val < 3)
        let S_ge := (Finset.univ.erase (prof8 i r1)).filter (fun k : Fin 6 => 3 ≤ k.val)
        have hsplit : ∑ k ∈ Finset.univ.erase (prof8 i r1), dzIn c z (C r1) k =
            ∑ k ∈ S_lt, dzIn c z (C r1) k + ∑ k ∈ S_ge, dzIn c z (C r1) k := by
          rw [← Finset.sum_union]
          · congr 1; ext k; simp only [S_lt, S_ge, Finset.mem_union, Finset.mem_filter]
            by_cases h : k.val < 3
            · simp [h, show ¬ (3 ≤ k.val) by omega]
            · simp [h, show 3 ≤ k.val by omega]
          · exact Finset.disjoint_left.mpr fun k h1 h2 => by
              have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
        have hS_lt_card : S_lt.card = 2 := card_lt3_erase_prof8_r1 i hi6
        have hS_ge_card : S_ge.card = 3 := card_ge3_erase_prof8_r1 i hi6
        have hsum_lt : ∑ k ∈ S_lt, dzIn c z (C r1) k ≤ 2 * (R.card + d0 + 1 + 5 * (t / 150)) := by
          calc ∑ k ∈ S_lt, dzIn c z (C r1) k
              ≤ ∑ _k ∈ S_lt, (R.card + d0 + 1 + 5 * (t / 150)) :=
                  Finset.sum_le_sum fun k hk => hr1_off_lt3 k (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1 (Finset.mem_filter.mp hk).2
            _ = S_lt.card * (R.card + d0 + 1 + 5 * (t / 150)) := by rw [Finset.sum_const, smul_eq_mul]
            _ = 2 * (R.card + d0 + 1 + 5 * (t / 150)) := by rw [hS_lt_card]
        have hsum_ge : ∑ k ∈ S_ge, dzIn c z (C r1) k ≤ 3 * (t / 150) := by
          calc ∑ k ∈ S_ge, dzIn c z (C r1) k
              ≤ ∑ _k ∈ S_ge, (t / 150) :=
                  Finset.sum_le_sum fun k hk => hr1_off_ge3 k (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1 (Finset.mem_filter.mp hk).2
            _ = S_ge.card * (t / 150) := by rw [Finset.sum_const, smul_eq_mul]
            _ = 3 * (t / 150) := by rw [hS_ge_card]
        have her : (C r1).card - 1 ≤ ((C r1).erase z).card := Finset.pred_card_le_card_erase
        omega
      intro u
      by_cases hu0 : u = r0
      · subst hu0; omega
      · by_cases hu1 : u = r1
        · subst hu1; omega
        · have := hrow_clean u hu0 hu1; omega
    · -- Case i ∈ {6, 7} (A_+ or A_-):
      have hi67 : 6 ≤ i.val := by omega
      have ⟨hcols345, hrows_lt3⟩ := prof8_ext_cols_A i hi67
      have hpinj : Function.Injective (prof8 i) := prof8_injective i
      intro u
      by_cases hu : (prof8 i u).val < 3
      · have htot := hsum_row u
        have hsp := (Finset.add_sum_erase Finset.univ (fun c' => dzIn c z (C u) c') (Finset.mem_univ (prof8 i u))).symm
        rw [htot] at hsp
        have hrest : ∑ k ∈ Finset.univ.erase (prof8 i u), dzIn c z (C u) k ≤ 5 * (t / 150) := by
          calc _ ≤ ∑ _k ∈ Finset.univ.erase (prof8 i u), (t / 150) :=
                  Finset.sum_le_sum fun k hk => hnon_ext u k (Finset.mem_erase.mp hk).1 (hrows_lt3 u k hu)
            _ = _ := by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
        have her : (C u).card - 1 ≤ ((C u).erase z).card := Finset.pred_card_le_card_erase
        omega
      · have hge3 : 3 ≤ (prof8 i u).val := by omega
        have hlb := hcol_lb_sub (prof8 i u) u ∅ (by simp) rfl fun v hv _ =>
          hnon_ext v _ (fun he => hv (hpinj he.symm)) (hcols345 v _ hge3)
        simp only [Finset.sum_empty, Nat.sub_zero] at hlb
        have hub := (hB_bounds u).2
        have hcu := hC_ub u
        omega
  choose τ hτ using hall_tau
  -- Step 6: Clean vertices satisfy x ∈ C u → τ x = ⟨u.val, by omega⟩!
  have hτ_clean : ∀ u : Fin 6, ∀ x ∈ C u, τ x = ⟨u.val, by omega⟩ := by
    intro u x hx
    by_contra hne
    have hne' : τ x ≠ ⟨u.val, by omega⟩ := hne
    rcases prof8_pairwise_incompat (τ x) ⟨u.val, by omega⟩ hne' with ⟨v1, v2, hincomp⟩
    have hp8_eq : prof8 ⟨u.val, by omega⟩ v2 = w6Color u v2 := by fin_cases u <;> rfl
    have hrel1 : t < 150 * dzIn c x (C v1) (prof8 (τ x) v1) := by
      have h1 := hτ x v1
      have hcl := hC_lb v1
      omega
    have hrel2 : t < 150 * dzIn c x (C v2) (prof8 ⟨u.val, by omega⟩ v2) := by
      rw [hp8_eq]
      let badx := Finset.univ.filter (fun y => y ≠ x ∧ c.color x y ≠ w6Color (part x) (part y))
      have hbx : 200 * badx.card ≤ t := hC_clean u x hx
      have hsub : (C v2).erase x ⊆
          (C v2).filter (fun y => y ≠ x ∧ c.color x y = w6Color u v2) ∪ badx := by
        intro y hy
        have ⟨hyx, hyC⟩ := Finset.mem_erase.mp hy
        by_cases hc : c.color x y = w6Color u v2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyC, hyx, hc⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx, by
            rw [hC_part u x hx, hC_part v2 y hyC]; exact hc⟩)
      have hle : ((C v2).erase x).card ≤ dzIn c x (C v2) (w6Color u v2) + badx.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have her : (C v2).card - 1 ≤ ((C v2).erase x).card := Finset.pred_card_le_card_erase
      have hcl := hC_lb v2
      omega
    have := hno_bad_pair x v1 v2 (prof8 (τ x) v1) (prof8 ⟨u.val, by omega⟩ v2) hrel1 hrel2
    rw [hincomp] at this; cases this
  have h0_ne : ∃ x0, τ x0 = 0 := by
    rcases Finset.card_pos.mp (show 0 < (C 0).card by have := hC_lb 0; omega) with ⟨x, hx⟩
    exact ⟨x, hτ_clean 0 x hx⟩
  have h1_ne : ∃ x1, τ x1 = 1 := by
    rcases Finset.card_pos.mp (show 0 < (C 1).card by have := hC_lb 1; omega) with ⟨x, hx⟩
    exact ⟨x, hτ_clean 1 x hx⟩
  -- Step 7: Fire Exact 8-Part Explosive-Edge Pigeonhole + 48 Templates -> Rainbow Bowtie!
  rcases bowtie_w6_exists_explosive_edge c (by omega) τ h0_ne h1_ne with ⟨x, y, hxy, hbase, hcol3⟩
  have htpl := prof8_explosive_template (τ x) (τ y) hbase (c.color x y) hcol3
  unfold hasExplosiveTpl at htpl
  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.mem_finRange, true_and] at htpl
  rcases htpl with ⟨w, ⟨⟨⟨hc12, hc13⟩, hc23⟩, role, a, b,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd12, hd13⟩, hd23⟩, da1⟩, da2⟩, da3⟩, db1⟩, db2⟩, db3⟩, dc1⟩, dc2⟩, dc3⟩⟩⟩
  -- Pick clean z ∈ C w \ {x, y} matching BOTH x and y!
  have hpick_z : ∃ z ∈ C w, z ≠ x ∧ z ≠ y ∧
      c.color x z = prof8 (τ x) w ∧ c.color y z = prof8 (τ y) w := by
    let badx := (C w).filter (fun z => z ≠ x ∧ c.color x z ≠ prof8 (τ x) w)
    let bady := (C w).filter (fun z => z ≠ y ∧ c.color y z ≠ prof8 (τ y) w)
    have hbx : 3 * badx.card ≤ t := by
      have h1 := hτ x w
      have hsp : badx.card + dzIn c x (C w) (prof8 (τ x) w) ≤ (C w).card := by
        have hdj : Disjoint badx ((C w).filter (fun z => z ≠ x ∧ c.color x z = prof8 (τ x) w)) :=
          Finset.disjoint_left.mpr fun z h1' h2' =>
            (Finset.mem_filter.mp h1').2.2 (Finset.mem_filter.mp h2').2.2
        dsimp only [dzIn]
        rw [← Finset.card_union_of_disjoint hdj]
        exact Finset.card_le_card fun z hz => by
          rcases Finset.mem_union.mp hz with h | h <;> exact (Finset.mem_filter.mp h).1
      omega
    have hby : 3 * bady.card ≤ t := by
      have h1 := hτ y w
      have hsp : bady.card + dzIn c y (C w) (prof8 (τ y) w) ≤ (C w).card := by
        have hdj : Disjoint bady ((C w).filter (fun z => z ≠ y ∧ c.color y z = prof8 (τ y) w)) :=
          Finset.disjoint_left.mpr fun z h1' h2' =>
            (Finset.mem_filter.mp h1').2.2 (Finset.mem_filter.mp h2').2.2
        dsimp only [dzIn]
        rw [← Finset.card_union_of_disjoint hdj]
        exact Finset.card_le_card fun z hz => by
          rcases Finset.mem_union.mp hz with h | h <;> exact (Finset.mem_filter.mp h).1
      omega
    let excl := ({x, y} : Finset (Fin (6 * t + 1))) ∪ badx ∪ bady
    have hpos : 0 < (C w \ excl).card := by
      have h1 : (C w).card ≤ (C w \ excl).card + excl.card :=
        (Finset.card_le_card fun z hz => by
          by_cases hm : z ∈ excl
          · exact Finset.mem_union_right _ hm
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hm⟩)).trans
          (Finset.card_union_le _ _)
      have h2 : excl.card ≤ 2 + badx.card + bady.card := by
        have ha : excl.card ≤ ({x, y} ∪ badx).card + bady.card :=
          Finset.card_union_le ({x, y} ∪ badx) bady
        have hb : ({x, y} ∪ badx).card ≤ ({x, y} : Finset (Fin (6 * t + 1))).card + badx.card :=
          Finset.card_union_le ({x, y} : Finset (Fin (6 * t + 1))) badx
        have hc : ({x, y} : Finset (Fin (6 * t + 1))).card ≤ 2 := Finset.card_le_two (a := x) (b := y)
        omega
      have hcl := hC_lb w
      omega
    rcases Finset.card_pos.mp hpos with ⟨z, hz⟩
    have ⟨hzC, hzN⟩ := Finset.mem_sdiff.mp hz
    have hzx : z ≠ x := fun h => hzN (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h])))
    have hzy : z ≠ y := fun h => hzN (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h])))
    have hcxz : c.color x z = prof8 (τ x) w := by
      by_contra hne
      exact hzN (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzC, hzx, hne⟩)))
    have hcyz : c.color y z = prof8 (τ y) w := by
      by_contra hne
      exact hzN (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzC, hzy, hne⟩))
    exact ⟨z, hzC, hzx, hzy, hcxz, hcyz⟩
  rcases hpick_z with ⟨z, hzC, hzx, hzy, hcxz, hcyz⟩
  have hτz : τ z = ⟨w.val, by omega⟩ := hτ_clean w z hzC
  -- Select the center vertex ctrV ∈ {x, y, z} and its wing1 pair (w1, w2)
  let ctrV : Fin (6 * t + 1) := if role == 0 then x else if role == 1 then y else z
  let w1V : Fin (6 * t + 1) := if role == 0 then y else if role == 1 then x else x
  let w2V : Fin (6 * t + 1) := if role == 0 then z else if role == 1 then z else y
  let ctrI : Fin 8 := if role == 0 then τ x else if role == 1 then τ y else ⟨w.val, by omega⟩
  have hτ_ctr : τ ctrV = ctrI := by
    fin_cases role <;> simp [ctrV, ctrI, hτz]
  -- Pick clean p ∈ C a \ {x, y, z} matching ctrV (color prof8 ctrI a)
  have hpick_p : ∃ p ∈ C a, p ≠ x ∧ p ≠ y ∧ p ≠ z ∧ c.color ctrV p = prof8 ctrI a := by
    let badc := (C a).filter (fun p => p ≠ ctrV ∧ c.color ctrV p ≠ prof8 ctrI a)
    have hbc : 3 * badc.card ≤ t := by
      have h1 := hτ ctrV a; rw [hτ_ctr] at h1
      have hsp : badc.card + dzIn c ctrV (C a) (prof8 ctrI a) ≤ (C a).card := by
        have hdj : Disjoint badc ((C a).filter (fun p => p ≠ ctrV ∧ c.color ctrV p = prof8 ctrI a)) :=
          Finset.disjoint_left.mpr fun p h1' h2' =>
            (Finset.mem_filter.mp h1').2.2 (Finset.mem_filter.mp h2').2.2
        dsimp only [dzIn]
        rw [← Finset.card_union_of_disjoint hdj]
        exact Finset.card_le_card fun p hp => by
          rcases Finset.mem_union.mp hp with h | h <;> exact (Finset.mem_filter.mp h).1
      omega
    let excl := ({x, y, z} : Finset (Fin (6 * t + 1))) ∪ badc
    have hpos : 0 < (C a \ excl).card := by
      have h1 : (C a).card ≤ (C a \ excl).card + excl.card :=
        (Finset.card_le_card fun p hp => by
          by_cases hm : p ∈ excl
          · exact Finset.mem_union_right _ hm
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hm⟩)).trans
          (Finset.card_union_le _ _)
      have h2 : excl.card ≤ 3 + badc.card := by
        have ha : excl.card ≤ ({x, y, z} : Finset (Fin (6 * t + 1))).card + badc.card :=
          Finset.card_union_le ({x, y, z} : Finset (Fin (6 * t + 1))) badc
        have hb : ({x, y, z} : Finset (Fin (6 * t + 1))).card ≤ 3 := by
          have h1 := Finset.card_insert_le x {y, z}
          have h2 := Finset.card_le_two (a := y) (b := z)
          omega
        omega
      have hcl := hC_lb a
      omega
    rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
    have ⟨hpC, hpN⟩ := Finset.mem_sdiff.mp hp
    have hpx : p ≠ x := fun h => hpN (Finset.mem_union_left _ (by simp [h]))
    have hpy : p ≠ y := fun h => hpN (Finset.mem_union_left _ (by simp [h]))
    have hpz : p ≠ z := fun h => hpN (Finset.mem_union_left _ (by simp [h]))
    have hpc : p ≠ ctrV := by fin_cases role <;> simp [ctrV, hpx, hpy, hpz]
    have hcol : c.color ctrV p = prof8 ctrI a := by
      by_contra hne
      exact hpN (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpC, hpc, hne⟩))
    exact ⟨p, hpC, hpx, hpy, hpz, hcol⟩
  rcases hpick_p with ⟨p, hpC, hpx, hpy, hpz, hcp⟩
  -- Pick clean q ∈ C b \ {x, y, z, p} matching ctrV AND p!
  have hpick_q : ∃ q ∈ C b, q ≠ x ∧ q ≠ y ∧ q ≠ z ∧ q ≠ p ∧
      c.color ctrV q = prof8 ctrI b ∧ c.color p q = w6Color a b := by
    let badc := (C b).filter (fun q => q ≠ ctrV ∧ c.color ctrV q ≠ prof8 ctrI b)
    let badp := Finset.univ.filter (fun q => q ≠ p ∧ c.color p q ≠ w6Color (part p) (part q))
    have hbc : 3 * badc.card ≤ t := by
      have h1 := hτ ctrV b; rw [hτ_ctr] at h1
      have hsp : badc.card + dzIn c ctrV (C b) (prof8 ctrI b) ≤ (C b).card := by
        have hdj : Disjoint badc ((C b).filter (fun q => q ≠ ctrV ∧ c.color ctrV q = prof8 ctrI b)) :=
          Finset.disjoint_left.mpr fun q h1' h2' =>
            (Finset.mem_filter.mp h1').2.2 (Finset.mem_filter.mp h2').2.2
        dsimp only [dzIn]
        rw [← Finset.card_union_of_disjoint hdj]
        exact Finset.card_le_card fun q hq => by
          rcases Finset.mem_union.mp hq with h | h <;> exact (Finset.mem_filter.mp h).1
      omega
    have hbp : 200 * badp.card ≤ t := hC_clean a p hpC
    let excl := ({x, y, z, p} : Finset (Fin (6 * t + 1))) ∪ badc ∪ badp
    have hpos : 0 < (C b \ excl).card := by
      have h1 : (C b).card ≤ (C b \ excl).card + excl.card :=
        (Finset.card_le_card fun q hq => by
          by_cases hm : q ∈ excl
          · exact Finset.mem_union_right _ hm
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, hm⟩)).trans
          (Finset.card_union_le _ _)
      have h2 : excl.card ≤ 4 + badc.card + badp.card := by
        have ha : excl.card ≤ ({x, y, z, p} ∪ badc).card + badp.card :=
          Finset.card_union_le ({x, y, z, p} ∪ badc) badp
        have hb : ({x, y, z, p} ∪ badc).card ≤ ({x, y, z, p} : Finset (Fin (6 * t + 1))).card + badc.card :=
          Finset.card_union_le ({x, y, z, p} : Finset (Fin (6 * t + 1))) badc
        have hc : ({x, y, z, p} : Finset (Fin (6 * t + 1))).card ≤ 4 := by
          have h1 := Finset.card_insert_le x {y, z, p}
          have h2 := Finset.card_insert_le y {z, p}
          have h3 := Finset.card_le_two (a := z) (b := p)
          omega
        omega
      have hcl := hC_lb b
      omega
    rcases Finset.card_pos.mp hpos with ⟨q, hq⟩
    have ⟨hqC, hqN⟩ := Finset.mem_sdiff.mp hq
    have hqx : q ≠ x := fun h => hqN (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h])))
    have hqy : q ≠ y := fun h => hqN (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h])))
    have hqz : q ≠ z := fun h => hqN (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h])))
    have hqp : q ≠ p := fun h => hqN (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h])))
    have hqc : q ≠ ctrV := by fin_cases role <;> simp [ctrV, hqx, hqy, hqz]
    have hcq : c.color ctrV q = prof8 ctrI b := by
      by_contra hne
      exact hqN (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqC, hqc, hne⟩)))
    have hpq : c.color p q = w6Color a b := by
      by_contra hne
      exact hqN (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp, by
        rw [hC_part a p hpC, hC_part b q hqC]; exact hne⟩))
    exact ⟨q, hqC, hqx, hqy, hqz, hqp, hcq, hpq⟩
  rcases hpick_q with ⟨q, hqC, hqx, hqy, hqz, hqp, hcq, hpq⟩
  -- Assemble the rainbow Bowtie directly via `bowtie_of_five` in 3 role cases!
  fin_cases role
  · have hcx : ctrV = x := rfl
    have hci : ctrI = τ x := rfl
    rw [hcx, hci] at hcp hcq
    exact hno (bowtie_of_five c x y z p q
      hxy hzx.symm hpx.symm hqx.symm hzy.symm hpy.symm hqy.symm hpz.symm hqz.symm hqp.symm
      (by rw [hcxz]; exact hc12) (by rw [hcyz]; exact hc13)
      (by rw [hcp]; exact da1.symm) (by rw [hcq]; exact db1.symm) (by rw [hpq]; exact dc1.symm)
      (by rw [hcxz, hcyz]; exact hc23)
      (by rw [hcxz, hcp]; exact da2.symm) (by rw [hcxz, hcq]; exact db2.symm) (by rw [hcxz, hpq]; exact dc2.symm)
      (by rw [hcyz, hcp]; exact da3.symm) (by rw [hcyz, hcq]; exact db3.symm) (by rw [hcyz, hpq]; exact dc3.symm)
      (by rw [hcp, hcq]; exact hd12) (by rw [hcp, hpq]; exact hd13) (by rw [hcq, hpq]; exact hd23))
  · have hcy : ctrV = y := rfl
    have hci : ctrI = τ y := rfl
    rw [hcy, hci] at hcp hcq
    have hcyx : c.color y x = c.color x y := c.symm y x
    exact hno (bowtie_of_five c y x z p q
      hxy.symm hzy.symm hpy.symm hqy.symm hzx.symm hpx.symm hqx.symm hpz.symm hqz.symm hqp.symm
      (by rw [hcyx, hcyz]; exact hc13) (by rw [hcyx, hcxz]; exact hc12)
      (by rw [hcyx, hcp]; exact da1.symm) (by rw [hcyx, hcq]; exact db1.symm) (by rw [hcyx, hpq]; exact dc1.symm)
      (by rw [hcyz, hcxz]; exact hc23.symm)
      (by rw [hcyz, hcp]; exact da3.symm) (by rw [hcyz, hcq]; exact db3.symm) (by rw [hcyz, hpq]; exact dc3.symm)
      (by rw [hcxz, hcp]; exact da2.symm) (by rw [hcxz, hcq]; exact db2.symm) (by rw [hcxz, hpq]; exact dc2.symm)
      (by rw [hcp, hcq]; exact hd12) (by rw [hcp, hpq]; exact hd13) (by rw [hcq, hpq]; exact hd23))
  · have hcz : ctrV = z := rfl
    have hci : ctrI = ⟨w.val, by omega⟩ := rfl
    rw [hcz, hci] at hcp hcq
    have hczx : c.color z x = prof8 (τ x) w := by rw [c.symm]; exact hcxz
    have hczy : c.color z y = prof8 (τ y) w := by rw [c.symm]; exact hcyz
    exact hno (bowtie_of_five c z x y p q
      hzx hzy hpz.symm hqz.symm hxy hpx.symm hqx.symm hpy.symm hqy.symm hqp.symm
      (by rw [hczx, hczy]; exact hc23) (by rw [hczx]; exact hc12.symm)
      (by rw [hczx, hcp]; exact da2.symm) (by rw [hczx, hcq]; exact db2.symm) (by rw [hczx, hpq]; exact dc2.symm)
      (by rw [hczy]; exact hc13.symm)
      (by rw [hczy, hcp]; exact da3.symm) (by rw [hczy, hcq]; exact db3.symm) (by rw [hczy, hpq]; exact dc3.symm)
      (by rw [hcp]; exact da1.symm) (by rw [hcq]; exact db1.symm) (by rw [hpq]; exact dc1.symm)
      (by rw [hcp, hcq]; exact hd12) (by rw [hcp, hpq]; exact hd13) (by rw [hcq, hpq]; exact hd23))

/-- Direct DeepMind `FormalConjectures` `TopEdgeLabeling` bridge for `hasRainbow_Bowtie_of_near_W6`. -/
theorem fc_hasRainbow_Bowtie_of_near_W6 {n t : ℕ} (hn : n = 6 * t + 1) (ht : 601 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 6)) (hbal : EndToEnd.FCIsBalanced C)
    (part : Fin n → Fin 6)
    (hdef : 5000 * (Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 ≠ p.2 ∧ (EndToEnd.balancedColoringOfFC (by omega) hn C hbal).color p.1 p.2 ≠
        w6Color (part p.1) (part p.2))).card ≤ t * t) :
    ∃ f : graphBowtie.Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  subst hn
  have hr := hasRainbow_Bowtie_of_near_W6 (EndToEnd.balancedColoringOfFC (by omega) rfl C hbal)
    part ht hdef
  exact (EndToEnd.hasRainbow_iff_fc_copy (by omega) rfl C hbal graphBowtie).mp hr

end Erdos811.BowtieW6BarrierAndRigidity
