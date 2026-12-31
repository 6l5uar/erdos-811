import Erdos811.Core
import Erdos811.SlackEndToEnd
import Erdos811.ZeroDensityBarriers
import Erdos811.UniversalPackingLaw
import Erdos811.AugmentingPackingLaw
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Universal Critical-Vertex 2-for-1 Augmenting Packing Law (`UniversalAugmentingPacking.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

Unifies Wave 13's graph-specific 2-for-1 block-swap proofs (`r K₄`, `r K₅`, `r K₄⁻`, `r B₃`)
into two general, citation-free, regularity-lemma-free theorems:

1. **Master Critical-Vertex 2-for-1 Theorem (`hasRainbow_r_critical_vertex_of_hom_lb`):**
   Works for EVERY finite graph `F` on `Fin (v + 1)` with a distinguished edge `u₀ w₀`
   (zero `fin_cases`!).
2. **Universal Clique Augmenting Packing Law (`hasBalancedRainbowPropertyAt_r_Kk_augmenting`):**
   Breaks Wave 12's Turán slope `(k - 1) * C(k, 2)` down to `(k - 2) * C(k, 2) + 1`
   for **ALL `k ≥ 3` and ALL `r ≥ 1`** simultaneously:
   - `r K₄`: **`m ≥ 13r + 641`** (beats Wave 12 `18r + 50` and Wave 13 `16r + 800`!)
   - `r K₅`: **`m ≥ 31r + 9559`** (beats Wave 12 `40r + 441` and Wave 13 `39r + 1000`!)
   - `r K₆`: **`m ≥ 61r + 97590`** (beats Wave 12 `75r + 2735`!)
3. **Universal Critical-Chromatic Augmenting Packing Law
   (`hasBalancedRainbowPropertyAt_r_critical_chromatic`):**
   For ANY `F` whose vertex-deleted subgraph `F - w₀` is `χ₁`-colorable with part sizes `a`,
   gives slope `((deg_F w₀ - 1) * e(F) + 1) * r + O_{F}(1)`, plus direct `FormalConjectures`
   `TopEdgeLabeling` bridges (`fc_*`).
-/

namespace Erdos811.UniversalAugmentingPacking

open Finset SimpleGraph Erdos811 Erdos811.EndToEnd Erdos811.ZeroDensityBarriers
open Erdos811.UniversalPackingLaw Erdos811.AugmentingPackingLaw
open scoped BigOperators Classical

/-! ### 1. Single-Edge Deletion & Homomorphism Lower Bound -/

/-- Delete the single edge `s(u₀, w₀)` from `F`. -/
def deleteEdge {v : ℕ} (F : SimpleGraph (Fin v)) (u₀ w₀ : Fin v) : SimpleGraph (Fin v) where
  Adj x y := F.Adj x y ∧ s(x, y) ≠ s(u₀, w₀)
  symm := ⟨fun x y h => ⟨F.symm.symm x y h.1, by intro he; exact h.2 (by rwa [Sym2.eq_swap] at he)⟩⟩
  loopless := ⟨fun x h => F.loopless.irrefl x h.1⟩

instance instDecidableRelDeleteEdge {v : ℕ} (F : SimpleGraph (Fin v)) [DecidableRel F.Adj]
    (u₀ w₀ : Fin v) : DecidableRel (deleteEdge F u₀ w₀).Adj := fun x y => by
  change Decidable (F.Adj x y ∧ s(x, y) ≠ s(u₀, w₀)); infer_instance

lemma deleteEdge_edgeFinset_eq_erase {v : ℕ} (F : SimpleGraph (Fin v)) [DecidableRel F.Adj]
    (u₀ w₀ : Fin v) :
    (deleteEdge F u₀ w₀).edgeFinset = F.edgeFinset.erase s(u₀, w₀) := by
  ext e
  refine Sym2.ind (fun x y => ?_) e
  simp only [SimpleGraph.mem_edgeFinset, Finset.mem_erase, SimpleGraph.mem_edgeSet]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

lemma card_deleteEdge_edgeFinset {v : ℕ} (F : SimpleGraph (Fin v)) [DecidableRel F.Adj]
    (u₀ w₀ : Fin v) (huw : F.Adj u₀ w₀) :
    (deleteEdge F u₀ w₀).edgeFinset.card = F.edgeFinset.card - 1 := by
  rw [deleteEdge_edgeFinset_eq_erase,
      Finset.card_erase_of_mem (SimpleGraph.mem_edgeFinset.mpr huw)]

/-- Vertex-deletion homomorphism lower bound:
`(n - b * (n - d)) * hom(F - w₀, G) ≤ hom(F - u₀w₀, G)` in every `d`-regular graph `G`,
where `b = |N_F(w₀) \ {u₀}|`. -/
theorem card_hom_deleteEdge_ge {v n d : ℕ} (F : SimpleGraph (Fin (v + 1))) [DecidableRel F.Adj]
    (u₀ w₀ : Fin (v + 1)) (huw : F.Adj u₀ w₀)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ x : Fin n, (G.neighborFinset x).card = d) :
    (n - ((F.neighborFinset w₀).erase u₀).card * (n - d)) *
      (graphHoms (F.comap w₀.succAbove) G).card ≤
    (graphHoms (deleteEdge F u₀ w₀) G).card := by
  have _ := huw
  let F₁ : SimpleGraph (Fin v) := F.comap w₀.succAbove
  let nbrIdx : Finset (Fin v) := Finset.univ.filter fun i : Fin v =>
    (deleteEdge F u₀ w₀).Adj (w₀.succAbove i) w₀
  have hnbr_card : nbrIdx.card = ((F.neighborFinset w₀).erase u₀).card := by
    refine Finset.card_bij (fun i _ => w₀.succAbove i) ?_ ?_ ?_
    · intro i hi
      have ha := (Finset.mem_filter.mp hi).2
      refine Finset.mem_erase.mpr ⟨fun heq => ha.2 ?_, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha.1.symm⟩
      rw [heq]
    · intro i₁ _ i₂ _ h; exact Fin.succAbove_right_injective h
    · intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxu, hxn⟩
      have hxw : x ≠ w₀ := F.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hxn).symm
      rcases Fin.exists_succAbove_eq hxw with ⟨i, rfl⟩
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hxn).symm, ?_⟩, rfl⟩
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxu h1
      · exact hxw h1
  let S (f : Fin v → Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun y : Fin n => ∀ i ∈ nbrIdx, G.Adj (f i) y
  have hS_lb : ∀ f : Fin v → Fin n,
      n - ((F.neighborFinset w₀).erase u₀).card * (n - d) ≤ (S f).card := by
    intro f
    have hsub : Finset.univ \ S f ⊆
        nbrIdx.biUnion fun i => Finset.univ \ G.neighborFinset (f i) := by
      intro y hy
      have hnot := (Finset.mem_sdiff.mp hy).2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
      rcases hnot with ⟨i, hi, hna⟩
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun hm => hna ((SimpleGraph.mem_neighborFinset _ _ _).mp hm)⟩⟩
    have hbad : (Finset.univ \ S f).card ≤ nbrIdx.card * (n - d) := by
      calc (Finset.univ \ S f).card
          ≤ ∑ i ∈ nbrIdx, (Finset.univ \ G.neighborFinset (f i)).card :=
              (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ = ∑ _i ∈ nbrIdx, (n - d) := Finset.sum_congr rfl fun i _ => by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
                  Finset.card_univ, Fintype.card_fin, hreg (f i)]
        _ = nbrIdx.card * (n - d) := by simp [Finset.sum_const, smul_eq_mul]
    have hsd : (Finset.univ \ S f).card = n - (S f).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]
    rw [hnbr_card] at hbad
    omega
  let Sig := (graphHoms F₁ G).sigma S
  have hSig_lb : (n - ((F.neighborFinset w₀).erase u₀).card * (n - d)) *
      (graphHoms F₁ G).card ≤ Sig.card := by
    rw [Finset.card_sigma, mul_comm]
    calc (graphHoms F₁ G).card * (n - ((F.neighborFinset w₀).erase u₀).card * (n - d))
        = ∑ _f ∈ graphHoms F₁ G, (n - ((F.neighborFinset w₀).erase u₀).card * (n - d)) := by
            simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ f ∈ graphHoms F₁ G, (S f).card := Finset.sum_le_sum fun f _ => hS_lb f
  have hSig_le : Sig.card ≤ (graphHoms (deleteEdge F u₀ w₀) G).card := by
    refine Finset.card_le_card_of_injOn
      (fun p : (f : Fin v → Fin n) × Fin n => Fin.insertNth w₀ p.2 p.1) ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hf, hy⟩
      have hfa := (Finset.mem_filter.mp hf).2
      have hya := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩
      by_cases ha : a = w₀ <;> by_cases hb : b = w₀
      · rw [ha, hb] at hab; exact ((deleteEdge F u₀ w₀).loopless.irrefl _ hab).elim
      · rcases Fin.exists_succAbove_eq hb with ⟨j, rfl⟩
        rw [ha]; simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        exact (hya j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (deleteEdge F u₀ w₀).symm.symm _ _ (by rwa [ha] at hab)⟩)).symm
      · rcases Fin.exists_succAbove_eq ha with ⟨i, rfl⟩
        rw [hb]; simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        exact hya i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hb] at hab⟩)
      · rcases Fin.exists_succAbove_eq ha with ⟨i, rfl⟩
        rcases Fin.exists_succAbove_eq hb with ⟨j, rfl⟩
        simp only [Fin.insertNth_apply_succAbove]
        exact hfa i j hab.1
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.1 = p₂.1 := funext fun i => by
        have := congrFun heq (w₀.succAbove i)
        simpa only [Fin.insertNth_apply_succAbove] using this
      have h2 : p₁.2 = p₂.2 := by
        have := congrFun heq w₀
        simpa only [Fin.insertNth_apply_same] using this
      exact Sigma.ext h1 (heq_of_eq h2)
  exact hSig_lb.trans hSig_le

/-! ### 2. Generic Tuple-Restriction Counting Helpers (Zero `fin_cases`!) -/

private lemma sum_completions_le_general {m s e : ℕ} (he : 1 ≤ e)
    (B : Fin s → Finset (Fin m))
    (hcardB : ∀ i : Fin s, (B i).card = e)
    (hdisjB : ∀ i j : Fin s, i ≠ j → Disjoint (B i) (B j))
    (H : Fin m → ℕ) (M_cap H_thresh : ℕ)
    (hcap : ∀ i : Fin s, ∀ a ∈ B i, H a ≤ M_cap)
    (hno2 : ∀ i : Fin s, ∀ a₁ ∈ B i, ∀ a₂ ∈ B i, a₁ ≠ a₂ → H_thresh < H a₁ → H a₂ ≤ H_thresh) :
    ∑ a ∈ Finset.univ.biUnion B, H a ≤ s * M_cap + s * (e - 1) * H_thresh := by
  by_cases hTM : H_thresh ≤ M_cap
  · exact sum_completions_le_of_no_two_heavy B hcardB hdisjB H M_cap H_thresh hcap hno2 hTM
  · have hpw : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint B :=
      fun i _ j _ h => hdisjB i j h
    rw [Finset.sum_biUnion hpw]
    calc ∑ i : Fin s, ∑ a ∈ B i, H a
        ≤ ∑ i : Fin s, ∑ _a ∈ B i, M_cap :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a ha => hcap i a ha
      _ = s * (e * M_cap) := by
            simp [hcardB, Finset.sum_const, smul_eq_mul]
      _ ≤ s * (M_cap + (e - 1) * H_thresh) := Nat.mul_le_mul_left s (by
            have h1 : e * M_cap = M_cap + (e - 1) * M_cap := by
              conv_lhs => rw [show e = (e - 1) + 1 by omega, add_mul, one_mul]
              ring
            rw [h1]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (le_of_not_ge hTM)) _)
      _ = s * M_cap + s * (e - 1) * H_thresh := by ring

/-- Count `q : Fin (v+1) → Fin n` with one fixed coordinate `q j = z` and one color-`a` edge
`(x, y)` where `x ≠ y` and `y ≠ j`: `≤ n^(v-1) * t`. -/
private lemma card_fixed_vertex_and_edge_le {n m t v : ℕ} (c : BalancedColoring n m t)
    (j x y : Fin (v + 1)) (hxy : x ≠ y) (hjy : j ≠ y) (z : Fin n) (a : Fin m) :
    (Finset.univ.filter fun q : Fin (v + 1) → Fin n =>
      q j = z ∧ q x ≠ q y ∧ c.color (q x) (q y) = a).card ≤ n ^ (v - 1) * t := by
  let R : Finset (Fin (v + 1)) := (Finset.univ.erase j).erase y
  have hR_card : R.card = v - 1 := by
    have hj : j ∈ (Finset.univ : Finset (Fin (v + 1))) := Finset.mem_univ _
    have hy : y ∈ (Finset.univ : Finset (Fin (v + 1))).erase j := Finset.mem_erase.mpr ⟨hjy.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hj, Finset.card_univ, Fintype.card_fin]
    omega
  let base := R → Fin n
  let xVal (g : base) : Fin n := if hx : x = j then z else g ⟨x, Finset.mem_erase.mpr ⟨hxy, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩⟩
  let colNbr (u : Fin n) : Finset (Fin n) := Finset.univ.filter fun w => w ≠ u ∧ c.color u w = a
  let Sig := (Finset.univ : Finset base).sigma fun g => colNbr (xVal g)
  have hle : (Finset.univ.filter fun q : Fin (v + 1) → Fin n =>
      q j = z ∧ q x ≠ q y ∧ c.color (q x) (q y) = a).card ≤ Sig.card :=
    Finset.card_le_card_of_injOn (fun q => ⟨fun r => q r.1, q y⟩)
      (fun q hq => by
        rcases (Finset.mem_filter.mp hq).2 with ⟨hqj, hne, hc⟩
        have hxv : xVal (fun r => q r.1) = q x := by
          dsimp [xVal]; split_ifs with hx
          · exact hx ▸ hqj.symm
          · rfl
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hxv]; exact hne.symm, by rw [hxv]; exact hc⟩⟩)
      (fun q₁ hq₁ q₂ hq₂ heq => by
        have h1 : (fun r : R => q₁ r.1) = (fun r : R => q₂ r.1) := congrArg Sigma.fst heq
        have h2 : q₁ y = q₂ y := eq_of_heq (Sigma.mk.inj heq).2
        funext i
        by_cases hiy : i = y
        · exact hiy ▸ h2
        · by_cases hij : i = j
          · rw [hij, (Finset.mem_filter.mp hq₁).2.1, (Finset.mem_filter.mp hq₂).2.1]
          · exact congrFun h1 ⟨i, Finset.mem_erase.mpr ⟨hiy, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩⟩⟩)
  refine hle.trans (le_of_eq ?_)
  rw [Finset.card_sigma]
  have hcn : ∀ g : base, (colNbr (xVal g)).card = t := fun g => c.deg_eq (xVal g) a
  calc ∑ g : base, (colNbr (xVal g)).card
      = ∑ _g : base, t := Finset.sum_congr rfl fun g _ => hcn g
    _ = n ^ (v - 1) * t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_coe, hR_card, smul_eq_mul]

/-- Count `q : Fin (v+1) → Fin n` with two color-fixed edges `(x₁, y₁)` (color `a₁`) and
`(x₂, y₂)` (color `a₂`) where `y₁ ≠ y₂`, `x₁ ∉ {y₁, y₂}`, `x₂ ∉ {y₁, y₂}`: `≤ n^(v-1) * t²`. -/
private lemma card_two_colored_edges_le {n m t v : ℕ} (c : BalancedColoring n m t)
    (x₁ y₁ x₂ y₂ : Fin (v + 1)) (hy : y₁ ≠ y₂)
    (hx11 : x₁ ≠ y₁) (hx12 : x₁ ≠ y₂) (hx21 : x₂ ≠ y₁) (hx22 : x₂ ≠ y₂)
    (a₁ a₂ : Fin m) :
    (Finset.univ.filter fun q : Fin (v + 1) → Fin n =>
      q x₁ ≠ q y₁ ∧ c.color (q x₁) (q y₁) = a₁ ∧
      q x₂ ≠ q y₂ ∧ c.color (q x₂) (q y₂) = a₂).card ≤ n ^ (v - 1) * t ^ 2 := by
  let R : Finset (Fin (v + 1)) := (Finset.univ.erase y₁).erase y₂
  have hR_card : R.card = v - 1 := by
    have h1 : y₁ ∈ (Finset.univ : Finset (Fin (v + 1))) := Finset.mem_univ _
    have h2 : y₂ ∈ (Finset.univ : Finset (Fin (v + 1))).erase y₁ := Finset.mem_erase.mpr ⟨hy.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, Finset.card_univ, Fintype.card_fin]
    omega
  have hx1R : x₁ ∈ R := Finset.mem_erase.mpr ⟨hx12, Finset.mem_erase.mpr ⟨hx11, Finset.mem_univ _⟩⟩
  have hx2R : x₂ ∈ R := Finset.mem_erase.mpr ⟨hx22, Finset.mem_erase.mpr ⟨hx21, Finset.mem_univ _⟩⟩
  let base := R → Fin n
  let colNbr (a : Fin m) (u : Fin n) : Finset (Fin n) := Finset.univ.filter fun w => w ≠ u ∧ c.color u w = a
  let Sig := (Finset.univ : Finset base).sigma fun g => colNbr a₁ (g ⟨x₁, hx1R⟩) ×ˢ colNbr a₂ (g ⟨x₂, hx2R⟩)
  have hle : (Finset.univ.filter fun q : Fin (v + 1) → Fin n =>
      q x₁ ≠ q y₁ ∧ c.color (q x₁) (q y₁) = a₁ ∧
      q x₂ ≠ q y₂ ∧ c.color (q x₂) (q y₂) = a₂).card ≤ Sig.card :=
    Finset.card_le_card_of_injOn (fun q => ⟨fun r => q r.1, (q y₁, q y₂)⟩)
      (fun q hq => by
        rcases (Finset.mem_filter.mp hq).2 with ⟨h1, hc1, h2, hc2⟩
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm, hc1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.symm, hc2⟩⟩⟩)
      (fun q₁ _ q₂ _ heq => by
        have h1 : (fun r : R => q₁ r.1) = (fun r : R => q₂ r.1) := congrArg Sigma.fst heq
        have h2 : (q₁ y₁, q₁ y₂) = (q₂ y₁, q₂ y₂) := eq_of_heq (Sigma.mk.inj heq).2
        funext i
        by_cases hi1 : i = y₁
        · exact hi1 ▸ congrArg Prod.fst h2
        · by_cases hi2 : i = y₂
          · exact hi2 ▸ congrArg Prod.snd h2
          · exact congrFun h1 ⟨i, Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ _⟩⟩⟩)
  refine hle.trans (le_of_eq ?_)
  rw [Finset.card_sigma]
  have hcn : ∀ g : base, (colNbr a₁ (g ⟨x₁, hx1R⟩) ×ˢ colNbr a₂ (g ⟨x₂, hx2R⟩)).card = t ^ 2 := fun g => by
    rw [Finset.card_product, c.deg_eq, c.deg_eq]; ring
  calc ∑ g : base, (colNbr a₁ (g ⟨x₁, hx1R⟩) ×ˢ colNbr a₂ (g ⟨x₂, hx2R⟩)).card
      = ∑ _g : base, t ^ 2 := Finset.sum_congr rfl fun g _ => hcn g
    _ = n ^ (v - 1) * t ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_coe, hR_card, smul_eq_mul]

/-- Given two distinct undirected edges `s(a₁, b₁) ≠ s(a₂, b₂)` with `aᵢ ≠ bᵢ`, pick
distinct endpoints `y₁ ∈ {a₁, b₁} \ {a₂, b₂}` and `y₂ ∈ {a₂, b₂} \ {a₁, b₁}`. -/
private lemma exists_private_endpoints {v : ℕ} {a₁ b₁ a₂ b₂ : Fin v}
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂) (hne : s(a₁, b₁) ≠ s(a₂, b₂)) :
    ∃ x₁ y₁ x₂ y₂ : Fin v,
      s(x₁, y₁) = s(a₁, b₁) ∧ s(x₂, y₂) = s(a₂, b₂) ∧
      y₁ ≠ y₂ ∧ x₁ ≠ y₁ ∧ x₁ ≠ y₂ ∧ x₂ ≠ y₁ ∧ x₂ ≠ y₂ := by
  by_cases ha1 : a₁ = a₂
  · subst ha1
    have hb : b₁ ≠ b₂ := fun h => hne (by rw [h])
    exact ⟨a₁, b₁, a₁, b₂, rfl, rfl, hb, h1, h2, h1, h2⟩
  · by_cases ha1b2 : a₁ = b₂
    · subst ha1b2
      have hb : b₁ ≠ a₂ := fun h => hne (by rw [h, Sym2.eq_swap])
      exact ⟨a₁, b₁, a₁, a₂, rfl, Sym2.eq_swap, hb, h1, h2.symm, h1, h2.symm⟩
    · by_cases hb1a2 : b₁ = a₂
      · subst hb1a2
        exact ⟨b₁, a₁, b₁, b₂, Sym2.eq_swap, rfl, ha1b2, h1.symm, h2, h1.symm, h2⟩
      · by_cases hb1b2 : b₁ = b₂
        · subst hb1b2
          exact ⟨b₁, a₁, b₁, a₂, Sym2.eq_swap, Sym2.eq_swap, ha1, h1.symm, h2.symm, h1.symm, h2.symm⟩
        · exact ⟨b₁, a₁, b₂, a₂, Sym2.eq_swap, Sym2.eq_swap, ha1, h1.symm, hb1a2, Ne.symm ha1b2, h2.symm⟩

/-- Count `q : Fin (v+1) → Fin n` whose two distinct edges `s(a₁, b₁) ≠ s(a₂, b₂)` receive
the same color: `≤ n^v * t`. -/
private lemma card_same_color_pair_le {n m t v : ℕ} (c : BalancedColoring n m t)
    {a₁ b₁ a₂ b₂ : Fin (v + 1)} (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂) (hne : s(a₁, b₁) ≠ s(a₂, b₂)) :
    (Finset.univ.filter fun q : Fin (v + 1) → Fin n =>
      q a₁ ≠ q b₁ ∧ q a₂ ≠ q b₂ ∧ c.color (q a₁) (q b₁) = c.color (q a₂) (q b₂)).card ≤ n ^ v * t := by
  have hy_ex : ∃ x₂ y₂ : Fin (v + 1), s(x₂, y₂) = s(a₂, b₂) ∧ y₂ ≠ a₁ ∧ y₂ ≠ b₁ := by
    by_cases ha : a₂ = a₁ ∨ a₂ = b₁
    · refine ⟨a₂, b₂, rfl, ?_, ?_⟩
      · intro h; rcases ha with rfl | rfl
        · exact h2 h.symm
        · exact hne (by rw [h, Sym2.eq_swap])
      · intro h; rcases ha with rfl | rfl
        · exact hne (by rw [h])
        · exact h2 h.symm
    · push Not at ha
      exact ⟨b₂, a₂, Sym2.eq_swap, ha.1, ha.2⟩
  rcases hy_ex with ⟨x₂, y₂, hs2, hy1, hy2⟩
  have hcol_eq : ∀ q : Fin (v + 1) → Fin n,
      c.color (q a₁) (q b₁) = c.color (q a₂) (q b₂) ↔
      c.color (q a₁) (q b₁) = c.color (q x₂) (q y₂) := fun q => by
    rcases Sym2.eq_iff.mp hs2 with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · rw [hxa, hyb]
    · rw [hxb, hya, c.symm (q b₂) (q a₂)]
  have hne2 : ∀ q : Fin (v + 1) → Fin n, q a₂ ≠ q b₂ ↔ q x₂ ≠ q y₂ := fun q => by
    rcases Sym2.eq_iff.mp hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact ne_comm
  have hx2_ne_y2 : x₂ ≠ y₂ := by
    rcases Sym2.eq_iff.mp hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2
    · exact h2.symm
  let R : Finset (Fin (v + 1)) := Finset.univ.erase y₂
  have hR_card : R.card = v := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  let base := R → Fin n
  let colNbr (u : Fin n) (a : Fin m) : Finset (Fin n) := Finset.univ.filter fun w => w ≠ u ∧ c.color u w = a
  let Sig := (Finset.univ : Finset base).sigma fun g =>
    colNbr (g ⟨x₂, Finset.mem_erase.mpr ⟨hx2_ne_y2, Finset.mem_univ _⟩⟩)
      (c.color (g ⟨a₁, Finset.mem_erase.mpr ⟨hy1.symm, Finset.mem_univ _⟩⟩)
               (g ⟨b₁, Finset.mem_erase.mpr ⟨hy2.symm, Finset.mem_univ _⟩⟩))
  have hle : (Finset.univ.filter fun q : Fin (v + 1) → Fin n =>
      q a₁ ≠ q b₁ ∧ q a₂ ≠ q b₂ ∧ c.color (q a₁) (q b₁) = c.color (q a₂) (q b₂)).card ≤ Sig.card :=
    Finset.card_le_card_of_injOn (fun q => ⟨fun r => q r.1, q y₂⟩)
      (fun q hq => by
        rcases (Finset.mem_filter.mp hq).2 with ⟨_, hq2, hqc⟩
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ((hne2 q).mp hq2).symm, ((hcol_eq q).mp hqc).symm⟩⟩)
      (fun q₁ _ q₂ _ heq => by
        have h1' : (fun r : R => q₁ r.1) = (fun r : R => q₂ r.1) := congrArg Sigma.fst heq
        have h2' : q₁ y₂ = q₂ y₂ := eq_of_heq (Sigma.mk.inj heq).2
        funext i
        by_cases hi : i = y₂
        · exact hi ▸ h2'
        · exact congrFun h1' ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩)
  refine hle.trans (le_of_eq ?_)
  rw [Finset.card_sigma]
  calc ∑ g : base, (colNbr (g ⟨x₂, Finset.mem_erase.mpr ⟨hx2_ne_y2, Finset.mem_univ _⟩⟩)
          (c.color (g ⟨a₁, Finset.mem_erase.mpr ⟨hy1.symm, Finset.mem_univ _⟩⟩)
                   (g ⟨b₁, Finset.mem_erase.mpr ⟨hy2.symm, Finset.mem_univ _⟩⟩))).card
      = ∑ _g : base, t := Finset.sum_congr rfl fun _ _ => c.deg_eq _ _
    _ = n ^ v * t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_coe, hR_card, smul_eq_mul]

/-- Helper to evaluate `c.color (q x) (q y) = col` across `Sym2` swap. -/
private lemma color_sym2_eq {n m t v : ℕ} (c : BalancedColoring n m t) (q : Fin v → Fin n)
    {x₁ y₁ x₂ y₂ : Fin v} (hs : s(x₁, y₁) = s(x₂, y₂)) :
    c.color (q x₁) (q y₁) = c.color (q x₂) (q y₂) := by
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact c.symm _ _

private lemma ne_of_sym2_eq {n v : ℕ} (q : Fin v → Fin n)
    {x₁ y₁ x₂ y₂ : Fin v} (hs : s(x₁, y₁) = s(x₂, y₂)) (h : q x₂ ≠ q y₂) :
    q x₁ ≠ q y₁ := by
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.symm

/-! ### 3. Master Critical-Vertex 2-for-1 Augmenting Theorem -/

/-- **Master Critical-Vertex 2-for-1 Augmenting Packing Theorem (Zero `fin_cases`!).**
For ANY finite graph `F` on `Fin (v + 1)` (`2 ≤ v`, `2 ≤ e(F)`) with any edge `u₀ w₀`,
if the specified counting inequality holds for every `s < r` and every color set `C₀` of
cardinality `m - s * e(F)`, then every balanced `m`-coloring of `K_{mt+1}` contains
`r` vertex- and color-disjoint rainbow copies of `F`. -/
theorem hasRainbow_r_critical_vertex_of_hom_lb {n m t v r : ℕ}
    (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin (v + 1))) [DecidableRel F.Adj]
    (u₀ w₀ : Fin (v + 1)) (huw : F.Adj u₀ w₀)
    (hv : 2 ≤ v) (he : 2 ≤ F.edgeFinset.card) (hr : 1 ≤ r)
    (hcnt : ∀ (s : ℕ), s < r → ∀ (C0 : Finset (Fin m)),
      C0.card = m - s * F.edgeFinset.card →
      let G := colorSubgraph c C0
      let d := C0.card * t
      let H₁ := (graphHoms (F.comap w₀.succAbove) G).card
      let e := F.edgeFinset.card
      let b := ((F.neighborFinset w₀).erase u₀).card
      s * (H₁ * t) +
        s * (e - 1) * ((v + 1) ^ 2 * n ^ (v - 1) * t + (e - 1) ^ 2 * n ^ (v - 1) * t ^ 2) +
        (v + 1).choose 2 * n ^ v + s * (v + 1) ^ 2 * n ^ v + e.choose 2 * n ^ v * t <
      (n - b * (n - d)) * H₁) :
    HasRainbow c (graphDisjointCopies r F) := by
  have _ := hv
  let e := F.edgeFinset.card
  let b := ((F.neighborFinset w₀).erase u₀).card
  let Fdel := deleteEdge F u₀ w₀
  let F₁ : SimpleGraph (Fin v) := F.comap w₀.succAbove
  by_contra hno
  have hno_d : ¬ HasDisjointRainbowCopies c F r :=
    fun h => hno (hasRainbow_disjointCopies_of_hasDisjoint c F h)
  rcases exists_maximal_disjointCopies c F hr hno_d with
    ⟨s, hs_lt, ⟨f, hrain, hdisjV, hdisjC⟩, hmax⟩
  let B : Fin s → Finset (Fin m) := fun i => edgeColorSet c F (f i)
  let W : Finset (Fin m) := Finset.univ.biUnion B
  let C0 : Finset (Fin m) := Finset.univ \ W
  let VM : Finset (Fin n) := Finset.univ.biUnion fun i : Fin s => Finset.univ.image (f i)
  let G := colorSubgraph c C0
  let d := C0.card * t
  have hreg : ∀ x : Fin n, (G.neighborFinset x).card = d := card_neighborFinset_colorSubgraph c C0
  have hcardB : ∀ i : Fin s, (B i).card = e := fun i => card_edgeColorSet_eq c F (f i) (hrain i)
  have hcardW : W.card = s * e := by
    rw [Finset.card_biUnion (fun i _ j _ h => hdisjC i j h)]
    calc ∑ i : Fin s, (B i).card = ∑ _i : Fin s, e := Finset.sum_congr rfl fun i _ => hcardB i
      _ = s * e := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hC0_card : C0.card = m - s * e := by
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
    rw [Finset.card_univ, Fintype.card_fin] at hsd
    change (Finset.univ \ W).card = m - s * e
    omega
  have hcardVM : VM.card ≤ s * (v + 1) :=
    Finset.card_biUnion_le.trans (by
      calc ∑ i : Fin s, (Finset.univ.image (f i)).card
          ≤ ∑ _i : Fin s, (v + 1) := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
        _ = s * (v + 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  have hFdel_card : Fdel.edgeFinset.card = e - 1 := card_deleteEdge_edgeFinset F u₀ w₀ huw
  have hu_ne_w : u₀ ≠ w₀ := F.ne_of_adj huw
  rcases Fin.exists_succAbove_eq hu_ne_w with ⟨i_u, hi_u⟩
  let Good := Finset.univ.filter fun q : Fin (v + 1) → Fin n =>
    Function.Injective q ∧ (∀ j : Fin (v + 1), q j ∉ VM) ∧
    (∀ x y : Fin (v + 1), Fdel.Adj x y → G.Adj (q x) (q y)) ∧
    (∀ x₁ y₁ x₂ y₂ : Fin (v + 1), F.Adj x₁ y₁ → F.Adj x₂ y₂ →
      c.color (q x₁) (q y₁) = c.color (q x₂) (q y₂) → s(x₁, y₁) = s(x₂, y₂))
  have hgood_emb : ∀ q ∈ Good,
      (∀ i : Fin s, Disjoint (Finset.univ.image q) (Finset.univ.image (f i))) ∧
      edgeColorSet c F q ⊆ insert (c.color (q u₀) (q w₀)) C0 := by
    intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨_, hnoVM, hadj, _⟩
    refine ⟨fun i => ?_, fun col hcol => ?_⟩
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j, _, rfl⟩
      exact hnoVM j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx2⟩)
    · rcases Finset.mem_image.mp hcol with ⟨ed, hed, rfl⟩
      refine Sym2.ind (fun x y hxy => ?_) ed hed
      have hf_xy : F.Adj x y := SimpleGraph.mem_edgeFinset.mp hxy
      by_cases hs : s(x, y) = s(u₀, w₀)
      · change c.color (q x) (q y) ∈ _
        rw [color_sym2_eq c q hs]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hadj x y ⟨hf_xy, hs⟩).2
  have hclose_in_W : ∀ q ∈ Good, c.color (q u₀) (q w₀) ∈ W := by
    intro q hq; by_contra hnotW
    have hcC0 : c.color (q u₀) (q w₀) ∈ C0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotW⟩
    rcases (Finset.mem_filter.mp hq).2 with ⟨hinj, _, _, hrainq⟩
    exact not_disjoint_copy_in_C0 c F f hrain hdisjV hdisjC hmax
      ⟨q, hinj⟩ hrainq (hgood_emb q hq).1
      ((hgood_emb q hq).2.trans (Finset.insert_subset hcC0 (Finset.Subset.refl C0)))
  let GoodA (a : Fin m) := Good.filter fun q => c.color (q u₀) (q w₀) = a
  let H (a : Fin m) : ℕ := (GoodA a).card
  let H₁ := (graphHoms F₁ G).card
  have hsum_H : ∑ a ∈ W, H a = Good.card := by
    have hdisj : (W : Set (Fin m)).PairwiseDisjoint GoodA := by
      intro a₁ _ a₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro q h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext q; simp only [Finset.mem_biUnion, GoodA, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hq, _⟩ => hq, fun hq => ⟨_, hclose_in_W q hq, hq, rfl⟩⟩
  have hcap : ∀ i : Fin s, ∀ a ∈ B i, H a ≤ H₁ * t := by
    intro _ a _
    let colNbr (u : Fin n) : Finset (Fin n) := Finset.univ.filter fun y => y ≠ u ∧ c.color u y = a
    let Sig := (graphHoms F₁ G).sigma fun g => colNbr (g i_u)
    have hle : (GoodA a).card ≤ Sig.card :=
      Finset.card_le_card_of_injOn (fun q => ⟨fun i => q (w₀.succAbove i), q w₀⟩)
        (fun q hq => by
          rcases Finset.mem_filter.mp hq with ⟨hqG, hcol⟩
          rcases (Finset.mem_filter.mp hqG).2 with ⟨hinj, _, hadj, _⟩
          have hf_mem : (fun i => q (w₀.succAbove i)) ∈ graphHoms F₁ G :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i₁ i₂ h12 => by
              refine hadj (w₀.succAbove i₁) (w₀.succAbove i₂) ⟨h12, ?_⟩
              intro hs
              rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h, _⟩
              · exact Fin.succAbove_ne w₀ i₂ h
              · exact Fin.succAbove_ne w₀ i₁ h⟩
          have hne_uw : q w₀ ≠ q u₀ := fun h => hu_ne_w (hinj h).symm
          exact Finset.mem_sigma.mpr ⟨hf_mem, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by dsimp only; rw [hi_u]; exact hne_uw, by dsimp only; rw [hi_u]; exact hcol⟩⟩)
        (fun q₁ _ q₂ _ heq => by
          have h1 : (fun i => q₁ (w₀.succAbove i)) = (fun i => q₂ (w₀.succAbove i)) := congrArg Sigma.fst heq
          have h2 : q₁ w₀ = q₂ w₀ := eq_of_heq (Sigma.mk.inj heq).2
          funext j
          by_cases hj : j = w₀
          · exact hj ▸ h2
          · rcases Fin.exists_succAbove_eq hj with ⟨i, rfl⟩
            exact congrFun h1 i)
    refine hle.trans (le_of_eq ?_)
    rw [Finset.card_sigma]
    have hcn : ∀ g : Fin v → Fin n, (colNbr (g i_u)).card = t := fun g => c.deg_eq (g i_u) a
    simp_rw [hcn, Finset.sum_const, smul_eq_mul]
    rfl
  let H_thresh := (v + 1) ^ 2 * n ^ (v - 1) * t + (e - 1) ^ 2 * n ^ (v - 1) * t ^ 2
  have hno2 : ∀ i : Fin s, ∀ a₁ ∈ B i, ∀ a₂ ∈ B i, a₁ ≠ a₂ → H_thresh < H a₁ → H a₂ ≤ H_thresh := by
    intro i₀ a₁ ha1 a₂ ha2 ha_ne hH1
    by_contra hH2; push Not at hH2
    rcases Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hH1) with ⟨q₁, hq1⟩
    rcases Finset.mem_filter.mp hq1 with ⟨hq1G, hq1_col⟩
    let V₁ : Finset (Fin n) := Finset.univ.image q₁
    let C₁ : Finset (Fin m) := Fdel.edgeFinset.image fun ed => c.color (q₁ ed.out.1) (q₁ ed.out.2)
    have hcardV1 : V₁.card ≤ v + 1 := Finset.card_image_le.trans (by simp)
    have hcardC1 : C₁.card ≤ e - 1 := Finset.card_image_le.trans (by rw [hFdel_card])
    let BadV := V₁.biUnion fun z => Finset.univ.biUnion fun j : Fin (v + 1) =>
      (GoodA a₂).filter fun q => q j = z
    let BadC := C₁.biUnion fun col => Fdel.edgeFinset.biUnion fun ed =>
      (GoodA a₂).filter fun q => c.color (q ed.out.1) (q ed.out.2) = col
    have hBadV_le : BadV.card ≤ (v + 1) ^ 2 * n ^ (v - 1) * t := by
      have hcell : ∀ z ∈ V₁, ∀ j : Fin (v + 1),
          ((GoodA a₂).filter fun q => q j = z).card ≤ n ^ (v - 1) * t := by
        intro z _ j
        by_cases hj : j = w₀
        · refine (Finset.card_le_card fun q hq => ?_).trans
            (card_fixed_vertex_and_edge_le c w₀ w₀ u₀ hu_ne_w.symm hu_ne_w.symm z a₂)
          rcases Finset.mem_filter.mp hq with ⟨hq2, hqz⟩
          rcases Finset.mem_filter.mp hq2 with ⟨hq2G, hq2col⟩
          have hinj := (Finset.mem_filter.mp hq2G).2.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ hqz,
            fun h => hu_ne_w (hinj h).symm, by rw [c.symm]; exact hq2col⟩
        · refine (Finset.card_le_card fun q hq => ?_).trans
            (card_fixed_vertex_and_edge_le c j u₀ w₀ hu_ne_w hj z a₂)
          rcases Finset.mem_filter.mp hq with ⟨hq2, hqz⟩
          rcases Finset.mem_filter.mp hq2 with ⟨hq2G, hq2col⟩
          have hinj := (Finset.mem_filter.mp hq2G).2.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqz,
            fun h => hu_ne_w (hinj h), hq2col⟩
      calc BadV.card
          ≤ ∑ z ∈ V₁, ∑ j : Fin (v + 1), n ^ (v - 1) * t :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z hz =>
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => hcell z hz j))
        _ = V₁.card * ((v + 1) * (n ^ (v - 1) * t)) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ (v + 1) * ((v + 1) * (n ^ (v - 1) * t)) := Nat.mul_le_mul_right _ hcardV1
        _ = (v + 1) ^ 2 * n ^ (v - 1) * t := by ring
    have hBadC_le : BadC.card ≤ (e - 1) ^ 2 * n ^ (v - 1) * t ^ 2 := by
      have hcell : ∀ col ∈ C₁, ∀ ed ∈ Fdel.edgeFinset,
          ((GoodA a₂).filter fun q => c.color (q ed.out.1) (q ed.out.2) = col).card ≤
          n ^ (v - 1) * t ^ 2 := by
        intro col _ ed hed
        have hed_eq : s(ed.out.1, ed.out.2) = ed := Quot.out_eq ed
        have hdel : Fdel.Adj ed.out.1 ed.out.2 := by
          have : ed ∈ Fdel.edgeSet := SimpleGraph.mem_edgeFinset.mp hed
          rwa [← hed_eq] at this
        rcases exists_private_endpoints (F.ne_of_adj hdel.1) hu_ne_w hdel.2 with
          ⟨x₁, y₁, x₂, y₂, hs1, hs2, hy, hx11, hx12, hx21, hx22⟩
        refine (Finset.card_le_card fun q hq => ?_).trans
          (card_two_colored_edges_le c x₁ y₁ x₂ y₂ hy hx11 hx12 hx21 hx22 col a₂)
        rcases Finset.mem_filter.mp hq with ⟨hq2, hqc⟩
        rcases Finset.mem_filter.mp hq2 with ⟨hq2G, hq2col⟩
        have hinj := (Finset.mem_filter.mp hq2G).2.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
        · exact ne_of_sym2_eq q hs1 (fun h => F.ne_of_adj hdel.1 (hinj h))
        · rw [color_sym2_eq c q hs1]; exact hqc
        · exact ne_of_sym2_eq q hs2 (fun h => hu_ne_w (hinj h))
        · rw [color_sym2_eq c q hs2]; exact hq2col
      calc BadC.card
          ≤ ∑ col ∈ C₁, ∑ ed ∈ Fdel.edgeFinset, n ^ (v - 1) * t ^ 2 :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun col hcol =>
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ed hed => hcell col hcol ed hed))
        _ = C₁.card * ((e - 1) * (n ^ (v - 1) * t ^ 2)) := by
              simp [Finset.sum_const, smul_eq_mul, hFdel_card]
        _ ≤ (e - 1) * ((e - 1) * (n ^ (v - 1) * t ^ 2)) := Nat.mul_le_mul_right _ hcardC1
        _ = (e - 1) ^ 2 * n ^ (v - 1) * t ^ 2 := by ring
    have hrem_ne : (GoodA a₂ \ (BadV ∪ BadC)).Nonempty := Finset.card_pos.mp (by
      have hsd := Finset.card_sdiff_add_card_inter (GoodA a₂) (BadV ∪ BadC)
      have hi := (Finset.card_le_card (Finset.inter_subset_right (s₁ := GoodA a₂))).trans
        (Finset.card_union_le BadV BadC)
      change H_thresh < (GoodA a₂).card at hH2
      omega)
    rcases hrem_ne with ⟨q₂, hq2_mem⟩
    rcases Finset.mem_sdiff.mp hq2_mem with ⟨hq2, hq2_not⟩
    rcases Finset.mem_filter.mp hq2 with ⟨hq2G, hq2_col⟩
    rcases (Finset.mem_filter.mp hq1G).2 with ⟨hinj1, _, _, hrain1⟩
    rcases (Finset.mem_filter.mp hq2G).2 with ⟨hinj2, _, _, hrain2⟩
    let g₁ : Fin (v + 1) ↪ Fin n := ⟨q₁, hinj1⟩
    let g₂ : Fin (v + 1) ↪ Fin n := ⟨q₂, hinj2⟩
    have hC1_sub := (hgood_emb q₁ hq1G).2; rw [hq1_col] at hC1_sub
    have hC2_sub := (hgood_emb q₂ hq2G).2; rw [hq2_col] at hC2_sub
    have hdisjV12 : Disjoint (Finset.univ.image g₁) (Finset.univ.image g₂) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j₂, _, hj2⟩
      apply hq2_not; apply Finset.mem_union_left
      dsimp only [BadV]; rw [Finset.mem_biUnion]
      refine ⟨q₁ j₁, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      rw [Finset.mem_biUnion]
      exact ⟨j₂, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hq2, hj2⟩⟩
    have hdisjC12 : Disjoint (edgeColorSet c F g₁) (edgeColorSet c F g₂) := by
      rw [Finset.disjoint_left]; intro col hc1 hc2
      have h1' := hC1_sub hc1; have h2' := hC2_sub hc2
      simp only [Finset.mem_insert] at h1' h2'
      rcases h1' with rfl | h1C0
      · rcases h2' with h | h2C0
        · exact ha_ne h
        · exact (Finset.mem_sdiff.mp h2C0).2 (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha1⟩)
      · rcases h2' with rfl | h2C0
        · exact (Finset.mem_sdiff.mp h1C0).2 (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha2⟩)
        · have hmem : ∀ (q : Fin (v + 1) → Fin n) (aq : Fin m),
              c.color (q u₀) (q w₀) = aq → aq ∈ W → col ∈ C0 →
              col ∈ edgeColorSet c F q →
              ∃ ed ∈ Fdel.edgeFinset, c.color (q ed.out.1) (q ed.out.2) = col := by
            intro q aq hqa haW hcolC0 hm
            rcases Finset.mem_image.mp hm with ⟨ed, hed, hce⟩
            have hed_eq : s(ed.out.1, ed.out.2) = ed := Quot.out_eq ed
            have hce' : c.color (q ed.out.1) (q ed.out.2) = col := by
              have hval : Sym2.lift ⟨c.color, fun x y => c.symm x y⟩ (Sym2.map q ed) =
                  c.color (q ed.out.1) (q ed.out.2) := by
                conv_lhs => rw [← hed_eq]
                rfl
              exact hval.symm.trans hce
            by_cases h34 : ed = s(u₀, w₀)
            · exfalso
              have hca : col = aq := by
                rw [← hce', color_sym2_eq c q (hed_eq.trans h34), hqa]
              exact (Finset.mem_sdiff.mp hcolC0).2 (hca ▸ haW)
            · exact ⟨ed, by rw [deleteEdge_edgeFinset_eq_erase]; exact Finset.mem_erase.mpr ⟨h34, hed⟩, hce'⟩
          rcases hmem q₁ a₁ hq1_col (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha1⟩) h1C0 hc1 with ⟨ed1, hed1, hce1⟩
          rcases hmem q₂ a₂ hq2_col (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha2⟩) h2C0 hc2 with ⟨ed2, hed2, hce2⟩
          apply hq2_not; apply Finset.mem_union_right
          dsimp only [BadC]; rw [Finset.mem_biUnion]
          refine ⟨col, Finset.mem_image.mpr ⟨ed1, hed1, hce1⟩, ?_⟩
          rw [Finset.mem_biUnion]
          exact ⟨ed2, hed2, Finset.mem_filter.mpr ⟨hq2, hce2⟩⟩
    exact not_two_disjoint_completions_in_same_block c F f hrain hdisjV hdisjC hmax
      i₀ a₁ a₂ ha1 ha2 g₁ g₂ hrain1 hrain2 hdisjV12
      (hgood_emb q₁ hq1G).1 (hgood_emb q₂ hq2G).1 hC1_sub hC2_sub hdisjC12
  have hGood_ub : Good.card ≤ s * (H₁ * t) + s * (e - 1) * H_thresh := by
    rw [← hsum_H]
    exact sum_completions_le_general (by omega) B hcardB hdisjC H (H₁ * t) H_thresh hcap hno2
  -- Lower bound on `Good.card` from `graphHoms Fdel G`.
  let Hdel := graphHoms Fdel G
  let B_ni := Finset.univ.filter fun q : Fin (v + 1) → Fin n => ¬ Function.Injective q
  let B_vm := Finset.univ.filter fun q : Fin (v + 1) → Fin n => ∃ j : Fin (v + 1), q j ∈ VM
  let B_dc := (F.edgeFinset.powersetCard 2).biUnion fun S =>
    Hdel.filter fun q => Function.Injective q ∧ ∃ e₁ ∈ S, ∃ e₂ ∈ S, e₁ ≠ e₂ ∧
      c.color (q e₁.out.1) (q e₁.out.2) = c.color (q e₂.out.1) (q e₂.out.2)
  have hcov : Hdel ⊆ Good ∪ (B_ni ∪ (B_vm ∪ B_dc)) := by
    intro q hq
    by_cases h1 : Function.Injective q
    · by_cases h2 : ∀ j : Fin (v + 1), q j ∉ VM
      · by_cases h3 : ∀ x₁ y₁ x₂ y₂ : Fin (v + 1), F.Adj x₁ y₁ → F.Adj x₂ y₂ →
            c.color (q x₁) (q y₁) = c.color (q x₂) (q y₂) → s(x₁, y₁) = s(x₂, y₂)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, h1, h2, (Finset.mem_filter.mp hq).2, h3⟩)
        · push Not at h3
          rcases h3 with ⟨x₁, y₁, x₂, y₂, ha1, ha2, hce, hsne⟩
          let e₁ : Sym2 (Fin (v + 1)) := s(x₁, y₁)
          let e₂ : Sym2 (Fin (v + 1)) := s(x₂, y₂)
          have hmemS : ({e₁, e₂} : Finset (Sym2 (Fin (v + 1)))) ∈ F.edgeFinset.powersetCard 2 :=
            Finset.mem_powersetCard.mpr
              ⟨Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr ha1)
                (Finset.singleton_subset_iff.mpr (SimpleGraph.mem_edgeFinset.mpr ha2)),
               Finset.card_pair hsne⟩
          apply Finset.mem_union_right; apply Finset.mem_union_right; apply Finset.mem_union_right
          dsimp only [B_dc]; rw [Finset.mem_biUnion]
          refine ⟨{e₁, e₂}, hmemS, Finset.mem_filter.mpr ⟨hq, h1, e₁, Finset.mem_insert_self _ _,
            e₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hsne, ?_⟩⟩
          have hc1 : c.color (q e₁.out.1) (q e₁.out.2) = c.color (q x₁) (q y₁) :=
            color_sym2_eq c q (Quot.out_eq e₁)
          have hc2 : c.color (q e₂.out.1) (q e₂.out.2) = c.color (q x₂) (q y₂) :=
            color_sym2_eq c q (Quot.out_eq e₂)
          rw [hc1, hc2]; exact hce
      · push Not at h2
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
  have hBni_le : B_ni.card ≤ (v + 1).choose 2 * n ^ v := by
    have h := card_nonInjective_le (n := n) (v := v + 1) (by omega)
    simpa [B_ni] using h
  have hBvm_le : B_vm.card ≤ s * (v + 1) ^ 2 * n ^ v := by
    have h := card_hits_VM_le (n := n) (v := v + 1) VM (by omega)
    calc B_vm.card ≤ (v + 1) * VM.card * n ^ v := by simpa [B_vm] using h
      _ ≤ (v + 1) * (s * (v + 1)) * n ^ v := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcardVM)
      _ = s * (v + 1) ^ 2 * n ^ v := by ring
  have hBdc_le : B_dc.card ≤ e.choose 2 * n ^ v * t := by
    have hpair : ∀ S ∈ F.edgeFinset.powersetCard 2,
        (Hdel.filter fun q => Function.Injective q ∧ ∃ e₁ ∈ S, ∃ e₂ ∈ S, e₁ ≠ e₂ ∧
          c.color (q e₁.out.1) (q e₁.out.2) = c.color (q e₂.out.1) (q e₂.out.2)).card ≤ n ^ v * t := by
      intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
      rcases Finset.card_eq_two.mp hScard with ⟨e₁, e₂, hne12, rfl⟩
      have ha1 : F.Adj e₁.out.1 e₁.out.2 := by
        have : e₁ ∈ F.edgeSet := SimpleGraph.mem_edgeFinset.mp (hSsub (Finset.mem_insert_self _ _))
        rwa [← Quot.out_eq e₁] at this
      have ha2 : F.Adj e₂.out.1 e₂.out.2 := by
        have : e₂ ∈ F.edgeSet := SimpleGraph.mem_edgeFinset.mp (hSsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        rwa [← Quot.out_eq e₂] at this
      have hsne : s(e₁.out.1, e₁.out.2) ≠ s(e₂.out.1, e₂.out.2) := by
        intro heq; apply hne12
        calc e₁ = s(e₁.out.1, e₁.out.2) := (Quot.out_eq e₁).symm
          _ = s(e₂.out.1, e₂.out.2) := heq
          _ = e₂ := Quot.out_eq e₂
      refine (Finset.card_le_card fun q hq => ?_).trans
        (card_same_color_pair_le c (F.ne_of_adj ha1) (F.ne_of_adj ha2) hsne)
      rcases Finset.mem_filter.mp hq with ⟨_, hinj, p₁, hp1, p₂, hp2, hpne, hpc⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => F.ne_of_adj ha1 (hinj h), fun h => F.ne_of_adj ha2 (hinj h), ?_⟩
      rcases hp1 with hp1 | hp1 <;> rcases hp2 with hp2 | hp2
      · exact (hpne (hp1.trans hp2.symm)).elim
      · rwa [hp1, hp2] at hpc
      · rw [hp1, hp2] at hpc; exact hpc.symm
      · exact (hpne (hp1.trans hp2.symm)).elim
    calc B_dc.card
        ≤ ∑ S ∈ F.edgeFinset.powersetCard 2, n ^ v * t :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum hpair)
      _ = e.choose 2 * (n ^ v * t) := by
            rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      _ = e.choose 2 * n ^ v * t := by ring
  have hHdel_lb : (n - b * (n - d)) * H₁ ≤ Hdel.card := card_hom_deleteEdge_ge F u₀ w₀ huw G hreg
  have htot := hHdel_lb.trans ((Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)))
  have hcontra := hcnt s hs_lt C0 hC0_card
  change s * (H₁ * t) + s * (e - 1) * H_thresh + (v + 1).choose 2 * n ^ v +
      s * (v + 1) ^ 2 * n ^ v + e.choose 2 * n ^ v * t < (n - b * (n - d)) * H₁ at hcontra
  omega

/-! ### 4. Moon–Moser Density Helper & Universal Clique Augmenting Law -/

/-- Normalized Moon–Moser lower bound for `hom(K_χ, colorSubgraph c C0)` (`χ ≥ 2`). -/
private lemma clique_hom_density_lb_local {n m t χ Δ' : ℕ} (c : BalancedColoring n m t)
    (C0 : Finset (Fin m)) (hn : n = m * t + 1) (hχ : 2 ≤ χ) (hm : 0 < m)
    (hgap : (χ - 1) * (m - C0.card) + Δ' ≤ m)
    (h2χ2 : 2 * χ * χ ≤ t) :
    (1 - 2 * (χ : ℝ) * (χ : ℝ) / (t : ℝ)) *
      ((((χ - 2).factorial * Δ' : ℕ) : ℝ) / (((χ - 1) ^ (χ - 2) * m : ℕ) : ℝ)) ≤
    ((graphHoms (⊤ : SimpleGraph (Fin χ)) (colorSubgraph c C0)).card : ℝ) / (n : ℝ) ^ χ := by
  let G := colorSubgraph c C0
  let d := C0.card * t
  let X := m - C0.card
  have hreg : ∀ x : Fin n, (G.neighborFinset x).card = d := card_neighborFinset_colorSubgraph c C0
  have hC0_le : C0.card ≤ m := (Finset.card_le_univ C0).trans_eq (Fintype.card_fin m)
  have ht_pos : 0 < t := by nlinarith
  have hn_pos : 0 < n := by omega
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hΔ'_le : Δ' ≤ m := by omega
  have hnd : n - d = X * t + 1 := by
    have : C0.card * t + X * t = m * t := by rw [← add_mul, Nat.add_sub_cancel' hC0_le]
    dsimp only [d]; omega
  have hmm_nat := card_labeledCliques_regular_ge G hreg χ
  have htn_ratio : (1 - (χ : ℝ) / (t : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ χ) ≤ ((t : ℝ) / (n : ℝ)) ^ χ := by
    have h1 : 1 - (1 : ℝ) / (t : ℝ) ≤ (m : ℝ) * (t : ℝ) / (n : ℝ) := by
      have hn_r' : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
      rw [le_div_iff₀ hn_r, hn_r']
      have : (1 : ℝ) / (t : ℝ) * ((m : ℝ) * (t : ℝ) + 1) = (m : ℝ) + 1 / (t : ℝ) := by field_simp [ht_r.ne']
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have ht1 : (1 : ℝ) / (t : ℝ) ≤ 1 := (div_le_one ht_r).mpr (by exact_mod_cast ht_pos)
      have hinv_pos : (0 : ℝ) < (1 : ℝ) / (t : ℝ) := by positivity
      have hexp : (1 - (1 : ℝ) / (t : ℝ)) * ((m : ℝ) * (t : ℝ) + 1) =
          (m : ℝ) * (t : ℝ) + 1 - (1 / (t : ℝ) * ((m : ℝ) * (t : ℝ) + 1)) := by ring
      linarith
    have h2 : 1 - (χ : ℝ) / (t : ℝ) ≤ (1 - (1 : ℝ) / (t : ℝ)) ^ χ := by
      have ht1 : (1 : ℝ) / (t : ℝ) ≤ 1 := (div_le_one ht_r).mpr (by exact_mod_cast ht_pos)
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((1 : ℝ) / (t : ℝ)) by linarith) χ
      simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hb
    have h3 : (1 - (1 : ℝ) / (t : ℝ)) ^ χ ≤ ((m : ℝ) * (t : ℝ) / (n : ℝ)) ^ χ :=
      pow_le_pow_left₀ (by
        have ht1 : (1 : ℝ) / (t : ℝ) ≤ 1 := (div_le_one ht_r).mpr (by exact_mod_cast ht_pos)
        linarith) h1 χ
    calc (1 - (χ : ℝ) / (t : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ χ)
        ≤ ((m : ℝ) * (t : ℝ) / (n : ℝ)) ^ χ * ((1 : ℝ) / (m : ℝ) ^ χ) :=
            mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)
      _ = ((t : ℝ) / (n : ℝ)) ^ χ := by rw [div_pow, mul_pow, div_pow]; field_simp [hm_r.ne']
  have hfactor' : ∀ j ∈ Finset.range χ,
      (1 - (χ : ℝ) / (t : ℝ)) * ((m - j * X : ℕ) : ℝ) * (t : ℝ) ≤ ((n - j * (n - d) : ℕ) : ℝ) := by
    intro j hj
    have hj_lt : j < χ := Finset.mem_range.mp hj
    have hjX_le : j * X ≤ m := (Nat.mul_le_mul_right X (by omega : j ≤ χ - 1)).trans (by dsimp only [X]; omega)
    have hRHS_ge : (m - j * X) * t - j ≤ n - j * (n - d) := by
      rw [hnd]
      have h1 : j * (X * t + 1) = j * X * t + j := by ring
      have h2 : (m - j * X) * t + j * X * t = m * t := by rw [← add_mul, Nat.sub_add_cancel hjX_le]
      omega
    have hRHS_r : ((m - j * X : ℕ) : ℝ) * (t : ℝ) - (j : ℝ) ≤ ((n - j * (n - d) : ℕ) : ℝ) := by
      by_cases hjm : j ≤ (m - j * X) * t
      · have := (by exact_mod_cast hRHS_ge : (((m - j * X) * t - j : ℕ) : ℝ) ≤ ((n - j * (n - d) : ℕ) : ℝ))
        rwa [Nat.cast_sub hjm, Nat.cast_mul] at this
      · have hneg : ((m - j * X : ℕ) : ℝ) * (t : ℝ) - (j : ℝ) ≤ 0 := by
          have : ((m - j * X) * t : ℕ) ≤ j := by omega
          have hr : ((m - j * X : ℕ) : ℝ) * (t : ℝ) ≤ (j : ℝ) := by exact_mod_cast this
          linarith
        exact hneg.trans (Nat.cast_nonneg _)
    by_cases hpos_m : 0 < m - j * X
    · have h1m : (1 : ℝ) ≤ ((m - j * X : ℕ) : ℝ) := by exact_mod_cast hpos_m
      have hj_le : (j : ℝ) ≤ (χ : ℝ) * ((m - j * X : ℕ) : ℝ) := by
        have hjr : (j : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hj_lt.le
        nlinarith
      have hmul : ((χ : ℝ) / (t : ℝ)) * ((m - j * X : ℕ) : ℝ) * (t : ℝ) =
          (χ : ℝ) * ((m - j * X : ℕ) : ℝ) := by field_simp [ht_r.ne']
      linarith
    · have hz : m - j * X = 0 := by omega
      simp [hz]
  have hχt : (χ : ℝ) / (t : ℝ) ≤ 1 := (div_le_one ht_r).mpr (by exact_mod_cast (by nlinarith : χ ≤ t))
  have hprod_lb' : (1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) *
      (((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) * (t : ℝ) ^ χ) ≤
      ((∏ j ∈ Finset.range χ, (n - j * (n - d)) : ℕ) : ℝ) := by
    have hnn : ∀ j ∈ Finset.range χ,
        0 ≤ (1 - (χ : ℝ) / (t : ℝ)) * ((m - j * X : ℕ) : ℝ) * (t : ℝ) := fun _ _ =>
      mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) ht_r.le
    have hp := Finset.prod_le_prod hnn hfactor'
    have hbern' : 1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ) ≤ (1 - (χ : ℝ) / (t : ℝ)) ^ χ := by
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((χ : ℝ) / (t : ℝ)) by linarith) χ
      simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hb
    calc (1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) *
            (((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) * (t : ℝ) ^ χ)
        ≤ (1 - (χ : ℝ) / (t : ℝ)) ^ χ *
            (((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) * (t : ℝ) ^ χ) :=
            mul_le_mul_of_nonneg_right hbern' (by positivity)
      _ = ∏ j ∈ Finset.range χ, ((1 - (χ : ℝ) / (t : ℝ)) * ((m - j * X : ℕ) : ℝ) * (t : ℝ)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
                Finset.prod_const, Finset.prod_const, Finset.card_range, Nat.cast_prod]; ring
      _ ≤ ∏ j ∈ Finset.range χ, ((n - j * (n - d) : ℕ) : ℝ) := hp
      _ = ((∏ j ∈ Finset.range χ, (n - j * (n - d)) : ℕ) : ℝ) := by rw [Nat.cast_prod]
  have hcomb_eps : 1 - 2 * (χ : ℝ) * (χ : ℝ) / (t : ℝ) ≤
      (1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) * (1 - (χ : ℝ) / (t : ℝ)) := by
    have h1 : (χ : ℝ) ≤ (χ : ℝ) * (χ : ℝ) := by
      have hχr : (2 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ
      nlinarith
    have h2 : 0 ≤ ((χ : ℝ) * (χ : ℝ) / (t : ℝ)) * ((χ : ℝ) / (t : ℝ)) := by positivity
    have h3 : (χ : ℝ) / (t : ℝ) ≤ (χ : ℝ) * (χ : ℝ) / (t : ℝ) := div_le_div_of_nonneg_right h1 ht_r.le
    have h4 : 2 * (χ : ℝ) * (χ : ℝ) / (t : ℝ) = (χ : ℝ) * (χ : ℝ) / (t : ℝ) + (χ : ℝ) * (χ : ℝ) / (t : ℝ) := by ring
    linarith
  have hχ2t : (χ : ℝ) * (χ : ℝ) / (t : ℝ) ≤ 1 := (div_le_one ht_r).mpr (by exact_mod_cast (by nlinarith : χ * χ ≤ t))
  have hε_nn : 0 ≤ 1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ) := by linarith
  have hmm_rat := moon_moser_ratio_lb (χ := χ) (m := m) (X := X) (Δ := Δ') hχ hm hΔ'_le hgap
  have hfinal_nn : 0 ≤ ((((χ - 2).factorial * Δ' : ℕ) : ℝ) / (((χ - 1) ^ (χ - 2) * m : ℕ) : ℝ)) := by positivity
  calc (1 - 2 * (χ : ℝ) * (χ : ℝ) / (t : ℝ)) *
          ((((χ - 2).factorial * Δ' : ℕ) : ℝ) / (((χ - 1) ^ (χ - 2) * m : ℕ) : ℝ))
      ≤ ((1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) * (1 - (χ : ℝ) / (t : ℝ))) *
          ((((χ - 2).factorial * Δ' : ℕ) : ℝ) / (((χ - 1) ^ (χ - 2) * m : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcomb_eps hfinal_nn
    _ ≤ ((1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) * (1 - (χ : ℝ) / (t : ℝ))) *
          (((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) / (m : ℝ) ^ χ) :=
          mul_le_mul_of_nonneg_left hmm_rat (mul_nonneg hε_nn (by linarith))
    _ = (1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) *
          ((1 - (χ : ℝ) / (t : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ χ)) *
          ((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) := by ring
    _ ≤ (1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) * ((t : ℝ) / (n : ℝ)) ^ χ *
          ((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htn_ratio hε_nn) (Nat.cast_nonneg _)
    _ = ((1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) *
          (((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) * (t : ℝ) ^ χ)) / (n : ℝ) ^ χ := by
          rw [div_pow]; ring
    _ ≤ ((∏ j ∈ Finset.range χ, (n - j * (n - d)) : ℕ) : ℝ) / (n : ℝ) ^ χ :=
          div_le_div_of_nonneg_right hprod_lb' (pow_nonneg hn_r.le χ)
    _ ≤ ((graphHoms (⊤ : SimpleGraph (Fin χ)) G).card : ℝ) / (n : ℝ) ^ χ :=
          div_le_div_of_nonneg_right (by exact_mod_cast hmm_nat) (pow_nonneg hn_r.le χ)

/-- Natural-number bridge for `critical_vertex_margin_arith`. -/
private lemma critical_vertex_nat_bridge {n m t v s r e b Δ H₁ : ℕ}
    (hn : n = m * t + 1) (hs_le_r : s ≤ r - 1)
    (hΔ_eq : Δ = m - (b * e + 1) * (r - 1)) (hΔ_pos : 1 ≤ Δ)
    (hse_le_m : s * e ≤ m) (hb_le_t : b ≤ t)
    (hreal :
      ((s * (e - 1) * ((v + 1) ^ 2 * n ^ (v - 1) * t + (e - 1) ^ 2 * n ^ (v - 1) * t ^ 2) +
        (v + 1).choose 2 * n ^ v + s * (v + 1) ^ 2 * n ^ v + e.choose 2 * n ^ v * t : ℕ) : ℝ) +
      (b : ℝ) * (H₁ : ℝ) < (Δ : ℝ) * (t : ℝ) * (H₁ : ℝ)) :
    s * (H₁ * t) +
      s * (e - 1) * ((v + 1) ^ 2 * n ^ (v - 1) * t + (e - 1) ^ 2 * n ^ (v - 1) * t ^ 2) +
      (v + 1).choose 2 * n ^ v + s * (v + 1) ^ 2 * n ^ v + e.choose 2 * n ^ v * t <
    (n - b * (n - (m - s * e) * t)) * H₁ := by
  let M_slope := b * e + 1
  have hMr_le : M_slope * (r - 1) ≤ m := by dsimp [M_slope]; omega
  have hMsum : M_slope * s + Δ ≤ m := by
    calc M_slope * s + Δ ≤ M_slope * (r - 1) + Δ :=
          Nat.add_le_add_right (Nat.mul_le_mul_left M_slope hs_le_r) Δ
      _ = m := by rw [hΔ_eq]; exact Nat.add_sub_of_le hMr_le
  have hb_le_Δt : b ≤ Δ * t := le_trans hb_le_t (Nat.le_mul_of_pos_left t hΔ_pos)
  have hnd : n - (m - s * e) * t = s * e * t + 1 := by
    have : (m - s * e) * t + s * e * t = m * t := by rw [← add_mul, Nat.sub_add_cancel hse_le_m]
    omega
  have h1 : s * t + (Δ * t - b) ≤ n - b * (n - (m - s * e) * t) := by
    rw [hnd]
    have heq1 : b * (s * e * t + 1) + s * t = M_slope * s * t + b := by dsimp [M_slope]; ring
    have h2 : Δ * t + M_slope * s * t ≤ m * t := by
      rw [← add_mul]; exact Nat.mul_le_mul_right t (by rw [add_comm]; exact hMsum)
    have h3 : b * (s * e * t + 1) + (s * t + (Δ * t - b)) ≤ n := by
      rw [← Nat.add_assoc, ← Nat.add_sub_assoc hb_le_Δt, heq1]
      have : M_slope * s * t + b + Δ * t = (Δ * t + M_slope * s * t) + b := by ring
      omega
    omega
  have hadd_nat : s * (H₁ * t) + (Δ * t - b) * H₁ ≤ (n - b * (n - (m - s * e) * t)) * H₁ := by
    calc s * (H₁ * t) + (Δ * t - b) * H₁ = (s * t + (Δ * t - b)) * H₁ := by ring
      _ ≤ (n - b * (n - (m - s * e) * t)) * H₁ := Nat.mul_le_mul_right _ h1
  have hsub_r : (Δ : ℝ) * (t : ℝ) * (H₁ : ℝ) - (b : ℝ) * (H₁ : ℝ) ≤
      ((Δ * t - b : ℕ) : ℝ) * (H₁ : ℝ) := by
    rw [Nat.cast_sub hb_le_Δt, Nat.cast_mul]; linarith
  have hfin_r : ((s * (H₁ * t) +
      s * (e - 1) * ((v + 1) ^ 2 * n ^ (v - 1) * t + (e - 1) ^ 2 * n ^ (v - 1) * t ^ 2) +
      (v + 1).choose 2 * n ^ v + s * (v + 1) ^ 2 * n ^ v + e.choose 2 * n ^ v * t : ℕ) : ℝ) <
      (((n - b * (n - (m - s * e) * t)) * H₁ : ℕ) : ℝ) := by
    have hadd_r : ((s * (H₁ * t) : ℕ) : ℝ) + ((Δ * t - b : ℕ) : ℝ) * (H₁ : ℝ) ≤
        (((n - b * (n - (m - s * e) * t)) * H₁ : ℕ) : ℝ) := by exact_mod_cast hadd_nat
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hreal hadd_r ⊢
    linarith
  exact_mod_cast hfin_r

/-- Real-valued gap closer for `critical_vertex_margin_arith`. -/
private lemma critical_vertex_real_gap {m t v e b Δ A_num D_full E_num : ℕ}
    (ht_pos : 0 < t) (hD_pos : 0 < D_full) (hM_pos : 0 < b * e + 1)
    (hgap : D_full * ((e - 1) ^ 3 + (b * e + 1) * e.choose 2) < (b * e + 1) * A_num * Δ)
    (ht_big : 2 * (b * e + 1) * D_full *
      ((v + 1).choose 2 + m * (v + 1) ^ 2 + (e - 1) * (v + 1) ^ 2 + b + Δ * E_num + 1) ≤ t) :
    (((e - 1) ^ 3 + (b * e + 1) * e.choose 2 : ℕ) : ℝ) / ((b * e + 1 : ℕ) : ℝ) +
      ((((v + 1).choose 2 + m * (v + 1) ^ 2 + (e - 1) * (v + 1) ^ 2 + b : ℕ) : ℝ) / (t : ℝ)) <
    (Δ : ℝ) * ((A_num : ℝ) / (D_full : ℝ)) - ((Δ * E_num : ℕ) : ℝ) / (t : ℝ) := by
  let M_slope := b * e + 1
  let C_low := (v + 1).choose 2 + m * (v + 1) ^ 2 + (e - 1) * (v + 1) ^ 2 + b
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hD_r : (0 : ℝ) < (D_full : ℝ) := by exact_mod_cast hD_pos
  have hM_r : (0 : ℝ) < (M_slope : ℝ) := by exact_mod_cast hM_pos
  have hgap_r : (1 : ℝ) / ((M_slope : ℝ) * (D_full : ℝ)) ≤
      (Δ : ℝ) * ((A_num : ℝ) / (D_full : ℝ)) -
      (((e - 1) ^ 3 + M_slope * e.choose 2 : ℕ) : ℝ) / (M_slope : ℝ) := by
    have h1 : D_full * ((e - 1) ^ 3 + M_slope * e.choose 2) + 1 ≤ M_slope * A_num * Δ := hgap
    have h1r : (D_full : ℝ) * (((e - 1) ^ 3 + M_slope * e.choose 2 : ℕ) : ℝ) + 1 ≤
        (M_slope : ℝ) * (A_num : ℝ) * (Δ : ℝ) := by exact_mod_cast h1
    rw [show (Δ : ℝ) * ((A_num : ℝ) / (D_full : ℝ)) =
          ((M_slope : ℝ) * (A_num : ℝ) * (Δ : ℝ)) / ((M_slope : ℝ) * (D_full : ℝ)) by
            field_simp [hM_r.ne', hD_r.ne'],
        show (((e - 1) ^ 3 + M_slope * e.choose 2 : ℕ) : ℝ) / (M_slope : ℝ) =
          ((D_full : ℝ) * (((e - 1) ^ 3 + M_slope * e.choose 2 : ℕ) : ℝ)) / ((M_slope : ℝ) * (D_full : ℝ)) by
            field_simp [hM_r.ne', hD_r.ne'], ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hM_r hD_r).le
  have ht_loss : ((C_low : ℝ) + ((Δ * E_num : ℕ) : ℝ)) / (t : ℝ) <
      (1 : ℝ) / ((M_slope : ℝ) * (D_full : ℝ)) := by
    rw [div_lt_div_iff₀ ht_r (mul_pos hM_r hD_r)]
    have htb : 2 * M_slope * D_full * (C_low + Δ * E_num + 1) ≤ t := ht_big
    have htb_r : (2 : ℝ) * (M_slope : ℝ) * (D_full : ℝ) * ((C_low : ℝ) + ((Δ * E_num : ℕ) : ℝ) + 1) ≤ (t : ℝ) := by
      have hcast : ((2 * M_slope * D_full * (C_low + Δ * E_num + 1) : ℕ) : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast htb
      have hL : ((2 * M_slope * D_full * (C_low + Δ * E_num + 1) : ℕ) : ℝ) =
          (2 : ℝ) * (M_slope : ℝ) * (D_full : ℝ) * ((C_low : ℝ) + ((Δ * E_num : ℕ) : ℝ) + 1) := by
        push_cast; rfl
      linarith
    nlinarith [mul_pos hM_r hD_r, show (0 : ℝ) ≤ (C_low : ℝ) + ((Δ * E_num : ℕ) : ℝ) by positivity]
  have hsplit : ((C_low : ℝ) + ((Δ * E_num : ℕ) : ℝ)) / (t : ℝ) =
      (C_low : ℝ) / (t : ℝ) + ((Δ * E_num : ℕ) : ℝ) / (t : ℝ) := add_div _ _ _
  linarith

/-- Shared arithmetic closer for `hasRainbow_r_critical_vertex_of_hom_lb` once `H₁ / n^v`
satisfies the normalized lower bound `(1 - ε / t) * (A_num / D_full)`. -/
private lemma critical_vertex_margin_arith {n m t v s r e b Δ A_num D_full E_num H₁ : ℕ}
    (hn : n = m * t + 1) (_hm_pos : 0 < m) (ht_pos : 0 < t)
    (hs_lt : s < r) (hb_pos : 1 ≤ b) (hΔ_eq : Δ = m - (b * e + 1) * (r - 1)) (hΔ_pos : 1 ≤ Δ)
    (hD_pos : 0 < D_full) (hA_le_D : A_num ≤ D_full)
    (hgap : D_full * ((e - 1) ^ 3 + (b * e + 1) * e.choose 2) < (b * e + 1) * A_num * Δ)
    (hH1_le : H₁ ≤ n ^ v) (hv_pos : 1 ≤ v)
    (hH1_lb : (1 - (E_num : ℝ) / (t : ℝ)) * ((A_num : ℝ) / (D_full : ℝ)) ≤
      (H₁ : ℝ) / (n : ℝ) ^ v)
    (ht_big : 2 * (b * e + 1) * D_full *
      ((v + 1).choose 2 + m * (v + 1) ^ 2 + (e - 1) * (v + 1) ^ 2 + b + Δ * E_num + 1) ≤ t) :
    s * (H₁ * t) +
      s * (e - 1) * ((v + 1) ^ 2 * n ^ (v - 1) * t + (e - 1) ^ 2 * n ^ (v - 1) * t ^ 2) +
      (v + 1).choose 2 * n ^ v + s * (v + 1) ^ 2 * n ^ v + e.choose 2 * n ^ v * t <
    (n - b * (n - (m - s * e) * t)) * H₁ := by
  let M_slope := b * e + 1
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hD_r : (0 : ℝ) < (D_full : ℝ) := by exact_mod_cast hD_pos
  have hM_pos : 0 < M_slope := Nat.succ_pos _
  have hM_r : (0 : ℝ) < (M_slope : ℝ) := by exact_mod_cast hM_pos
  have hnv_t_pos : (0 : ℝ) < (n : ℝ) ^ v * (t : ℝ) := by positivity
  have hs_le_r : s ≤ r - 1 := by omega
  have hMs_le_m : M_slope * s ≤ m :=
    (Nat.mul_le_mul_left M_slope hs_le_r).trans (by dsimp [M_slope]; omega)
  have hs_le_m : s ≤ m := (Nat.le_mul_of_pos_left s hM_pos).trans hMs_le_m
  have hse_le_m : s * e ≤ m := by
    have he_le : e ≤ M_slope := le_trans (Nat.le_mul_of_pos_left e hb_pos) (Nat.le_succ _)
    calc s * e = e * s := mul_comm _ _
      _ ≤ M_slope * s := Nat.mul_le_mul_right _ he_le
      _ ≤ m := hMs_le_m
  have hb_le_t : b ≤ t := by
    have h1 : 1 ≤ 2 * M_slope * D_full := Nat.mul_pos (Nat.mul_pos (by decide) hM_pos) hD_pos
    calc b ≤ (v + 1).choose 2 + m * (v + 1) ^ 2 + (e - 1) * (v + 1) ^ 2 + b + Δ * E_num + 1 := by omega
      _ ≤ 2 * M_slope * D_full * ((v + 1).choose 2 + m * (v + 1) ^ 2 + (e - 1) * (v + 1) ^ 2 + b + Δ * E_num + 1) :=
          Nat.le_mul_of_pos_left _ h1
      _ ≤ t := ht_big
  refine critical_vertex_nat_bridge hn hs_le_r hΔ_eq hΔ_pos hse_le_m hb_le_t ?_
  have hmt_le_n : (m : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m * t ≤ n)
  have hnv_eq : (n : ℝ) ^ v = (n : ℝ) ^ (v - 1) * (n : ℝ) := by
    conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ]
  have hT_main : (s : ℝ) * ((e - 1 : ℕ) : ℝ) ^ 3 * (n : ℝ) ^ (v - 1) * (t : ℝ) ^ 2 ≤
      (((e - 1) ^ 3 : ℕ) : ℝ) / (M_slope : ℝ) * ((n : ℝ) ^ v * (t : ℝ)) := by
    have hst : (s : ℝ) * (t : ℝ) ≤ (n : ℝ) / (M_slope : ℝ) := by
      rw [le_div_iff₀ hM_r]
      have h1 : (M_slope : ℝ) * (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hMs_le_m
      nlinarith
    calc (s : ℝ) * ((e - 1 : ℕ) : ℝ) ^ 3 * (n : ℝ) ^ (v - 1) * (t : ℝ) ^ 2
        = ((e - 1 : ℕ) : ℝ) ^ 3 * ((s : ℝ) * (t : ℝ)) * ((n : ℝ) ^ (v - 1) * (t : ℝ)) := by ring
      _ ≤ ((e - 1 : ℕ) : ℝ) ^ 3 * ((n : ℝ) / (M_slope : ℝ)) * ((n : ℝ) ^ (v - 1) * (t : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst (by positivity)) (by positivity)
      _ = (((e - 1) ^ 3 : ℕ) : ℝ) / (M_slope : ℝ) * ((n : ℝ) ^ v * (t : ℝ)) := by
          rw [hnv_eq, Nat.cast_pow]; ring
  have hT_low1 : (s : ℝ) * ((e - 1 : ℕ) : ℝ) * ((v : ℝ) + 1) ^ 2 * (n : ℝ) ^ (v - 1) * (t : ℝ) ≤
      ((e - 1 : ℕ) : ℝ) * ((v : ℝ) + 1) ^ 2 * (n : ℝ) ^ v := by
    have hst : (s : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
      have : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs_le_m
      nlinarith
    calc (s : ℝ) * ((e - 1 : ℕ) : ℝ) * ((v : ℝ) + 1) ^ 2 * (n : ℝ) ^ (v - 1) * (t : ℝ)
        = ((e - 1 : ℕ) : ℝ) * ((v : ℝ) + 1) ^ 2 * ((s : ℝ) * (t : ℝ)) * (n : ℝ) ^ (v - 1) := by ring
      _ ≤ ((e - 1 : ℕ) : ℝ) * ((v : ℝ) + 1) ^ 2 * (n : ℝ) * (n : ℝ) ^ (v - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst (by positivity)) (by positivity)
      _ = ((e - 1 : ℕ) : ℝ) * ((v : ℝ) + 1) ^ 2 * (n : ℝ) ^ v := by rw [hnv_eq]; ring
  have hT_low2 : (s : ℝ) * ((v : ℝ) + 1) ^ 2 * (n : ℝ) ^ v ≤ (m : ℝ) * ((v : ℝ) + 1) ^ 2 * (n : ℝ) ^ v :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hs_le_m) (by positivity)) (by positivity)
  have hT_bH : (b : ℝ) * (H₁ : ℝ) ≤ (b : ℝ) * (n : ℝ) ^ v :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hH1_le) (Nat.cast_nonneg _)
  let C_low : ℕ := (v + 1).choose 2 + m * (v + 1) ^ 2 + (e - 1) * (v + 1) ^ 2 + b
  have hLHS_ub :
      ((s * (e - 1) * ((v + 1) ^ 2 * n ^ (v - 1) * t + (e - 1) ^ 2 * n ^ (v - 1) * t ^ 2) +
        (v + 1).choose 2 * n ^ v + s * (v + 1) ^ 2 * n ^ v + e.choose 2 * n ^ v * t : ℕ) : ℝ) +
      (b : ℝ) * (H₁ : ℝ) ≤
      ((((e - 1) ^ 3 + M_slope * e.choose 2 : ℕ) : ℝ) / (M_slope : ℝ) +
        (C_low : ℝ) / (t : ℝ)) * ((n : ℝ) ^ v * (t : ℝ)) := by
    have hct : (C_low : ℝ) / (t : ℝ) * ((n : ℝ) ^ v * (t : ℝ)) = (C_low : ℝ) * (n : ℝ) ^ v := by
      field_simp [ht_r.ne']
    have hdiv_eq : ((((e - 1) ^ 3 + M_slope * e.choose 2 : ℕ) : ℝ) / (M_slope : ℝ)) =
        (((e - 1) ^ 3 : ℕ) : ℝ) / (M_slope : ℝ) + (e.choose 2 : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul]; field_simp [hM_r.ne']
    rw [add_mul, hct, hdiv_eq]
    have hClow_eq : (C_low : ℝ) = ((v + 1).choose 2 : ℝ) + (m : ℝ) * ((v : ℝ) + 1) ^ 2 +
        ((e - 1 : ℕ) : ℝ) * ((v : ℝ) + 1) ^ 2 + (b : ℝ) := by
      dsimp [C_low]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have hLHS_eq : ((s * (e - 1) * ((v + 1) ^ 2 * n ^ (v - 1) * t + (e - 1) ^ 2 * n ^ (v - 1) * t ^ 2) +
        (v + 1).choose 2 * n ^ v + s * (v + 1) ^ 2 * n ^ v + e.choose 2 * n ^ v * t : ℕ) : ℝ) =
        (s : ℝ) * ((e - 1 : ℕ) : ℝ) * ((v : ℝ) + 1) ^ 2 * (n : ℝ) ^ (v - 1) * (t : ℝ) +
        (s : ℝ) * ((e - 1 : ℕ) : ℝ) ^ 3 * (n : ℝ) ^ (v - 1) * (t : ℝ) ^ 2 +
        ((v + 1).choose 2 : ℝ) * (n : ℝ) ^ v +
        (s : ℝ) * ((v : ℝ) + 1) ^ 2 * (n : ℝ) ^ v +
        (e.choose 2 : ℝ) * ((n : ℝ) ^ v * (t : ℝ)) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]; ring
    rw [hLHS_eq, hClow_eq]
    linarith [hT_main, hT_low1, hT_low2, hT_bH]
  have hRHS_lb : ((Δ : ℝ) * ((A_num : ℝ) / (D_full : ℝ)) -
      ((Δ * E_num : ℕ) : ℝ) / (t : ℝ)) * ((n : ℝ) ^ v * (t : ℝ)) ≤
      (Δ : ℝ) * (t : ℝ) * (H₁ : ℝ) := by
    have hAD_le1 : (A_num : ℝ) / (D_full : ℝ) ≤ 1 := (div_le_one hD_r).mpr (by exact_mod_cast hA_le_D)
    have h1 : (A_num : ℝ) / (D_full : ℝ) - (E_num : ℝ) / (t : ℝ) ≤ (H₁ : ℝ) / (n : ℝ) ^ v := by
      have := mul_le_mul_of_nonneg_left hAD_le1 (show (0 : ℝ) ≤ (E_num : ℝ) / (t : ℝ) by positivity)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg Δ) hnv_t_pos.le)
    have hLHS_eq : (Δ : ℝ) * ((n : ℝ) ^ v * (t : ℝ)) *
        ((A_num : ℝ) / (D_full : ℝ) - (E_num : ℝ) / (t : ℝ)) =
        ((Δ : ℝ) * ((A_num : ℝ) / (D_full : ℝ)) - ((Δ * E_num : ℕ) : ℝ) / (t : ℝ)) *
        ((n : ℝ) ^ v * (t : ℝ)) := by push_cast; ring
    have hRHS_eq : (Δ : ℝ) * ((n : ℝ) ^ v * (t : ℝ)) * ((H₁ : ℝ) / (n : ℝ) ^ v) =
        (Δ : ℝ) * (t : ℝ) * (H₁ : ℝ) := by field_simp [(pow_pos hn_r v).ne']
    linarith
  have hcoef_lt := critical_vertex_real_gap ht_pos hD_pos hM_pos hgap ht_big
  exact lt_of_le_of_lt hLHS_ub (lt_of_lt_of_le (mul_lt_mul_of_pos_right hcoef_lt hnv_t_pos) hRHS_lb)

/-- **Universal Clique 2-for-1 Augmenting Packing Law (ALL `k ≥ 3, r ≥ 1`):**
Breaks Wave 12's Turán slope `(k - 1) * C(k, 2)` down to `(k - 2) * C(k, 2) + 1`! -/
theorem hasBalancedRainbowPropertyAt_r_Kk_augmenting {k r m : ℕ}
    (hk : 3 ≤ k) (hr : 1 ≤ r)
    (hm_gt : ((k - 2) * k.choose 2 + 1) * (r - 1) < m)
    (hgap : (k - 2) ^ (k - 2) * ((k.choose 2 - 1) ^ 3 + ((k - 2) * k.choose 2 + 1) * (k.choose 2).choose 2) <
      (k - 2).factorial * (m - ((k - 2) * k.choose 2 + 1) * (r - 1))) :
    HasBalancedRainbowPropertyAt (graphDisjointCopies r (⊤ : SimpleGraph (Fin k))) m := by
  let v := k - 1
  have hv_eq : v + 1 = k := by omega
  have hv2 : 2 ≤ v := by omega
  let e := k.choose 2
  have he_eq : (⊤ : SimpleGraph (Fin (v + 1))).edgeFinset.card = e := by
    have h1 : (⊤ : SimpleGraph (Fin (v + 1))).edgeFinset.card = (v + 1).choose 2 := by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    simpa [hv_eq, e] using h1
  have he_ge : 3 ≤ e := by
    calc 3 = Nat.choose 3 2 := by decide
      _ ≤ Nat.choose k 2 := Nat.choose_le_choose 2 hk
  let M_slope := (k - 2) * e + 1
  let Δ := m - M_slope * (r - 1)
  let D_full := (k - 2) ^ (k - 2) * M_slope
  let A_num := (k - 2).factorial
  let E_num := 2 * (k - 1) * (k - 1)
  let t₀ := 2 * M_slope * D_full *
    ((v + 1).choose 2 + m * (v + 1) ^ 2 + (e - 1) * (v + 1) ^ 2 + (k - 2) + Δ * E_num + 1)
  have hm_pos : 0 < m := by omega
  have hD_pos : 0 < D_full := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hM_D : M_slope ≤ D_full := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have hA_le_D : A_num ≤ D_full := by
    have h1 : (k - 2).factorial ≤ (k - 2) ^ (k - 2) := Nat.factorial_le_pow (k - 2)
    exact h1.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < M_slope))
  have hgap_scaled : D_full * ((e - 1) ^ 3 + M_slope * e.choose 2) < M_slope * A_num * Δ := by
    have h := Nat.mul_lt_mul_of_pos_left hgap (by omega : 0 < M_slope)
    dsimp only [D_full, A_num, Δ, M_slope, e] at h ⊢
    linarith
  have htrans : ∀ {n t : ℕ} (c : BalancedColoring n m t),
      t₀ ≤ t → n = m * t + 1 → HasRainbow c (graphDisjointCopies r (⊤ : SimpleGraph (Fin (v + 1)))) := by
    intro n t c ht hn
    have ht_pos : 0 < t := lt_of_lt_of_le (by
      have : 0 < 2 * M_slope * D_full := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hD_pos
      exact Nat.mul_pos this (by omega)) ht
    let w₀ : Fin (v + 1) := Fin.last v
    let u₀ : Fin (v + 1) := ⟨0, by omega⟩
    have huw : (⊤ : SimpleGraph (Fin (v + 1))).Adj u₀ w₀ := by
      rw [SimpleGraph.top_adj]; intro h; have := congrArg Fin.val h; dsimp [u₀, w₀] at this; omega
    have hb_eq : (((⊤ : SimpleGraph (Fin (v + 1))).neighborFinset w₀).erase u₀).card = k - 2 := by
      have hn_eq : (⊤ : SimpleGraph (Fin (v + 1))).neighborFinset w₀ = Finset.univ.erase w₀ := by
        ext x; simp
      have hmem : u₀ ∈ Finset.univ.erase w₀ := Finset.mem_erase.mpr ⟨huw, Finset.mem_univ _⟩
      rw [hn_eq, Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      omega
    refine hasRainbow_r_critical_vertex_of_hom_lb c (⊤ : SimpleGraph (Fin (v + 1))) u₀ w₀ huw hv2
      (by omega) hr (fun s hs C0 hC0 => ?_)
    have hF1_eq : (⊤ : SimpleGraph (Fin (v + 1))).comap w₀.succAbove = (⊤ : SimpleGraph (Fin v)) := by
      ext i j; simp [SimpleGraph.comap_adj, SimpleGraph.top_adj, Fin.succAbove_right_injective.ne_iff]
    let Δ_s := m - M_slope * s
    let Δ' := Δ_s + s
    have hs_le_r : s ≤ r - 1 := by omega
    have hMs_le_m : M_slope * s ≤ m := (Nat.mul_le_mul_left M_slope hs_le_r).trans (le_of_lt hm_gt)
    have hMΔ' : m ≤ M_slope * Δ' := by
      have h1 : Δ_s + M_slope * s = m := Nat.sub_add_cancel hMs_le_m
      have h2 : Δ_s ≤ M_slope * Δ_s := Nat.le_mul_of_pos_left _ (by omega : 0 < M_slope)
      dsimp [Δ']; rw [mul_add]; omega
    have hgap_mm : (v - 1) * (m - C0.card) + Δ' ≤ m := by
      have hX : m - C0.card = s * e := by
        rw [hC0, he_eq]
        have : s * e ≤ m := by
          have he1 : e ≤ M_slope := le_trans (Nat.le_mul_of_pos_left e (by omega)) (Nat.le_succ _)
          calc s * e = e * s := mul_comm _ _
            _ ≤ M_slope * s := Nat.mul_le_mul_right _ he1
            _ ≤ m := hMs_le_m
        exact Nat.sub_sub_self this
      rw [hX]
      have : (v - 1) * (s * e) + Δ' = M_slope * s + Δ_s := by
        dsimp [Δ', M_slope]; rw [show v - 1 = k - 2 by omega]; ring
      rw [this]; exact le_of_eq (Nat.add_sub_of_le hMs_le_m)
    have h2v2 : 2 * v * v ≤ t := by
      have h1 : 2 * v * v ≤ Δ * E_num := by
        have hΔ1 : 1 ≤ Δ := Nat.sub_pos_of_lt hm_gt
        calc 2 * v * v = 1 * E_num := by dsimp [E_num, v]; ring
          _ ≤ Δ * E_num := Nat.mul_le_mul_right _ hΔ1
      have h2 : 1 ≤ 2 * M_slope * D_full := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hD_pos
      calc 2 * v * v ≤ Δ * E_num := h1
        _ ≤ (v + 1).choose 2 + m * (v + 1) ^ 2 + (e - 1) * (v + 1) ^ 2 + (k - 2) + Δ * E_num + 1 := by omega
        _ ≤ t₀ := Nat.le_mul_of_pos_left _ h2
        _ ≤ t := ht
    have hcl := clique_hom_density_lb_local c C0 hn (by omega : 2 ≤ v) hm_pos hgap_mm h2v2
    have hrat_lb : (A_num : ℝ) / (D_full : ℝ) ≤
        (((v - 2).factorial * Δ' : ℕ) : ℝ) / (((v - 1) ^ (v - 2) * m : ℕ) : ℝ) := by
      have hkm2_pos : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 2)
      have hfact_eq : A_num = (k - 2) * (v - 2).factorial := by
        dsimp [A_num]
        conv_lhs => rw [show k - 2 = (v - 2) + 1 by omega, Nat.factorial_succ]
        rw [show (v - 2) + 1 = k - 2 by omega]
      have hpow_eq : (k - 2) ^ (k - 2) = (k - 2) * (v - 1) ^ (v - 2) := by
        rw [show v - 1 = k - 2 by omega]
        calc (k - 2) ^ (k - 2) = (k - 2) ^ ((v - 2) + 1) := by rw [show k - 2 = (v - 2) + 1 by omega]
          _ = (k - 2) * (k - 2) ^ (v - 2) := pow_succ' _ _
      have hM_r : (0 : ℝ) < (M_slope : ℝ) := by exact_mod_cast (by omega : 0 < M_slope)
      have hvp_pos : (0 : ℝ) < (((v - 1) ^ (v - 2) : ℕ) : ℝ) := by
        exact_mod_cast pow_pos (by omega : 0 < v - 1) (v - 2)
      have hD_eq : (D_full : ℝ) = ((k - 2 : ℕ) : ℝ) * (((v - 1) ^ (v - 2) : ℕ) : ℝ) * (M_slope : ℝ) := by
        dsimp [D_full]; rw [hpow_eq]; push_cast; ring
      have hA_eq : (A_num : ℝ) = ((k - 2 : ℕ) : ℝ) * (((v - 2).factorial : ℕ) : ℝ) := by
        rw [hfact_eq]; push_cast; ring
      have hcancel : (A_num : ℝ) / (D_full : ℝ) =
          (((v - 2).factorial : ℕ) : ℝ) / (((v - 1) ^ (v - 2) : ℕ) : ℝ) / (M_slope : ℝ) := by
        rw [hA_eq, hD_eq]
        field_simp [hkm2_pos.ne', hM_r.ne', hvp_pos.ne']
      rw [hcancel, div_div, Nat.cast_mul, Nat.cast_mul,
          div_le_div_iff₀ (mul_pos hvp_pos hM_r) (mul_pos hvp_pos (by exact_mod_cast hm_pos))]
      have hMΔ'_r : (m : ℝ) ≤ (M_slope : ℝ) * (Δ' : ℝ) := by exact_mod_cast hMΔ'
      calc (((v - 2).factorial : ℕ) : ℝ) * ((((v - 1) ^ (v - 2) : ℕ) : ℝ) * (m : ℝ))
          ≤ (((v - 2).factorial : ℕ) : ℝ) * ((((v - 1) ^ (v - 2) : ℕ) : ℝ) * ((M_slope : ℝ) * (Δ' : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMΔ'_r hvp_pos.le) (Nat.cast_nonneg _)
        _ = _ := by ring
    have hH1_lb : (1 - (E_num : ℝ) / (t : ℝ)) * ((A_num : ℝ) / (D_full : ℝ)) ≤
        ((graphHoms ((⊤ : SimpleGraph (Fin (v + 1))).comap w₀.succAbove) (colorSubgraph c C0)).card : ℝ) / (n : ℝ) ^ v := by
      have he1 : (1 - (E_num : ℝ) / (t : ℝ)) = (1 - 2 * (v : ℝ) * (v : ℝ) / (t : ℝ)) := by
        dsimp [E_num, v]; push_cast; ring
      have he1_nn : 0 ≤ 1 - 2 * (v : ℝ) * (v : ℝ) / (t : ℝ) := by
        have : 2 * (v : ℝ) * (v : ℝ) ≤ (t : ℝ) := by exact_mod_cast h2v2
        have : 2 * (v : ℝ) * (v : ℝ) / (t : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast ht_pos)).mpr this
        linarith
      have hstep := (mul_le_mul_of_nonneg_left hrat_lb he1_nn).trans hcl
      have heq_f : (graphHoms ((⊤ : SimpleGraph (Fin (v + 1))).comap w₀.succAbove) (colorSubgraph c C0)).card =
          (graphHoms (⊤ : SimpleGraph (Fin v)) (colorSubgraph c C0)).card := by
        congr 1; ext f; simp [graphHoms, hF1_eq]
      rw [he1, heq_f]; exact hstep
    have hH1_le : (graphHoms ((⊤ : SimpleGraph (Fin (v + 1))).comap w₀.succAbove) (colorSubgraph c C0)).card ≤ n ^ v :=
      (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
    have hC0_rw : C0.card * t = (m - s * e) * t := by rw [hC0, he_eq]
    have harith := critical_vertex_margin_arith (n := n) (m := m) (t := t) (v := v) (s := s) (r := r)
      (e := e) (b := k - 2) (Δ := Δ) (A_num := A_num) (D_full := D_full) (E_num := E_num)
      hn hm_pos ht_pos hs (by omega) rfl (Nat.sub_pos_of_lt hm_gt) hD_pos hA_le_D hgap_scaled hH1_le (by omega) hH1_lb ht
    dsimp only [] at harith ⊢
    rw [he_eq, hb_eq, hC0_rw]
    exact harith
  refine ⟨t₀, fun t ht c => ?_⟩
  have h := htrans c ht rfl
  rcases h with ⟨emb, hrain⟩
  let eqv : Fin (r * k) ≃ Fin (r * (v + 1)) := finCongr (by rw [hv_eq])
  refine ⟨eqv.toEmbedding.trans emb, fun x₁ y₁ x₂ y₂ h1 h2 hc => ?_⟩
  have h1' : (graphDisjointCopies r (⊤ : SimpleGraph (Fin (v + 1)))).Adj (eqv x₁) (eqv y₁) := by
    simp only [graphDisjointCopies, dif_pos (by omega : 0 < k), dif_pos (by omega : 0 < v + 1),
      SimpleGraph.top_adj] at h1 ⊢
    exact ⟨by simpa [eqv, hv_eq] using h1.1, fun he => h1.2 (Fin.ext (by simpa [eqv, hv_eq] using congrArg Fin.val he))⟩
  have h2' : (graphDisjointCopies r (⊤ : SimpleGraph (Fin (v + 1)))).Adj (eqv x₂) (eqv y₂) := by
    simp only [graphDisjointCopies, dif_pos (by omega : 0 < k), dif_pos (by omega : 0 < v + 1),
      SimpleGraph.top_adj] at h2 ⊢
    exact ⟨by simpa [eqv, hv_eq] using h2.1, fun he => h2.2 (Fin.ext (by simpa [eqv, hv_eq] using congrArg Fin.val he))⟩
  have hs := hrain h1' h2' hc
  rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [eqv.injective ha, eqv.injective hb]
  · rw [eqv.injective ha, eqv.injective hb, Sym2.eq_swap]

/-- Direct `FormalConjectures` bridge for `r K_k` (universal 2-for-1 augmenting law). -/
theorem fc_hasRainbow_r_Kk_augmenting {k r m : ℕ}
    (hk : 3 ≤ k) (hr : 1 ≤ r)
    (hm_gt : ((k - 2) * k.choose 2 + 1) * (r - 1) < m)
    (hgap : (k - 2) ^ (k - 2) * ((k.choose 2 - 1) ^ 3 + ((k - 2) * k.choose 2 + 1) * (k.choose 2).choose 2) <
      (k - 2).factorial * (m - ((k - 2) * k.choose 2 + 1) * (r - 1))) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphDisjointCopies r (⊤ : SimpleGraph (Fin k))).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_Kk_augmenting hk hr hm_gt hgap with ⟨t₀, ht₀⟩
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy (by omega) rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC (by omega) rfl C hbal))⟩

/-! ### 5. Concrete Universal Clique Corollaries (`r K₄`, `r K₅`, `r K₆`) -/

/-- **`r K₄` for ALL `r ≥ 1` at `m ≥ 13r + 641`** (beats Wave 12 `18r + 50` and Wave 13 `16r + 800`!). -/
theorem hasBalancedRainbowPropertyAt_r_K4_13r {r m : ℕ} (hr : 1 ≤ r) (hm : 13 * r + 641 ≤ m) :
    HasBalancedRainbowPropertyAt (graphDisjointCopies r (⊤ : SimpleGraph (Fin 4))) m :=
  hasBalancedRainbowPropertyAt_r_Kk_augmenting (k := 4) (by decide) hr
    (by change 13 * (r - 1) < m; omega)
    (by change 4 * (125 + 13 * 15) < 2 * (m - 13 * (r - 1)); omega)

theorem fc_hasRainbow_r_K4_13r {r m : ℕ} (hr : 1 ≤ r) (hm : 13 * r + 641 ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphDisjointCopies r (⊤ : SimpleGraph (Fin 4))).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_K4_13r hr hm with ⟨t₀, ht₀⟩
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy (by omega) rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC (by omega) rfl C hbal))⟩

/-- **`r K₅` for ALL `r ≥ 1` at `m ≥ 31r + 9559`** (beats Wave 12 `40r + 441` and Wave 13 `39r + 1000`!). -/
theorem hasBalancedRainbowPropertyAt_r_K5_31r {r m : ℕ} (hr : 1 ≤ r) (hm : 31 * r + 9559 ≤ m) :
    HasBalancedRainbowPropertyAt (graphDisjointCopies r (⊤ : SimpleGraph (Fin 5))) m :=
  hasBalancedRainbowPropertyAt_r_Kk_augmenting (k := 5) (by decide) hr
    (by change 31 * (r - 1) < m; omega)
    (by change 27 * (729 + 31 * 45) < 6 * (m - 31 * (r - 1)); omega)

theorem fc_hasRainbow_r_K5_31r {r m : ℕ} (hr : 1 ≤ r) (hm : 31 * r + 9559 ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphDisjointCopies r (⊤ : SimpleGraph (Fin 5))).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_K5_31r hr hm with ⟨t₀, ht₀⟩
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy (by omega) rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC (by omega) rfl C hbal))⟩

/-- **`r K₆` for ALL `r ≥ 1` at `m ≥ 61r + 97590`** (beats Wave 12 `75r + 2735`!). -/
theorem hasBalancedRainbowPropertyAt_r_K6_61r {r m : ℕ} (hr : 1 ≤ r) (hm : 61 * r + 97590 ≤ m) :
    HasBalancedRainbowPropertyAt (graphDisjointCopies r (⊤ : SimpleGraph (Fin 6))) m :=
  hasBalancedRainbowPropertyAt_r_Kk_augmenting (k := 6) (by decide) hr
    (by change 61 * (r - 1) < m; omega)
    (by change 256 * (2744 + 61 * 105) < 24 * (m - 61 * (r - 1)); omega)

theorem fc_hasRainbow_r_K6_61r {r m : ℕ} (hr : 1 ≤ r) (hm : 61 * r + 97590 ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphDisjointCopies r (⊤ : SimpleGraph (Fin 6))).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_K6_61r hr hm with ⟨t₀, ht₀⟩
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy (by omega) rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC (by omega) rfl C hbal))⟩

/-! ### 6. Universal Critical-Chromatic 2-for-1 Augmenting Packing Law -/

/-- **Universal Critical-Chromatic 2-for-1 Augmenting Packing Law:**
For ANY finite graph `F` on `Fin (v + 1)` (`2 ≤ v`, `2 ≤ e(F)`) with edge `u₀ w₀`
(`b = |N_F(w₀) \ {u₀}|`) such that `F - w₀` is properly `χ₁`-colorable (`2 ≤ χ₁`, `χ₁ - 1 ≤ b`)
with part sizes `a i ≥ 1` (`P = ∏ i, a i`), setting `M_slope = b * e + 1` and
`D_den = (χ₁ - 1)^(χ₁ - 2) * M_slope`, whenever `M_slope * (r - 1) < m` and
`D_den^P * ((e - 1)^3 + M_slope * C(e, 2)) < M_slope * ((χ₁ - 2)!)^P * (m - M_slope * (r - 1))`,
`HasBalancedRainbowPropertyAt (graphDisjointCopies r F) m` holds. -/
theorem hasBalancedRainbowPropertyAt_r_critical_chromatic {v χ₁ r m : ℕ}
    (F : SimpleGraph (Fin (v + 1))) [DecidableRel F.Adj]
    (u₀ w₀ : Fin (v + 1)) (huw : F.Adj u₀ w₀)
    (a : Fin χ₁ → ℕ)
    (hpart : ∃ col : Fin v → Fin χ₁,
      (∀ i j : Fin v, (F.comap w₀.succAbove).Adj i j → col i ≠ col j) ∧
      ∀ c' : Fin χ₁, (Finset.univ.filter fun i : Fin v => col i = c').card = a c')
    (hv : 2 ≤ v) (he : 2 ≤ F.edgeFinset.card) (hχ : 2 ≤ χ₁)
    (hχb : χ₁ - 1 ≤ ((F.neighborFinset w₀).erase u₀).card)
    (ha : ∀ i : Fin χ₁, 1 ≤ a i) (hr : 1 ≤ r)
    (hm_gt : (((F.neighborFinset w₀).erase u₀).card * F.edgeFinset.card + 1) * (r - 1) < m)
    (hgap : (((χ₁ - 1) ^ (χ₁ - 2) *
        (((F.neighborFinset w₀).erase u₀).card * F.edgeFinset.card + 1)) ^ (∏ i : Fin χ₁, a i)) *
        ((F.edgeFinset.card - 1) ^ 3 +
          (((F.neighborFinset w₀).erase u₀).card * F.edgeFinset.card + 1) *
            F.edgeFinset.card.choose 2) <
      (((F.neighborFinset w₀).erase u₀).card * F.edgeFinset.card + 1) *
        (((χ₁ - 2).factorial) ^ (∏ i : Fin χ₁, a i)) *
        (m - (((F.neighborFinset w₀).erase u₀).card * F.edgeFinset.card + 1) * (r - 1))) :
    HasBalancedRainbowPropertyAt (graphDisjointCopies r F) m := by
  let e := F.edgeFinset.card
  let b := ((F.neighborFinset w₀).erase u₀).card
  let F₁ : SimpleGraph (Fin v) := F.comap w₀.succAbove
  let P := ∏ i : Fin χ₁, a i
  let M_slope := b * e + 1
  let D_den := (χ₁ - 1) ^ (χ₁ - 2) * M_slope
  let D_full := D_den ^ P
  let A_num := (χ₁ - 2).factorial ^ P
  let Δ := m - M_slope * (r - 1)
  let E_num := 2 * P * χ₁ * χ₁
  have hsum_a : ∑ i : Fin χ₁, a i = v := by
    rcases hpart with ⟨col, _, hca⟩
    calc ∑ i : Fin χ₁, a i
        = ∑ i : Fin χ₁, (Finset.univ.filter fun u : Fin v => col u = i).card :=
            Finset.sum_congr rfl fun i _ => (hca i).symm
      _ = (Finset.univ.biUnion fun i : Fin χ₁ => Finset.univ.filter fun u : Fin v => col u = i).card := by
            rw [Finset.card_biUnion]
            intro i _ j _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro u h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      _ = v := by
            have : (Finset.univ.biUnion fun i : Fin χ₁ => Finset.univ.filter fun u : Fin v => col u = i) =
                Finset.univ := by ext u; simp
            rw [this, Finset.card_univ, Fintype.card_fin]
  have hP_pos : 1 ≤ P := Finset.one_le_prod' fun i _ => ha i
  have hm_pos : 0 < m := by omega
  have hDden_pos : 0 < D_den := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hD_pos : 0 < D_full := pow_pos hDden_pos P
  have hA_le_D : A_num ≤ D_full := by
    refine Nat.pow_le_pow_left ?_ P
    have h1 : (χ₁ - 2).factorial ≤ (χ₁ - 1) ^ (χ₁ - 2) :=
      (Nat.factorial_le_pow (χ₁ - 2)).trans (Nat.pow_le_pow_left (by omega) _)
    exact h1.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < M_slope))
  let t₀ := 2 * M_slope * D_full *
    ((v + 1).choose 2 + m * (v + 1) ^ 2 + (e - 1) * (v + 1) ^ 2 + b + Δ * E_num + 1)
  refine ⟨t₀, fun t ht c => ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (by
    have : 0 < 2 * M_slope * D_full := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hD_pos
    exact Nat.mul_pos this (by omega)) ht
  let n := m * t + 1
  have hn_pos : 0 < n := by omega
  refine hasRainbow_r_critical_vertex_of_hom_lb c F u₀ w₀ huw hv he hr (fun s hs C0 hC0 => ?_)
  let G := colorSubgraph c C0
  have hdep_le_hom : (depMultipartiteHoms G a).card ≤ (graphHoms F₁ G).card := by
    rcases hpart with ⟨col, hcol_adj, hca⟩
    let eqv (i : Fin χ₁) := (Finset.univ.filter fun u : Fin v => col u = i).equivFinOfCardEq (hca i)
    let ψ : Fin v → (Σ i : Fin χ₁, Fin (a i)) := fun u =>
      ⟨col u, eqv (col u) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
    have hψ_inj : Function.Injective ψ := fun u₁ u₂ h => by
      have hc : col u₁ = col u₂ := congrArg Sigma.fst h
      have hval : (eqv (col u₁) ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val =
          (eqv (col u₂) ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val :=
        congrArg (fun x : Σ i : Fin χ₁, Fin (a i) => x.2.val) h
      have heq_f : ∀ (i j : Fin χ₁) (hij : i = j) (h1 : col u₁ = i) (h2 : col u₂ = j),
          (eqv i ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).val =
          (eqv j ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩).val →
          (eqv i ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).val =
          (eqv i ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.trans hij.symm⟩⟩).val :=
        fun i j hij h1 h2 hv' => by subst hij; exact hv'
      have hs' : eqv (col u₁) ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ =
          eqv (col u₁) ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.symm⟩⟩ :=
        Fin.ext (heq_f (col u₁) (col u₂) hc rfl rfl hval)
      exact congrArg Subtype.val ((eqv (col u₁)).injective hs')
    have hψ_bij : Function.Bijective ψ :=
      (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by simp [Fintype.card_sigma, hsum_a]⟩
    let ψ_eq := Equiv.ofBijective ψ hψ_bij
    refine Finset.card_le_card_of_injOn (fun g u => g (ψ u).1 (ψ u).2)
      (fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u w huw' =>
        (Finset.mem_filter.mp hg).2 (col u) (col w) (hcol_adj u w huw') _ _⟩)
      (fun g₁ _ g₂ _ heq => by
        funext i x
        have := congrFun heq (ψ_eq.symm ⟨i, x⟩)
        have hback : ψ (ψ_eq.symm ⟨i, x⟩) = ⟨i, x⟩ := ψ_eq.apply_symm_apply ⟨i, x⟩
        change g₁ (ψ (ψ_eq.symm ⟨i, x⟩)).1 (ψ (ψ_eq.symm ⟨i, x⟩)).2 =
          g₂ (ψ (ψ_eq.symm ⟨i, x⟩)).1 (ψ (ψ_eq.symm ⟨i, x⟩)).2 at this
        rw [hback] at this; exact this)
  let Δ_s := m - M_slope * s
  let Δ' := Δ_s + s
  have hs_le_r : s ≤ r - 1 := by omega
  have hMs_le_m : M_slope * s ≤ m := (Nat.mul_le_mul_left M_slope hs_le_r).trans (le_of_lt hm_gt)
  have hMΔ' : m ≤ M_slope * Δ' := by
    have h1 : Δ_s + M_slope * s = m := Nat.sub_add_cancel hMs_le_m
    have h2 : Δ_s ≤ M_slope * Δ_s := Nat.le_mul_of_pos_left _ (by omega : 0 < M_slope)
    dsimp [Δ']; rw [mul_add]; omega
  have hgap_mm : (χ₁ - 1) * (m - C0.card) + Δ' ≤ m := by
    have hX : m - C0.card = s * e := by
      rw [hC0]; change m - (m - s * e) = s * e
      have hse_le : s * e ≤ m := by
        have hb1 : 1 ≤ b := by omega
        have he1 : e ≤ M_slope := le_trans (Nat.le_mul_of_pos_left e hb1) (Nat.le_succ _)
        calc s * e = e * s := mul_comm _ _
          _ ≤ M_slope * s := Nat.mul_le_mul_right _ he1
          _ ≤ m := hMs_le_m
      exact Nat.sub_sub_self hse_le
    rw [hX]
    have h1 : (χ₁ - 1) * (s * e) ≤ b * (s * e) := Nat.mul_le_mul_right _ hχb
    have h2 : b * (s * e) + Δ' = M_slope * s + Δ_s := by dsimp [Δ', M_slope]; ring
    have h3 : M_slope * s + Δ_s = m := Nat.add_sub_of_le hMs_le_m
    exact (Nat.add_le_add_right h1 _).trans (h2.trans h3).le
  have h2χ2 : 2 * χ₁ * χ₁ ≤ t := by
    have h1 : 2 * χ₁ * χ₁ ≤ Δ * E_num := by
      have hΔ1 : 1 ≤ Δ := Nat.sub_pos_of_lt hm_gt
      have hP1 : 1 ≤ P := hP_pos
      calc 2 * χ₁ * χ₁ = 1 * (2 * 1 * χ₁ * χ₁) := by ring
        _ ≤ Δ * (2 * P * χ₁ * χ₁) := Nat.mul_le_mul hΔ1
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hP1)))
    have h2 : 1 ≤ 2 * M_slope * D_full := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hD_pos
    calc 2 * χ₁ * χ₁ ≤ Δ * E_num := h1
      _ ≤ (v + 1).choose 2 + m * (v + 1) ^ 2 + (e - 1) * (v + 1) ^ 2 + b + Δ * E_num + 1 := by omega
      _ ≤ t₀ := Nat.le_mul_of_pos_left _ h2
      _ ≤ t := ht
  have hcl := clique_hom_density_lb_local c C0 rfl hχ hm_pos hgap_mm h2χ2
  have hrat_lb : (((χ₁ - 2).factorial : ℕ) : ℝ) / (D_den : ℝ) ≤
      ((((χ₁ - 2).factorial * Δ' : ℕ) : ℝ) / (((χ₁ - 1) ^ (χ₁ - 2) * m : ℕ) : ℝ)) := by
    have hχ1m_pos : (0 : ℝ) < (((χ₁ - 1) ^ (χ₁ - 2) * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (pow_pos (by omega : 0 < χ₁ - 1) (χ₁ - 2)) hm_pos
    rw [div_le_div_iff₀ (by exact_mod_cast hDden_pos) hχ1m_pos]
    have hMΔ'_r : (m : ℝ) ≤ (M_slope : ℝ) * (Δ' : ℝ) := by exact_mod_cast hMΔ'
    push_cast [D_den]
    calc ((χ₁ - 2).factorial : ℝ) * (((χ₁ - 1 : ℕ) : ℝ) ^ (χ₁ - 2) * (m : ℝ))
        ≤ ((χ₁ - 2).factorial : ℝ) * (((χ₁ - 1 : ℕ) : ℝ) ^ (χ₁ - 2) * ((M_slope : ℝ) * (Δ' : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMΔ'_r (by positivity)) (by positivity)
      _ = _ := by ring
  have h2χt : 2 * (χ₁ : ℝ) * (χ₁ : ℝ) / (t : ℝ) ≤ 1 :=
    (div_le_one (by exact_mod_cast ht_pos)).mpr (by exact_mod_cast h2χ2)
  have hH1_lb : (1 - (E_num : ℝ) / (t : ℝ)) * ((A_num : ℝ) / (D_full : ℝ)) ≤
      ((graphHoms F₁ G).card : ℝ) / (n : ℝ) ^ v := by
    have hstep1 : (1 - 2 * (χ₁ : ℝ) * (χ₁ : ℝ) / (t : ℝ)) * (((χ₁ - 2).factorial : ℕ) : ℝ) / (D_den : ℝ) ≤
        ((graphHoms (⊤ : SimpleGraph (Fin χ₁)) G).card : ℝ) / (n : ℝ) ^ χ₁ := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hrat_lb (by linarith)).trans hcl
    have hpow := pow_le_pow_left₀ (by
      exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by exact_mod_cast hDden_pos.le))
      hstep1 P
    have hbernP : 1 - (E_num : ℝ) / (t : ℝ) ≤ (1 - 2 * (χ₁ : ℝ) * (χ₁ : ℝ) / (t : ℝ)) ^ P := by
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(2 * (χ₁ : ℝ) * (χ₁ : ℝ) / (t : ℝ)) by linarith) P
      simpa [E_num, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hb
    have hdep := depMultipartite_density_ge G hn_pos a ha
    rw [hsum_a] at hdep
    have hcast_h : ((depMultipartiteHoms G a).card : ℝ) ≤ ((graphHoms F₁ G).card : ℝ) := by
      exact_mod_cast hdep_le_hom
    calc (1 - (E_num : ℝ) / (t : ℝ)) * ((A_num : ℝ) / (D_full : ℝ))
        ≤ (1 - 2 * (χ₁ : ℝ) * (χ₁ : ℝ) / (t : ℝ)) ^ P * ((A_num : ℝ) / (D_full : ℝ)) :=
            mul_le_mul_of_nonneg_right hbernP (by positivity)
      _ = ((1 - 2 * (χ₁ : ℝ) * (χ₁ : ℝ) / (t : ℝ)) * (((χ₁ - 2).factorial : ℕ) : ℝ) / (D_den : ℝ)) ^ P := by
            simp only [A_num, D_full, Nat.cast_pow, mul_pow, div_pow, mul_div_assoc]
      _ ≤ (((graphHoms (⊤ : SimpleGraph (Fin χ₁)) G).card : ℝ) / (n : ℝ) ^ χ₁) ^ P := hpow
      _ ≤ ((depMultipartiteHoms G a).card : ℝ) / (n : ℝ) ^ v := hdep
      _ ≤ ((graphHoms F₁ G).card : ℝ) / (n : ℝ) ^ v :=
            div_le_div_of_nonneg_right hcast_h (by positivity)
  have hH1_le : (graphHoms F₁ G).card ≤ n ^ v :=
    (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
  have hC0_rw : C0.card * t = (m - s * e) * t := by rw [hC0]
  have harith := critical_vertex_margin_arith (n := n) (m := m) (t := t) (v := v) (s := s) (r := r)
    (e := e) (b := b) (Δ := Δ) (A_num := A_num) (D_full := D_full) (E_num := E_num)
    rfl hm_pos ht_pos hs (by omega) rfl (Nat.sub_pos_of_lt hm_gt) hD_pos hA_le_D hgap hH1_le (by omega) hH1_lb ht
  dsimp only [] at harith ⊢
  rw [hC0_rw]
  exact harith

/-- Direct `FormalConjectures` bridge for the universal critical-chromatic 2-for-1 packing law. -/
theorem fc_hasRainbow_r_critical_chromatic {v χ₁ r m : ℕ}
    (F : SimpleGraph (Fin (v + 1))) [DecidableRel F.Adj]
    (u₀ w₀ : Fin (v + 1)) (huw : F.Adj u₀ w₀)
    (a : Fin χ₁ → ℕ)
    (hpart : ∃ col : Fin v → Fin χ₁,
      (∀ i j : Fin v, (F.comap w₀.succAbove).Adj i j → col i ≠ col j) ∧
      ∀ c' : Fin χ₁, (Finset.univ.filter fun i : Fin v => col i = c').card = a c')
    (hv : 2 ≤ v) (he : 2 ≤ F.edgeFinset.card) (hχ : 2 ≤ χ₁)
    (hχb : χ₁ - 1 ≤ ((F.neighborFinset w₀).erase u₀).card)
    (ha : ∀ i : Fin χ₁, 1 ≤ a i) (hr : 1 ≤ r)
    (hm_gt : (((F.neighborFinset w₀).erase u₀).card * F.edgeFinset.card + 1) * (r - 1) < m)
    (hgap : (((χ₁ - 1) ^ (χ₁ - 2) *
        (((F.neighborFinset w₀).erase u₀).card * F.edgeFinset.card + 1)) ^ (∏ i : Fin χ₁, a i)) *
        ((F.edgeFinset.card - 1) ^ 3 +
          (((F.neighborFinset w₀).erase u₀).card * F.edgeFinset.card + 1) *
            F.edgeFinset.card.choose 2) <
      (((F.neighborFinset w₀).erase u₀).card * F.edgeFinset.card + 1) *
        (((χ₁ - 2).factorial) ^ (∏ i : Fin χ₁, a i)) *
        (m - (((F.neighborFinset w₀).erase u₀).card * F.edgeFinset.card + 1) * (r - 1))) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphDisjointCopies r F).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_critical_chromatic F u₀ w₀ huw a hpart hv he hχ hχb ha hr hm_gt hgap with ⟨t₀, ht₀⟩
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy (by omega) rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC (by omega) rfl C hbal))⟩

end Erdos811.UniversalAugmentingPacking

