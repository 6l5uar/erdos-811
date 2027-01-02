import Erdos811.Core
import Erdos811.SlackEndToEnd
import Erdos811.TwoK3Bowtie
import Erdos811.ZeroDensityBarriers
import Erdos811.SlackOneZeroDensityBarriers
import Erdos811.SlackTwoZeroDensityBarriers
import Erdos811.UniversalLawsTierA
import Erdos811.BowtieW6BarrierAndRigidity
import Erdos811.K24m9PolygonRigidity
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Universal Maximum-Average-Degree (MAD) Lower Bound & Non-Overlapping `m₀ < m₀⁺` Separations

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

## Main Results
1. **Subgraph Monotonicity (`IsSubgraphEmb` & `H' ≤ H`):**
   - `hasRainbow_of_subgraphEmb`, `hasRainbow_of_le`
   - `hasBalancedRainbowPropertyAt_of_subgraphEmb`, `hasBalancedRainbowPropertyAt_of_le`
   - `card_edgeFinset_le_of_subgraphEmb`
   - `card_rainbowEmbeddings_le_of_subgraphEmb` (`|emb(H)| ≤ n^(v - v') · |emb(H')|`)
   - `hasPositiveRainbowDensityAt_of_subgraphEmb`, `hasPositiveRainbowDensityAt_of_le`
   - `fc_hasRainbow_of_subgraphEmb` (`FormalConjectures` bridge)
2. **Universal MAD Slack Lower Bound (ALL simple graphs, ZERO 2-percolation, ZERO min-degree):**
   - `not_hasBalancedRainbowPropertyAt_universal_mad_lb`
   - `not_hasBalancedRainbowPropertyAt_of_induced_subset_mad`
   - `not_hasBalancedRainbowProperty_of_dense_subgraph`
   - `fc_not_hasRainbowProperty_of_dense_subgraph`
3. **Regime I ↔ II Transition Tight Examples (Dense Core Dominance Over Sparse Tails):**
   - `not_hasBalancedRainbowPropertyAt_clique_plus_path` & `fc_not_hasRainbowProperty_clique_plus_path`
   - `not_hasBalancedRainbowPropertyAt_biclique_plus_path` & `fc_not_hasRainbowProperty_biclique_plus_path`
   - `not_hasBalancedRainbowPropertyAt_clique_disj_rK3` & `fc_not_hasRainbowProperty_clique_disj_rK3`
4. **Non-Overlapping Infinite `m₀(H) < m₀⁺(H)` Separations (ZERO overlap with `C_{2^d - 2}`):**
   - Subgraph-lifted zero-density barriers (`Bowtie`/`2K_3` `m ∈ {6,7,8}`, `Domino` `m = 8`, `K_{2,4}` `m = 9`)
   - Universal 2-core strict separation lifting theorems (`Bowtie`/`2K_3` cores at `m = 8` & zero-slack `e = 8` + `FCHasRainbowProperty`)
   - Concrete & infinite families (`Bowtie + 2 pendants`, `Bowtie + P_3`, `2K_3 + 2 pendants`,
     `Bowtie + centerLeaf`, `Bowtie + wingLeaf`, `2K_3 + leaf`, and `Bowtie + 2 pendants ⊔ s·K_1` for all `s : ℕ`).
-/

namespace Erdos811.UniversalMadLowerBound

open Finset SimpleGraph
open scoped BigOperators
open Erdos811 Erdos811.EndToEnd Erdos811.ZeroDensityBarriers
open Erdos811.SlackOneZeroDensityBarriers Erdos811.SlackTwoZeroDensityBarriers
open Erdos811.UniversalLawsTierA Erdos811.BowtieW6BarrierAndRigidity Erdos811.K24m9PolygonRigidity

/-! ### Section 1: Subgraph Monotonicity -/

/-- `ι : Fin v' ↪ Fin v` embeds `H'` as a (not necessarily induced) subgraph of `H`. -/
def IsSubgraphEmb {v' v : ℕ} (H' : SimpleGraph (Fin v')) (H : SimpleGraph (Fin v))
    (ι : Fin v' ↪ Fin v) : Prop :=
  ∀ u w : Fin v', H'.Adj u w → H.Adj (ι u) (ι w)

/-- Helper: `H' ≤ H` yields a subgraph embedding along the identity. -/
lemma isSubgraphEmb_of_le {v : ℕ} {H' H : SimpleGraph (Fin v)} (hle : H' ≤ H) :
    IsSubgraphEmb H' H (Function.Embedding.refl (Fin v)) :=
  fun _ _ h => hle h

/-- Transitivity of subgraph embeddings. -/
lemma isSubgraphEmb_trans {v₁ v₂ v₃ : ℕ}
    {H₁ : SimpleGraph (Fin v₁)} {H₂ : SimpleGraph (Fin v₂)} {H₃ : SimpleGraph (Fin v₃)}
    {ι₁ : Fin v₁ ↪ Fin v₂} {ι₂ : Fin v₂ ↪ Fin v₃}
    (h₁ : IsSubgraphEmb H₁ H₂ ι₁) (h₂ : IsSubgraphEmb H₂ H₃ ι₂) :
    IsSubgraphEmb H₁ H₃ (ι₁.trans ι₂) :=
  fun u w ha => h₂ _ _ (h₁ u w ha)

/-- A rainbow copy of `H` restricts to a rainbow copy of any subgraph `H'`. -/
theorem hasRainbow_of_subgraphEmb {n m t v' v : ℕ} {c : BalancedColoring n m t}
    {H' : SimpleGraph (Fin v')} {H : SimpleGraph (Fin v)} {ι : Fin v' ↪ Fin v}
    (hsub : IsSubgraphEmb H' H ι) (hH : HasRainbow c H) :
    HasRainbow c H' := by
  rcases hH with ⟨f, hrain⟩
  refine ⟨ι.trans f, fun u₁ w₁ u₂ w₂ h1 h2 hc => ?_⟩
  have hsym := hrain (hsub u₁ w₁ h1) (hsub u₂ w₂ h2) hc
  rw [Sym2.eq_iff] at hsym ⊢
  rcases hsym with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact Or.inl ⟨ι.injective hA, ι.injective hB⟩
  · exact Or.inr ⟨ι.injective hA, ι.injective hB⟩

theorem hasRainbow_of_le {n m t v : ℕ} {c : BalancedColoring n m t}
    {H' H : SimpleGraph (Fin v)} (hle : H' ≤ H) (hH : HasRainbow c H) :
    HasRainbow c H' :=
  hasRainbow_of_subgraphEmb (isSubgraphEmb_of_le hle) hH

/-- Monotonicity of `HasBalancedRainbowPropertyAt` under subgraph embeddings. -/
theorem hasBalancedRainbowPropertyAt_of_subgraphEmb {v' v m : ℕ}
    {H' : SimpleGraph (Fin v')} {H : SimpleGraph (Fin v)} {ι : Fin v' ↪ Fin v}
    (hsub : IsSubgraphEmb H' H ι) (hH : HasBalancedRainbowPropertyAt H m) :
    HasBalancedRainbowPropertyAt H' m := by
  rcases hH with ⟨t₀, ht₀⟩
  exact ⟨t₀, fun t ht c => hasRainbow_of_subgraphEmb hsub (ht₀ t ht c)⟩

theorem hasBalancedRainbowPropertyAt_of_le {v m : ℕ}
    {H' H : SimpleGraph (Fin v)} (hle : H' ≤ H) (hH : HasBalancedRainbowPropertyAt H m) :
    HasBalancedRainbowPropertyAt H' m :=
  hasBalancedRainbowPropertyAt_of_subgraphEmb (isSubgraphEmb_of_le hle) hH

/-- Subgraph embeddings cannot increase the edge count. -/
lemma card_edgeFinset_le_of_subgraphEmb {v' v : ℕ}
    (H' : SimpleGraph (Fin v')) [DecidableRel H'.Adj]
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    {ι : Fin v' ↪ Fin v} (hsub : IsSubgraphEmb H' H ι) :
    H'.edgeFinset.card ≤ H.edgeFinset.card := by
  refine Finset.card_le_card_of_injOn (Sym2.map ι) ?_ ?_
  · intro e he
    cases e using Sym2.ind with
    | _ u w =>
      exact SimpleGraph.mem_edgeFinset.mpr (hsub u w (SimpleGraph.mem_edgeFinset.mp he))
  · intro e₁ _ e₂ _ heq
    cases e₁ using Sym2.ind with
    | _ u₁ w₁ =>
      cases e₂ using Sym2.ind with
      | _ u₂ w₂ =>
        change s(ι u₁, ι w₁) = s(ι u₂, ι w₂) at heq
        rw [Sym2.eq_iff] at heq ⊢
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨ι.injective h1, ι.injective h2⟩
        · exact Or.inr ⟨ι.injective h1, ι.injective h2⟩

/-- Exact embedding-count projection inequality: `|emb(H)| ≤ n^(v - v') · |emb(H')|`. -/
lemma card_rainbowEmbeddings_le_of_subgraphEmb {n m t v' v : ℕ}
    (c : BalancedColoring n m t)
    (H' : SimpleGraph (Fin v')) [DecidableRel H'.Adj]
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    {ι : Fin v' ↪ Fin v} (hsub : IsSubgraphEmb H' H ι) :
    (rainbowEmbeddings c H).card ≤ n ^ (v - v') * (rainbowEmbeddings c H').card := by
  classical
  let img := (Finset.univ : Finset (Fin v')).image ι
  have himg_card : img.card = v' := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]
  let rem : Finset (Fin v) := Finset.univ \ img
  have hrem_card : rem.card = v - v' := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, himg_card]
  let φ : (Fin v → Fin n) → (rem → Fin n) × (Fin v' → Fin n) :=
    fun f => (fun x => f x.1, fun u => f (ι u))
  have hle : (rainbowEmbeddings c H).card ≤
      ((Finset.univ : Finset (rem → Fin n)) ×ˢ rainbowEmbeddings c H').card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro f hf
      rw [Finset.mem_coe, rainbowEmbeddings, Finset.mem_filter] at hf
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [rainbowEmbeddings, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hf.2.1.comp ι.injective, fun u₁ w₁ u₂ w₂ h1 h2 hc => ?_⟩
      have hsym := hf.2.2 (ι u₁) (ι w₁) (ι u₂) (ι w₂) (hsub u₁ w₁ h1) (hsub u₂ w₂ h2) hc
      rw [Sym2.eq_iff] at hsym ⊢
      rcases hsym with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact Or.inl ⟨ι.injective hA, ι.injective hB⟩
      · exact Or.inr ⟨ι.injective hA, ι.injective hB⟩
    · intro f₁ _ f₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext w
      by_cases hw : w ∈ img
      · rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
        exact congrFun h2 u
      · exact congrFun h1 ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
    hrem_card, Fintype.card_fin] at hle
  exact hle

/-- Monotonicity of `HasPositiveRainbowDensityAt` under subgraph embeddings. -/
theorem hasPositiveRainbowDensityAt_of_subgraphEmb {v' v m : ℕ}
    {H' : SimpleGraph (Fin v')} [DecidableRel H'.Adj]
    {H : SimpleGraph (Fin v)} [DecidableRel H.Adj]
    {ι : Fin v' ↪ Fin v} (hsub : IsSubgraphEmb H' H ι)
    (hH : HasPositiveRainbowDensityAt H m) :
    HasPositiveRainbowDensityAt H' m := by
  rcases hH with ⟨ε, hε, t₀, ht₀⟩
  have hv_le : v' ≤ v := by
    have := Fintype.card_le_of_injective ι ι.injective
    simpa using this
  refine ⟨ε, hε, t₀, fun t ht c => ?_⟩
  let n := m * t + 1
  have hlb : ε * (n : ℝ) ^ v ≤ ((rainbowEmbeddings c H).card : ℝ) := ht₀ t ht c
  have hub : ((rainbowEmbeddings c H).card : ℝ) ≤
      (n : ℝ) ^ (v - v') * ((rainbowEmbeddings c H').card : ℝ) := by
    exact_mod_cast card_rainbowEmbeddings_le_of_subgraphEmb c H' H hsub
  have hpow : (n : ℝ) ^ v = (n : ℝ) ^ (v - v') * (n : ℝ) ^ v' := by
    rw [← pow_add]; congr 1; omega
  have hpos : (0 : ℝ) < (n : ℝ) ^ (v - v') := by positivity
  have hcomb : (n : ℝ) ^ (v - v') * (ε * (n : ℝ) ^ v') ≤
      (n : ℝ) ^ (v - v') * ((rainbowEmbeddings c H').card : ℝ) := by
    calc _ = ε * ((n : ℝ) ^ (v - v') * (n : ℝ) ^ v') := by ring
      _ = ε * (n : ℝ) ^ v := by rw [← hpow]
      _ ≤ ((rainbowEmbeddings c H).card : ℝ) := hlb
      _ ≤ _ := hub
  exact le_of_mul_le_mul_left hcomb hpos

theorem hasPositiveRainbowDensityAt_of_le {v m : ℕ}
    {H' H : SimpleGraph (Fin v)} [DecidableRel H'.Adj] [DecidableRel H.Adj]
    (hle : H' ≤ H) (hH : HasPositiveRainbowDensityAt H m) :
    HasPositiveRainbowDensityAt H' m :=
  hasPositiveRainbowDensityAt_of_subgraphEmb (isSubgraphEmb_of_le hle) hH

/-- Direct `FormalConjectures` `Copy`/`FCIsRainbow` bridge for subgraph monotonicity. -/
theorem fc_hasRainbow_of_subgraphEmb {n m t v' v : ℕ}
    (hm : 0 < m) (hn : n = m * t + 1)
    {H' : SimpleGraph (Fin v')} {H : SimpleGraph (Fin v)} {ι : Fin v' ↪ Fin v}
    (hsub : IsSubgraphEmb H' H ι)
    (C : TopEdgeLabeling (Fin n) (Fin m)) (hbal : FCIsBalanced C)
    (hH : ∃ f : H.Copy ⊤, FCIsRainbow f.toHom C) :
    ∃ f : H'.Copy ⊤, FCIsRainbow f.toHom C :=
  (hasRainbow_iff_fc_copy hm hn C hbal H').mp
    (hasRainbow_of_subgraphEmb hsub ((hasRainbow_iff_fc_copy hm hn C hbal H).mpr hH))

/-! ### Section 2: Universal MAD (Maximum Average Degree) Slack Lower Bound -/

/-- **Universal MAD Slack Lower Bound (ALL simple graphs `H`, ZERO 2-percolation, ZERO min-degree!):**
If `H` contains ANY subgraph `H'` on `v' ≥ 2` vertices with `1 ≤ e(H') ≤ m` and
`10 * m * v' * ln(2v') ≤ e(H')²`, then for every `t₀` there exist `t ≥ t₀` and a
balanced `m`-coloring of `K_{mt+1}` containing NO rainbow `H`. -/
theorem not_hasBalancedRainbowPropertyAt_universal_mad_lb {v' v m : ℕ}
    (hv' : 2 ≤ v')
    (H' : SimpleGraph (Fin v')) [DecidableRel H'.Adj]
    (H : SimpleGraph (Fin v))
    {ι : Fin v' ↪ Fin v} (hsub : IsSubgraphEmb H' H ι)
    (he : 1 ≤ H'.edgeFinset.card) (hem : H'.edgeFinset.card ≤ m)
    (hslack : 10 * (m : ℝ) * (v' : ℝ) * Real.log (2 * v' : ℝ) ≤ (H'.edgeFinset.card : ℝ) ^ 2) :
    ∀ t₀ : ℕ, ∃ t : ℕ, t₀ ≤ t ∧ ∃ c : BalancedColoring (m * t + 1) m t, ¬ HasRainbow c H := by
  intro t₀
  rcases not_hasBalancedRainbowPropertyAt_universal_slack_lb hv' H' he hem hslack t₀ with
    ⟨t, ht, c, hno'⟩
  exact ⟨t, ht, c, fun hH => hno' (hasRainbow_of_subgraphEmb hsub hH)⟩

/-- Corollary: `¬ HasBalancedRainbowPropertyAt H m` under the MAD slack hypothesis. -/
theorem not_propAt_of_universal_mad_lb {v' v m : ℕ}
    (hv' : 2 ≤ v')
    (H' : SimpleGraph (Fin v')) [DecidableRel H'.Adj]
    (H : SimpleGraph (Fin v))
    {ι : Fin v' ↪ Fin v} (hsub : IsSubgraphEmb H' H ι)
    (he : 1 ≤ H'.edgeFinset.card) (hem : H'.edgeFinset.card ≤ m)
    (hslack : 10 * (m : ℝ) * (v' : ℝ) * Real.log (2 * v' : ℝ) ≤ (H'.edgeFinset.card : ℝ) ^ 2) :
    ¬ HasBalancedRainbowPropertyAt H m := by
  rintro ⟨t₀, ht₀⟩
  rcases not_hasBalancedRainbowPropertyAt_universal_mad_lb hv' H' H hsub he hem hslack t₀ with
    ⟨t, ht, c, hno⟩
  exact hno (ht₀ t ht c)

/-- Induced subgraph on a vertex subset `S : Finset (Fin v)`, indexed by `Fin S.card`. -/
noncomputable def inducedSubgraphFin {v : ℕ} (H : SimpleGraph (Fin v))
    (S : Finset (Fin v)) : SimpleGraph (Fin S.card) where
  Adj i j := H.Adj (S.equivFin.symm i).1 (S.equivFin.symm j).1
  symm := ⟨fun _ _ h => H.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h⟩

noncomputable def inducedSubgraphFinEmb {v : ℕ} (S : Finset (Fin v)) : Fin S.card ↪ Fin v :=
  ⟨fun i => (S.equivFin.symm i).1, fun _ _ h => S.equivFin.symm.injective (Subtype.ext h)⟩

lemma isSubgraphEmb_inducedSubgraphFin {v : ℕ} (H : SimpleGraph (Fin v)) (S : Finset (Fin v)) :
    IsSubgraphEmb (inducedSubgraphFin H S) H (inducedSubgraphFinEmb S) :=
  fun _ _ h => h

/-- **Vertex-Subset MAD Slack Lower Bound:** For any vertex subset `S` of `H` with `|S| ≥ 2`,
the induced subgraph `H[S]` immediately yields a lower bound on `m₀(H)`. -/
theorem not_hasBalancedRainbowPropertyAt_of_induced_subset_mad {v m : ℕ}
    (H : SimpleGraph (Fin v)) (S : Finset (Fin v))
    [DecidableRel (inducedSubgraphFin H S).Adj]
    (hS : 2 ≤ S.card)
    (he : 1 ≤ (inducedSubgraphFin H S).edgeFinset.card)
    (hem : (inducedSubgraphFin H S).edgeFinset.card ≤ m)
    (hslack : 10 * (m : ℝ) * (S.card : ℝ) * Real.log (2 * S.card : ℝ) ≤
      ((inducedSubgraphFin H S).edgeFinset.card : ℝ) ^ 2) :
    ∀ t₀ : ℕ, ∃ t : ℕ, t₀ ≤ t ∧ ∃ c : BalancedColoring (m * t + 1) m t, ¬ HasRainbow c H :=
  not_hasBalancedRainbowPropertyAt_universal_mad_lb hS (inducedSubgraphFin H S) H
    (isSubgraphEmb_inducedSubgraphFin H S) he hem hslack

/-- **Zero-Slack Dense-Subgraph Disproof:** Any graph `H` containing a subgraph `H'` with
`10 * e(H) * v(H') * ln(2v(H')) ≤ e(H')²` fails `HasBalancedRainbowProperty H`! -/
theorem not_hasBalancedRainbowProperty_of_dense_subgraph {v' v : ℕ}
    (hv' : 2 ≤ v')
    (H' : SimpleGraph (Fin v')) [DecidableRel H'.Adj]
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    {ι : Fin v' ↪ Fin v} (hsub : IsSubgraphEmb H' H ι)
    (he : 1 ≤ H'.edgeFinset.card)
    (hslack : 10 * (H.edgeFinset.card : ℝ) * (v' : ℝ) * Real.log (2 * v' : ℝ) ≤
      (H'.edgeFinset.card : ℝ) ^ 2) :
    ¬ HasBalancedRainbowProperty H := by
  rintro ⟨t₀, ht₀⟩
  have hem : H'.edgeFinset.card ≤ H.edgeFinset.card := card_edgeFinset_le_of_subgraphEmb H' H hsub
  rcases not_hasBalancedRainbowPropertyAt_universal_mad_lb hv' H' H hsub he hem hslack t₀ with
    ⟨t, ht, c, hno⟩
  exact hno (ht₀ t ht c)

/-- Direct `FormalConjectures` bridge: dense subgraph forces `¬ FCHasRainbowProperty H`. -/
theorem fc_not_hasRainbowProperty_of_dense_subgraph {v' v : ℕ}
    (hv' : 2 ≤ v')
    (H' : SimpleGraph (Fin v')) [DecidableRel H'.Adj]
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    {ι : Fin v' ↪ Fin v} (hsub : IsSubgraphEmb H' H ι)
    (he : 1 ≤ H'.edgeFinset.card)
    (hslack : 10 * (H.edgeFinset.card : ℝ) * (v' : ℝ) * Real.log (2 * v' : ℝ) ≤
      (H'.edgeFinset.card : ℝ) ^ 2) :
    ¬ FCHasRainbowProperty H := fun hfc =>
  not_hasBalancedRainbowProperty_of_dense_subgraph hv' H' H hsub he hslack
    ((hasBalancedRainbowProperty_iff_fc H
      (lt_of_lt_of_le (by omega) (card_edgeFinset_le_of_subgraphEmb H' H hsub))).mpr hfc)

/-! ### Section 3: Regime I ↔ II Transition Tight Examples (Core Dominance Over Sparse Tails) -/

/-- Attach a path `P_L` of `L` new edges (`L` new vertices) to vertex `0` of `H` (`hv : 1 ≤ v`). -/
def graphAttachPath {v : ℕ} (H : SimpleGraph (Fin v)) (hv : 1 ≤ v) (L : ℕ) :
    SimpleGraph (Fin (v + L)) where
  Adj a b :=
    (∃ (ha : a.val < v) (hb : b.val < v), H.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩) ∨
    (1 ≤ L ∧ ((a.val = 0 ∧ b.val = v) ∨ (a.val = v ∧ b.val = 0))) ∨
    (v ≤ a.val ∧ v ≤ b.val ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨ha, hb, hadj⟩ | ⟨hL, h | h⟩ | ⟨ha, hb, h | h⟩
    · exact Or.inl ⟨hb, ha, H.symm.symm _ _ hadj⟩
    · exact Or.inr (Or.inl ⟨hL, Or.inr h.symm⟩)
    · exact Or.inr (Or.inl ⟨hL, Or.inl h.symm⟩)
    · exact Or.inr (Or.inr ⟨hb, ha, Or.inr h⟩)
    · exact Or.inr (Or.inr ⟨hb, ha, Or.inl h⟩)⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨ha, _, hadj⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, _, h | h⟩
    · exact H.loopless.irrefl _ hadj
    · omega
    · omega
    · omega
    · omega⟩

instance instDecidableRelGraphAttachPath {v : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hv : 1 ≤ v) (L : ℕ) : DecidableRel (graphAttachPath H hv L).Adj :=
  fun _ _ => by unfold graphAttachPath; infer_instance

lemma isSubgraphEmb_graphAttachPath {v : ℕ} (H : SimpleGraph (Fin v)) (hv : 1 ≤ v) (L : ℕ) :
    IsSubgraphEmb H (graphAttachPath H hv L) (Fin.castLEEmb (Nat.le_add_right v L)) :=
  fun u w h => Or.inl ⟨u.isLt, w.isLt, h⟩

lemma card_edges_graphAttachPath {v : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hv : 1 ≤ v) (L : ℕ) :
    (graphAttachPath H hv L).edgeFinset.card = H.edgeFinset.card + L := by
  let embL : Fin v ↪ Fin (v + L) := Fin.castLEEmb (Nat.le_add_right v L)
  let oldE : Finset (Sym2 (Fin (v + L))) := H.edgeFinset.image (Sym2.map embL)
  let edgeOf (i : Fin L) : Sym2 (Fin (v + L)) :=
    if i.val = 0 then s(⟨0, by omega⟩, ⟨v, by have := i.isLt; omega⟩)
    else s(⟨v + i.val - 1, by omega⟩, ⟨v + i.val, by omega⟩)
  let pathE : Finset (Sym2 (Fin (v + L))) := (Finset.univ : Finset (Fin L)).image edgeOf
  have hpart : (graphAttachPath H hv L).edgeFinset = oldE ∪ pathE := by
    refine Finset.ext fun e => Sym2.ind (fun a b => ?_) e
    simp only [SimpleGraph.mem_edgeFinset, mem_union, oldE, pathE, mem_image, mem_univ, true_and]
    rw [SimpleGraph.mem_edgeSet]
    change (graphAttachPath H hv L).Adj a b ↔
      (∃ e' ∈ H.edgeSet, Sym2.map embL e' = s(a, b)) ∨ (∃ i : Fin L, edgeOf i = s(a, b))
    constructor
    · intro hadj
      rcases hadj with ⟨ha, hb, hH⟩ | ⟨hL, ⟨ha0, hbv⟩ | ⟨hav, hb0⟩⟩ | ⟨ha, hb, h | h⟩
      · left; exact ⟨s(⟨a.val, ha⟩, ⟨b.val, hb⟩), hH, rfl⟩
      · right; refine ⟨⟨0, hL⟩, ?_⟩
        simp only [edgeOf, ↓reduceIte, Sym2.eq_iff]; left
        exact ⟨Fin.ext ha0.symm, Fin.ext hbv.symm⟩
      · right; refine ⟨⟨0, hL⟩, ?_⟩
        simp only [edgeOf, ↓reduceIte, Sym2.eq_iff]; right
        exact ⟨Fin.ext hb0.symm, Fin.ext hav.symm⟩
      · right; have hb_lt := b.isLt
        refine ⟨⟨b.val - v, by omega⟩, ?_⟩
        have hne0 : b.val - v ≠ 0 := by omega
        simp only [edgeOf, hne0, ↓reduceIte, Sym2.eq_iff]; left
        exact ⟨Fin.ext (show v + (b.val - v) - 1 = a.val by omega),
               Fin.ext (show v + (b.val - v) = b.val by omega)⟩
      · right; have ha_lt := a.isLt
        refine ⟨⟨a.val - v, by omega⟩, ?_⟩
        have hne0 : a.val - v ≠ 0 := by omega
        simp only [edgeOf, hne0, ↓reduceIte, Sym2.eq_iff]; right
        exact ⟨Fin.ext (show v + (a.val - v) - 1 = b.val by omega),
               Fin.ext (show v + (a.val - v) = a.val by omega)⟩
    · rintro (⟨e', he', heq⟩ | ⟨i, heq⟩)
      · refine Sym2.ind (fun u w he' heq => ?_) e' he' heq
        change s(embL u, embL w) = s(a, b) at heq
        rw [Sym2.eq_iff] at heq
        have hu := u.isLt; have hw := w.isLt
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hau : a.val = u.val := (congrArg Fin.val h1).symm
          have hbw : b.val = w.val := (congrArg Fin.val h2).symm
          have hau_lt : a.val < v := by rw [hau]; exact hu
          have hbw_lt : b.val < v := by rw [hbw]; exact hw
          left; refine ⟨hau_lt, hbw_lt, ?_⟩
          rw [show (⟨a.val, hau_lt⟩ : Fin v) = u from Fin.ext hau,
              show (⟨b.val, hbw_lt⟩ : Fin v) = w from Fin.ext hbw]
          exact he'
        · have haw : a.val = w.val := (congrArg Fin.val h2).symm
          have hbu : b.val = u.val := (congrArg Fin.val h1).symm
          have haw_lt : a.val < v := by rw [haw]; exact hw
          have hbu_lt : b.val < v := by rw [hbu]; exact hu
          left; refine ⟨haw_lt, hbu_lt, ?_⟩
          rw [show (⟨a.val, haw_lt⟩ : Fin v) = w from Fin.ext haw,
              show (⟨b.val, hbu_lt⟩ : Fin v) = u from Fin.ext hbu]
          exact H.symm.symm _ _ he'
      · by_cases hi : i.val = 0
        · simp only [edgeOf, hi, ↓reduceIte, Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨by have := i.isLt; omega,
              Or.inl ⟨(congrArg Fin.val h1).symm, (congrArg Fin.val h2).symm⟩⟩)
          · exact Or.inr (Or.inl ⟨by have := i.isLt; omega,
              Or.inr ⟨(congrArg Fin.val h2).symm, (congrArg Fin.val h1).symm⟩⟩)
        · simp only [edgeOf, hi, ↓reduceIte, Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have ha : a.val = v + i.val - 1 := (congrArg Fin.val h1).symm
            have hb : b.val = v + i.val := (congrArg Fin.val h2).symm
            exact Or.inr (Or.inr ⟨by rw [ha]; omega, by rw [hb]; omega, Or.inl (by rw [ha, hb]; omega)⟩)
          · have ha : a.val = v + i.val := (congrArg Fin.val h2).symm
            have hb : b.val = v + i.val - 1 := (congrArg Fin.val h1).symm
            exact Or.inr (Or.inr ⟨by rw [ha]; omega, by rw [hb]; omega, Or.inr (by rw [ha, hb]; omega)⟩)
  have hdisj : Disjoint oldE pathE := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨e', _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨i, _, hi_eq⟩
    refine Sym2.ind (fun u w hi_eq => ?_) e' hi_eq
    have hu := u.isLt; have hw := w.isLt
    change edgeOf i = s(embL u, embL w) at hi_eq
    have hi_eq := hi_eq.symm
    by_cases hi0 : i.val = 0
    · rw [show edgeOf i = s(⟨0, by omega⟩, ⟨v, by have := i.isLt; omega⟩) from if_pos hi0,
          Sym2.eq_iff] at hi_eq
      rcases hi_eq with ⟨_, h⟩ | ⟨h, _⟩
      · have : w.val = v := congrArg Fin.val h; omega
      · have : u.val = v := congrArg Fin.val h; omega
    · rw [show edgeOf i = s(⟨v + i.val - 1, by omega⟩, ⟨v + i.val, by omega⟩) from if_neg hi0,
          Sym2.eq_iff] at hi_eq
      rcases hi_eq with ⟨_, h⟩ | ⟨h, _⟩
      · have : w.val = v + i.val := congrArg Fin.val h; omega
      · have : u.val = v + i.val := congrArg Fin.val h; omega
  have hold_card : oldE.card = H.edgeFinset.card :=
    Finset.card_image_of_injective _ (fun e₁ e₂ h =>
      Sym2.ind (fun u₁ w₁ => Sym2.ind (fun u₂ w₂ h => by
        change s(embL u₁, embL w₁) = s(embL u₂, embL w₂) at h
        rw [Sym2.eq_iff] at h ⊢
        rcases h with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨embL.injective a, embL.injective b⟩
        · exact Or.inr ⟨embL.injective a, embL.injective b⟩) e₂) e₁ h)
  have hpath_card : pathE.card = L := by
    rw [Finset.card_image_of_injective _ (fun i j hij => by
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · exact Fin.ext (hi.trans hj.symm)
      · simp only [edgeOf, hi, hj, ↓reduceIte, Sym2.eq_iff] at hij
        rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
        · have : (0 : ℕ) = v + j.val - 1 := congrArg Fin.val h1; omega
        · have : (0 : ℕ) = v + j.val := congrArg Fin.val h1; omega
      · simp only [edgeOf, hi, hj, ↓reduceIte, Sym2.eq_iff] at hij
        rcases hij with ⟨h1, _⟩ | ⟨_, h2⟩
        · have hval : v + i.val - 1 = 0 := congrArg Fin.val h1; omega
        · have hval : v + i.val = 0 := congrArg Fin.val h2; omega
      · simp only [edgeOf, hi, hj, ↓reduceIte, Sym2.eq_iff] at hij
        rcases hij with ⟨_, h2⟩ | ⟨h1, h2⟩
        · have : v + i.val = v + j.val := congrArg Fin.val h2; exact Fin.ext (by omega)
        · have : v + i.val - 1 = v + j.val := congrArg Fin.val h1
          have : v + i.val = v + j.val - 1 := congrArg Fin.val h2
          exact Fin.ext (by omega))]
    simp
  rw [hpart, Finset.card_union_of_disjoint hdisj, hold_card, hpath_card]

/-- Disjoint union `H₁ ⊔ H₂` on `Fin (v₁ + v₂)`. -/
def graphDisjointUnion {v₁ v₂ : ℕ} (H₁ : SimpleGraph (Fin v₁)) (H₂ : SimpleGraph (Fin v₂)) :
    SimpleGraph (Fin (v₁ + v₂)) where
  Adj a b :=
    (∃ (ha : a.val < v₁) (hb : b.val < v₁), H₁.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩) ∨
    (∃ (ha : v₁ ≤ a.val) (hb : v₁ ≤ b.val), H₂.Adj ⟨a.val - v₁, by omega⟩ ⟨b.val - v₁, by omega⟩)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨ha, hb, hadj⟩ | ⟨ha, hb, hadj⟩
    · exact Or.inl ⟨hb, ha, H₁.symm.symm _ _ hadj⟩
    · exact Or.inr ⟨hb, ha, H₂.symm.symm _ _ hadj⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, _, hadj⟩ | ⟨_, _, hadj⟩
    · exact H₁.loopless.irrefl _ hadj
    · exact H₂.loopless.irrefl _ hadj⟩

instance instDecidableRelGraphDisjointUnion {v₁ v₂ : ℕ}
    (H₁ : SimpleGraph (Fin v₁)) [DecidableRel H₁.Adj]
    (H₂ : SimpleGraph (Fin v₂)) [DecidableRel H₂.Adj] :
    DecidableRel (graphDisjointUnion H₁ H₂).Adj :=
  fun _ _ => by unfold graphDisjointUnion; infer_instance

lemma isSubgraphEmb_disjointUnion_left {v₁ v₂ : ℕ}
    (H₁ : SimpleGraph (Fin v₁)) (H₂ : SimpleGraph (Fin v₂)) :
    IsSubgraphEmb H₁ (graphDisjointUnion H₁ H₂) (Fin.castLEEmb (Nat.le_add_right v₁ v₂)) :=
  fun u w h => Or.inl ⟨u.isLt, w.isLt, h⟩

/-- Disjoint union of `r` triangles `r K_3` on `Fin (3 * r)`. -/
def graphDisjointK3 (r : ℕ) : SimpleGraph (Fin (3 * r)) where
  Adj a b := a ≠ b ∧ a.val / 3 = b.val / 3
  symm := ⟨fun _ _ ⟨hne, heq⟩ => ⟨hne.symm, heq.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelGraphDisjointK3 (r : ℕ) : DecidableRel (graphDisjointK3 r).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

lemma card_edges_graphDisjointK3 (r : ℕ) : (graphDisjointK3 r).edgeFinset.card = 3 * r := by
  have hdeg : ∀ u : Fin (3 * r), (graphDisjointK3 r).degree u = 2 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hq : u.val / 3 < r := by omega
    have hset : (graphDisjointK3 r).neighborFinset u =
        ({⟨3 * (u.val / 3), by omega⟩, ⟨3 * (u.val / 3) + 1, by omega⟩,
          ⟨3 * (u.val / 3) + 2, by omega⟩} : Finset (Fin (3 * r))).erase u := by
      ext w; rw [SimpleGraph.mem_neighborFinset]
      simp only [graphDisjointK3, mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hne, heq⟩; refine ⟨hne.symm, ?_⟩
        by_cases h0 : w.val = 3 * (u.val / 3)
        · exact Or.inl (Fin.ext h0)
        · by_cases h1 : w.val = 3 * (u.val / 3) + 1
          · exact Or.inr (Or.inl (Fin.ext h1))
          · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))
      · rintro ⟨hne, h | h | h⟩ <;>
          (refine ⟨hne.symm, ?_⟩; have := congrArg Fin.val h; dsimp at this; omega)
    have hu_in : u ∈ ({⟨3 * (u.val / 3), by omega⟩, ⟨3 * (u.val / 3) + 1, by omega⟩,
        ⟨3 * (u.val / 3) + 2, by omega⟩} : Finset (Fin (3 * r))) := by
      simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega
    have hc3 : ({⟨3 * (u.val / 3), by omega⟩, ⟨3 * (u.val / 3) + 1, by omega⟩,
        ⟨3 * (u.val / 3) + 2, by omega⟩} : Finset (Fin (3 * r))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega),
          Finset.card_insert_of_notMem (by simp only [mem_singleton, Fin.ext_iff]; omega),
          Finset.card_singleton]
    rw [hset, Finset.card_erase_of_mem hu_in, hc3]
  have hhand := (graphDisjointK3 r).sum_degrees_eq_twice_card_edges
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hhand
  omega

/-- **Regime I ↔ II Core Dominance (`K_k + P_L`):** Even after attaching an arbitrarily long
path `P_L` (driving global average degree `< 3`), `K_k + P_L` fails at every `m` with
`40 * m * ln(2k) ≤ k * (k - 1)²`! -/
theorem not_hasBalancedRainbowPropertyAt_clique_plus_path {k L m : ℕ}
    (hk : 2 ≤ k) (hm : k * (k - 1) / 2 ≤ m)
    (hslack : 40 * (m : ℝ) * Real.log (2 * k : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) ^ 2) :
    ∀ t₀ : ℕ, ∃ t : ℕ, t₀ ≤ t ∧
      ∃ c : BalancedColoring (m * t + 1) m t,
        ¬ HasRainbow c (graphAttachPath (⊤ : SimpleGraph (Fin k)) (by omega) L) := by
  intro t₀
  rcases not_hasBalancedRainbowPropertyAt_clique_cube_div_log hk hm hslack t₀ with
    ⟨t, ht, c, hno⟩
  exact ⟨t, ht, c, fun h => hno (hasRainbow_of_subgraphEmb
    (isSubgraphEmb_graphAttachPath (⊤ : SimpleGraph (Fin k)) (by omega) L) h)⟩

private lemma card_top_edgeFinset_local (k : ℕ) :
    (⊤ : SimpleGraph (Fin k)).edgeFinset.card = k * (k - 1) / 2 := by
  have hd : ∀ u : Fin k, (⊤ : SimpleGraph (Fin k)).degree u = k - 1 := fun u => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : (⊤ : SimpleGraph (Fin k)).neighborFinset u = Finset.univ.erase u := by
      ext w; simp [ne_comm]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hh := (⊤ : SimpleGraph (Fin k)).sum_degrees_eq_twice_card_edges
  simp_rw [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hh; omega

theorem fc_not_hasRainbowProperty_clique_plus_path {k L : ℕ}
    (hk : 2 ≤ k)
    (hslack : 40 * ((k * (k - 1) / 2 + L : ℕ) : ℝ) * Real.log (2 * k : ℝ) ≤
      (k : ℝ) * ((k : ℝ) - 1) ^ 2) :
    ¬ FCHasRainbowProperty (graphAttachPath (⊤ : SimpleGraph (Fin k)) (by omega) L) := by
  intro hfc
  have he_eq : (graphAttachPath (⊤ : SimpleGraph (Fin k)) (by omega) L).edgeFinset.card =
      k * (k - 1) / 2 + L := by
    rw [card_edges_graphAttachPath, card_top_edgeFinset_local]
  have he_pos : 0 < (graphAttachPath (⊤ : SimpleGraph (Fin k)) (by omega) L).edgeFinset.card := by
    rw [he_eq]; have := Nat.mul_le_mul hk (show 1 ≤ k - 1 by omega); omega
  rcases (hasBalancedRainbowProperty_iff_fc _ he_pos).mpr hfc with ⟨t₀, ht₀⟩
  rcases not_hasBalancedRainbowPropertyAt_clique_plus_path (L := L) hk (by omega) hslack t₀ with
    ⟨t, ht, c, hno⟩
  exact hno (by
    have h := ht₀ t ht (he_eq.symm ▸ c)
    have hgen : ∀ {m1 m2 : ℕ} (hm : m1 = m2) (c' : BalancedColoring (m1 * t + 1) m1 t),
        HasRainbow (hm ▸ c') (graphAttachPath (⊤ : SimpleGraph (Fin k)) (by omega) L) →
        HasRainbow c' (graphAttachPath (⊤ : SimpleGraph (Fin k)) (by omega) L) := by
      intro m1 m2 hm c' hr; subst hm; exact hr
    exact hgen he_eq.symm c h)

/-- **Regime I ↔ II Core Dominance (`K_{a,a} + P_L`):** Attaching any path `P_L` to `K_{a,a}`
preserves the `Ω(a³ / ln a)` lower bound! -/
theorem not_hasBalancedRainbowPropertyAt_biclique_plus_path {a L m : ℕ}
    (ha : 1 ≤ a) (hm : a ^ 2 ≤ m)
    (hslack : 20 * (m : ℝ) * Real.log (4 * a : ℝ) ≤ (a : ℝ) ^ 3) :
    ∀ t₀ : ℕ, ∃ t : ℕ, t₀ ≤ t ∧
      ∃ c : BalancedColoring (m * t + 1) m t,
        ¬ HasRainbow c (graphAttachPath (balancedBiclique a) (by omega) L) := by
  intro t₀
  rcases not_hasBalancedRainbowPropertyAt_biclique_cube_div_log ha hm hslack t₀ with
    ⟨t, ht, c, hno⟩
  exact ⟨t, ht, c, fun h => hno (hasRainbow_of_subgraphEmb
    (isSubgraphEmb_graphAttachPath (balancedBiclique a) (by omega) L) h)⟩

theorem fc_not_hasRainbowProperty_biclique_plus_path {a L : ℕ}
    (ha : 1 ≤ a)
    (hslack : 20 * ((a ^ 2 + L : ℕ) : ℝ) * Real.log (4 * a : ℝ) ≤ (a : ℝ) ^ 3) :
    ¬ FCHasRainbowProperty (graphAttachPath (balancedBiclique a) (by omega) L) := by
  intro hfc
  have he_eq : (graphAttachPath (balancedBiclique a) (by omega) L).edgeFinset.card = a ^ 2 + L := by
    rw [card_edges_graphAttachPath, card_balancedBiclique_edgeFinset]
  have he_pos : 0 < (graphAttachPath (balancedBiclique a) (by omega) L).edgeFinset.card := by
    rw [he_eq]; have := Nat.one_le_pow 2 a (by omega); omega
  rcases (hasBalancedRainbowProperty_iff_fc _ he_pos).mpr hfc with ⟨t₀, ht₀⟩
  rcases not_hasBalancedRainbowPropertyAt_biclique_plus_path (L := L) ha (by omega) hslack t₀ with
    ⟨t, ht, c, hno⟩
  exact hno (by
    have h := ht₀ t ht (he_eq.symm ▸ c)
    have hgen : ∀ {m1 m2 : ℕ} (hm : m1 = m2) (c' : BalancedColoring (m1 * t + 1) m1 t),
        HasRainbow (hm ▸ c') (graphAttachPath (balancedBiclique a) (by omega) L) →
        HasRainbow c' (graphAttachPath (balancedBiclique a) (by omega) L) := by
      intro m1 m2 hm c' hr; subst hm; exact hr
    exact hgen he_eq.symm c h)

/-- **Regime I ↔ II Core Dominance (`K_k ⊔ r K_3`):** Disjointly adjoining any number of
triangles `r K_3` preserves the `Ω(k³ / ln k)` core lower bound! -/
theorem not_hasBalancedRainbowPropertyAt_clique_disj_rK3 {k r m : ℕ}
    (hk : 2 ≤ k) (hm : k * (k - 1) / 2 ≤ m)
    (hslack : 40 * (m : ℝ) * Real.log (2 * k : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) ^ 2) :
    ∀ t₀ : ℕ, ∃ t : ℕ, t₀ ≤ t ∧
      ∃ c : BalancedColoring (m * t + 1) m t,
        ¬ HasRainbow c (graphDisjointUnion (⊤ : SimpleGraph (Fin k)) (graphDisjointK3 r)) := by
  intro t₀
  rcases not_hasBalancedRainbowPropertyAt_clique_cube_div_log hk hm hslack t₀ with
    ⟨t, ht, c, hno⟩
  exact ⟨t, ht, c, fun h => hno (hasRainbow_of_subgraphEmb
    (isSubgraphEmb_disjointUnion_left (⊤ : SimpleGraph (Fin k)) (graphDisjointK3 r)) h)⟩

theorem fc_not_hasRainbowProperty_clique_disj_rK3 {k r : ℕ}
    (hk : 2 ≤ k)
    (hslack : 40 * ((k * (k - 1) / 2 + 3 * r : ℕ) : ℝ) * Real.log (2 * k : ℝ) ≤
      (k : ℝ) * ((k : ℝ) - 1) ^ 2) :
    ¬ FCHasRainbowProperty (graphDisjointUnion (⊤ : SimpleGraph (Fin k)) (graphDisjointK3 r)) := by
  have he_le : (graphDisjointUnion (⊤ : SimpleGraph (Fin k)) (graphDisjointK3 r)).edgeFinset.card ≤
      k * (k - 1) / 2 + 3 * r := by
    let eL : Finset (Sym2 (Fin (k + 3 * r))) :=
      (⊤ : SimpleGraph (Fin k)).edgeFinset.image (Sym2.map (Fin.castLEEmb (Nat.le_add_right k (3 * r))))
    let embR : Fin (3 * r) ↪ Fin (k + 3 * r) :=
      ⟨fun i => ⟨k + i.val, by omega⟩,
       fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    let eR : Finset (Sym2 (Fin (k + 3 * r))) :=
      (graphDisjointK3 r).edgeFinset.image (Sym2.map embR)
    have hsub : (graphDisjointUnion (⊤ : SimpleGraph (Fin k)) (graphDisjointK3 r)).edgeFinset ⊆
        eL ∪ eR := by
      intro e he; refine Sym2.ind (fun a b he => ?_) e he
      have hadj : (graphDisjointUnion (⊤ : SimpleGraph (Fin k)) (graphDisjointK3 r)).Adj a b :=
        SimpleGraph.mem_edgeFinset.mp he
      rcases hadj with ⟨ha, hb, h⟩ | ⟨ha, hb, h⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨s(⟨a.val, ha⟩, ⟨b.val, hb⟩), SimpleGraph.mem_edgeFinset.mpr h, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨s(⟨a.val - k, by omega⟩, ⟨b.val - k, by omega⟩), SimpleGraph.mem_edgeFinset.mpr h, by
            change s(embR ⟨a.val - k, _⟩, embR ⟨b.val - k, _⟩) = s(a, b)
            rw [Sym2.eq_iff]; left
            exact ⟨Fin.ext (show k + (a.val - k) = a.val by omega),
                   Fin.ext (show k + (b.val - k) = b.val by omega)⟩⟩)
    calc _ ≤ (eL ∪ eR).card := Finset.card_le_card hsub
      _ ≤ eL.card + eR.card := Finset.card_union_le _ _
      _ ≤ (⊤ : SimpleGraph (Fin k)).edgeFinset.card + (graphDisjointK3 r).edgeFinset.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = k * (k - 1) / 2 + 3 * r := by rw [card_top_edgeFinset_local, card_edges_graphDisjointK3]
  have he_ge : k * (k - 1) / 2 ≤
      (graphDisjointUnion (⊤ : SimpleGraph (Fin k)) (graphDisjointK3 r)).edgeFinset.card := by
    rw [← card_top_edgeFinset_local k]
    exact card_edgeFinset_le_of_subgraphEmb _ _ (isSubgraphEmb_disjointUnion_left _ _)
  have he_pos : 0 < (graphDisjointUnion (⊤ : SimpleGraph (Fin k)) (graphDisjointK3 r)).edgeFinset.card := by
    have := Nat.mul_le_mul hk (show 1 ≤ k - 1 by omega); omega
  intro hfc
  rcases (hasBalancedRainbowProperty_iff_fc _ he_pos).mpr hfc with ⟨t₀, ht₀⟩
  have hle_r : ((graphDisjointUnion (⊤ : SimpleGraph (Fin k)) (graphDisjointK3 r)).edgeFinset.card : ℝ) ≤
      ((k * (k - 1) / 2 + 3 * r : ℕ) : ℝ) := by exact_mod_cast he_le
  have hlog_nn : 0 ≤ Real.log (2 * k : ℝ) := Real.log_nonneg (by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith)
  have hslack' : 40 * ((graphDisjointUnion (⊤ : SimpleGraph (Fin k)) (graphDisjointK3 r)).edgeFinset.card : ℝ) *
      Real.log (2 * k : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) ^ 2 := by nlinarith
  rcases not_hasBalancedRainbowPropertyAt_clique_disj_rK3 (r := r) hk he_ge hslack' t₀ with
    ⟨t, ht, c, hno⟩
  exact hno (ht₀ t ht c)

/-! ### Section 4: Non-Overlapping `m₀ < m₀⁺` Separations (ZERO `C_{2^d - 2}` Overlap!) -/

/-- Any graph containing `Bowtie` has zero positive rainbow density at ALL `m ∈ {6, 7, 8}`. -/
theorem not_hasPositiveRainbowDensityAt_of_contains_Bowtie_m678 {v m : ℕ}
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] {ι : Fin 5 ↪ Fin v}
    (hsub : IsSubgraphEmb graphBowtie H ι) (hm : m = 6 ∨ m = 7 ∨ m = 8) :
    ¬ HasPositiveRainbowDensityAt H m := fun h => by
  have h' := hasPositiveRainbowDensityAt_of_subgraphEmb hsub h
  rcases hm with rfl | rfl | rfl
  · exact bowtie_zero_density_m6_m7_m8.1 h'
  · exact bowtie_zero_density_m6_m7_m8.2.1 h'
  · exact bowtie_zero_density_m6_m7_m8.2.2 h'

/-- Any graph containing `2K_3` has zero positive rainbow density at ALL `m ∈ {6, 7, 8}`. -/
theorem not_hasPositiveRainbowDensityAt_of_contains_2K3_m678 {v m : ℕ}
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] {ι : Fin 6 ↪ Fin v}
    (hsub : IsSubgraphEmb graph2K3 H ι) (hm : m = 6 ∨ m = 7 ∨ m = 8) :
    ¬ HasPositiveRainbowDensityAt H m := fun h => by
  have h' := hasPositiveRainbowDensityAt_of_subgraphEmb hsub h
  rcases hm with rfl | rfl | rfl
  · exact twoK3_zero_density_m6_m7_m8.1 h'
  · exact twoK3_zero_density_m6_m7_m8.2.1 h'
  · exact twoK3_zero_density_m6_m7_m8.2.2 h'

/-- Any graph containing `Domino` has zero positive rainbow density at `m = 8`. -/
theorem not_hasPositiveRainbowDensityAt_of_contains_Domino_m8 {v : ℕ}
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] {ι : Fin 6 ↪ Fin v}
    (hsub : IsSubgraphEmb graphDomino H ι) :
    ¬ HasPositiveRainbowDensityAt H 8 :=
  fun h => not_hasPositiveRainbowDensityAt_Domino_m8 (hasPositiveRainbowDensityAt_of_subgraphEmb hsub h)

/-- Any graph containing `K_{2,4}` has zero positive rainbow density at `m = 9`. -/
theorem not_hasPositiveRainbowDensityAt_of_contains_K24_m9 {v : ℕ}
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] {ι : Fin 6 ↪ Fin v}
    (hsub : IsSubgraphEmb (graphK2r 4) H ι) :
    ¬ HasPositiveRainbowDensityAt H 9 :=
  fun h => not_hasPositiveRainbowDensityAt_K24_m9 (hasPositiveRainbowDensityAt_of_subgraphEmb hsub h)

/-- **Universal 2-Core Strict Separation (`Bowtie` Core, `e(H) ≤ 8`, `m₀ = 8 < 9 ≤ m₀⁺`):**
ANY graph `H` (`e(H) ≤ 8`) peeling down to an induced `Bowtie` fails at `m = 7`, succeeds for
all `m ≥ 8`, yet has ZERO positive rainbow density at `m = 8`. -/
theorem strict_m0_lt_m0plus_of_core_Bowtie {v : ℕ}
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (he : H.edgeFinset.card ≤ 8)
    {S : Finset (Fin v)} (hpeel : PeelsFrom H S Finset.univ)
    (e : Fin 5 ≃ S)
    (hadj : ∀ a b : Fin 5, graphBowtie.Adj a b ↔ H.Adj (e a).1 (e b).1) :
    ¬ HasBalancedRainbowPropertyAt H 7 ∧
    (∀ m : ℕ, 8 ≤ m → HasBalancedRainbowPropertyAt H m) ∧
    ¬ HasPositiveRainbowDensityAt H 8 := by
  let ι : Fin 5 ↪ Fin v := ⟨fun a => (e a).1, fun a b h => e.injective (Subtype.ext h)⟩
  have hsub : IsSubgraphEmb graphBowtie H ι := fun a b h => (hadj a b).mp h
  refine ⟨fun h => bowtie_strict_m0_lt_m0plus.1 (hasBalancedRainbowPropertyAt_of_subgraphEmb hsub h),
    fun m hm => ⟨max 1 (v - 1), fun t ht c => ?_⟩,
    not_hasPositiveRainbowDensityAt_of_contains_Bowtie_m678 H hsub (Or.inr (Or.inr rfl))⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have htv : v - 1 ≤ t := le_trans (le_max_right _ _) ht
  rcases hasRainbow_Bowtie_ge8 c rfl hm ht1 with ⟨f, hrain⟩
  have hOn : HasRainbowOn c H S := by
    refine ⟨fun x => if hx : x ∈ S then f (e.symm ⟨x, hx⟩) else ⟨0, by omega⟩, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe] at hx hy
      dsimp only at hxy; rw [dif_pos hx, dif_pos hy] at hxy
      exact congrArg Subtype.val (e.symm.injective (f.injective hxy))
    · intro u₁ w₁ u₂ w₂ hu₁ hw₁ hu₂ hw₂ ha₁ ha₂ hc
      dsimp only at hc; rw [dif_pos hu₁, dif_pos hw₁, dif_pos hu₂, dif_pos hw₂] at hc
      have h1 : graphBowtie.Adj (e.symm ⟨u₁, hu₁⟩) (e.symm ⟨w₁, hw₁⟩) :=
        (hadj _ _).mpr (by simpa using ha₁)
      have h2 : graphBowtie.Adj (e.symm ⟨u₂, hu₂⟩) (e.symm ⟨w₂, hw₂⟩) :=
        (hadj _ _).mpr (by simpa using ha₂)
      have hs := hrain h1 h2 hc
      rw [Sym2.eq_iff] at hs ⊢
      rcases hs with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact Or.inl ⟨congrArg Subtype.val (e.symm.injective hA), congrArg Subtype.val (e.symm.injective hB)⟩
      · exact Or.inr ⟨congrArg Subtype.val (e.symm.injective hA), congrArg Subtype.val (e.symm.injective hB)⟩
  exact hasRainbow_of_hasRainbowOn_univ
    (greedy_forest_extension c H rfl (he.trans hm) (by omega) htv hpeel hOn)

/-- **Universal 2-Core Strict Separation (`2K_3` Core, `e(H) ≤ 8`, `m₀ = 8 < 9 ≤ m₀⁺`):** -/
theorem strict_m0_lt_m0plus_of_core_2K3 {v : ℕ}
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (he : H.edgeFinset.card ≤ 8)
    {S : Finset (Fin v)} (hpeel : PeelsFrom H S Finset.univ)
    (e : Fin 6 ≃ S)
    (hadj : ∀ a b : Fin 6, graph2K3.Adj a b ↔ H.Adj (e a).1 (e b).1) :
    ¬ HasBalancedRainbowPropertyAt H 7 ∧
    (∀ m : ℕ, 8 ≤ m → HasBalancedRainbowPropertyAt H m) ∧
    ¬ HasPositiveRainbowDensityAt H 8 := by
  let ι : Fin 6 ↪ Fin v := ⟨fun a => (e a).1, fun a b h => e.injective (Subtype.ext h)⟩
  have hsub : IsSubgraphEmb graph2K3 H ι := fun a b h => (hadj a b).mp h
  refine ⟨fun h => twoK3_strict_m0_lt_m0plus.1 (hasBalancedRainbowPropertyAt_of_subgraphEmb hsub h),
    fun m hm => ⟨max (t0_2K3 m) (v - 1), fun t ht c => ?_⟩,
    not_hasPositiveRainbowDensityAt_of_contains_2K3_m678 H hsub (Or.inr (Or.inr rfl))⟩
  have ht1 : t0_2K3 m ≤ t := le_trans (le_max_left _ _) ht
  have htv : v - 1 ≤ t := le_trans (le_max_right _ _) ht
  rcases hasRainbow_2K3_ge8 c rfl hm ht1 with ⟨f, hrain⟩
  have hOn : HasRainbowOn c H S := by
    refine ⟨fun x => if hx : x ∈ S then f (e.symm ⟨x, hx⟩) else ⟨0, by omega⟩, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe] at hx hy
      dsimp only at hxy; rw [dif_pos hx, dif_pos hy] at hxy
      exact congrArg Subtype.val (e.symm.injective (f.injective hxy))
    · intro u₁ w₁ u₂ w₂ hu₁ hw₁ hu₂ hw₂ ha₁ ha₂ hc
      dsimp only at hc; rw [dif_pos hu₁, dif_pos hw₁, dif_pos hu₂, dif_pos hw₂] at hc
      have h1 : graph2K3.Adj (e.symm ⟨u₁, hu₁⟩) (e.symm ⟨w₁, hw₁⟩) :=
        (hadj _ _).mpr (by simpa using ha₁)
      have h2 : graph2K3.Adj (e.symm ⟨u₂, hu₂⟩) (e.symm ⟨w₂, hw₂⟩) :=
        (hadj _ _).mpr (by simpa using ha₂)
      have hs := hrain h1 h2 hc
      rw [Sym2.eq_iff] at hs ⊢
      rcases hs with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact Or.inl ⟨congrArg Subtype.val (e.symm.injective hA), congrArg Subtype.val (e.symm.injective hB)⟩
      · exact Or.inr ⟨congrArg Subtype.val (e.symm.injective hA), congrArg Subtype.val (e.symm.injective hB)⟩
  exact hasRainbow_of_hasRainbowOn_univ
    (greedy_forest_extension c H rfl (he.trans hm) (by omega) htv hpeel hOn)

/-- **Zero-Slack `e(H) = 8` Strict `m₀ < m₀⁺` Separation (`Bowtie` Core + `FormalConjectures`):** -/
theorem strict_zero_slack_of_core_Bowtie_e8 {v : ℕ}
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (he : H.edgeFinset.card = 8)
    {S : Finset (Fin v)} (hpeel : PeelsFrom H S Finset.univ)
    (e : Fin 5 ≃ S)
    (hadj : ∀ a b : Fin 5, graphBowtie.Adj a b ↔ H.Adj (e a).1 (e b).1) :
    HasBalancedRainbowProperty H ∧ FCHasRainbowProperty H ∧ ¬ HasPositiveRainbowDensity H := by
  have hsep := strict_m0_lt_m0plus_of_core_Bowtie H he.le hpeel e hadj
  have hprop : HasBalancedRainbowProperty H := by
    rw [HasBalancedRainbowProperty, he]; exact hsep.2.1 8 le_rfl
  exact ⟨hprop, (hasBalancedRainbowProperty_iff_fc H (by omega)).mp hprop,
    by rw [HasPositiveRainbowDensity, he]; exact hsep.2.2⟩

/-- **Zero-Slack `e(H) = 8` Strict `m₀ < m₀⁺` Separation (`2K_3` Core + `FormalConjectures`):** -/
theorem strict_zero_slack_of_core_2K3_e8 {v : ℕ}
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (he : H.edgeFinset.card = 8)
    {S : Finset (Fin v)} (hpeel : PeelsFrom H S Finset.univ)
    (e : Fin 6 ≃ S)
    (hadj : ∀ a b : Fin 6, graph2K3.Adj a b ↔ H.Adj (e a).1 (e b).1) :
    HasBalancedRainbowProperty H ∧ FCHasRainbowProperty H ∧ ¬ HasPositiveRainbowDensity H := by
  have hsep := strict_m0_lt_m0plus_of_core_2K3 H he.le hpeel e hadj
  have hprop : HasBalancedRainbowProperty H := by
    rw [HasBalancedRainbowProperty, he]; exact hsep.2.1 8 le_rfl
  exact ⟨hprop, (hasBalancedRainbowProperty_iff_fc H (by omega)).mp hprop,
    by rw [HasPositiveRainbowDensity, he]; exact hsep.2.2⟩

/-! ### Concrete & Infinite Non-Overlapping `m₀ < m₀⁺` Families -/

private lemma card_edges_eq_half_sum_deg {v : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    {m : ℕ} (h : ∑ u : Fin v, (Finset.univ.filter (H.Adj u)).card = 2 * m) :
    H.edgeFinset.card = m := by
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hd : ∀ u : Fin v, H.degree u = (Finset.univ.filter (H.Adj u)).card := fun u => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext w; simp
  simp_rw [hd] at hhand; omega

/-- `Bowtie` plus two pendant edges on vertex `0` (`v = 7, e = 8`). -/
abbrev graphBowtiePlusTwoPendants : SimpleGraph (Fin 7) :=
  graphOfEdges 7 [(0,1),(0,2),(1,2),(0,3),(0,4),(3,4),(0,5),(0,6)]

/-- `Bowtie` plus a length-2 path `0-5-6` (`v = 7, e = 8`). -/
abbrev graphBowtiePlusP3 : SimpleGraph (Fin 7) :=
  graphOfEdges 7 [(0,1),(0,2),(1,2),(0,3),(0,4),(3,4),(0,5),(5,6)]

/-- `2K_3` plus two pendant edges on vertices `0` and `3` (`v = 8, e = 8`). -/
abbrev graph2K3PlusTwoPendants : SimpleGraph (Fin 8) :=
  graphOfEdges 8 [(0,1),(0,2),(1,2),(3,4),(3,5),(4,5),(0,6),(3,7)]

/-- Helper: peeling two leaves `k, k+1` down to `{0, ..., k-1}`. -/
private lemma peelsFrom_prefix_add_two {v k : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hk : k + 2 = v)
    (hdeg1 : ((Finset.univ.filter (fun x : Fin v => x.val < k)).filter (H.Adj ⟨k, by omega⟩)).card ≤ 1)
    (hdeg2 : ((insert ⟨k, by omega⟩ (Finset.univ.filter (fun x : Fin v => x.val < k))).filter
      (H.Adj ⟨k + 1, by omega⟩)).card ≤ 1) :
    PeelsFrom H (Finset.univ.filter (fun x : Fin v => x.val < k)) Finset.univ := by
  let S := Finset.univ.filter (fun x : Fin v => x.val < k)
  let a : Fin v := ⟨k, by omega⟩
  let b : Fin v := ⟨k + 1, by omega⟩
  have hna : a ∉ S := by simp [S, a]
  have hnb : b ∉ insert a S := by simp [S, a, b]
  have huniv : insert b (insert a S) = Finset.univ := by
    ext x; simp only [mem_insert, S, mem_filter, mem_univ, true_and, iff_true, Fin.ext_iff, a, b]
    omega
  have hstep1 : PeelsFrom H S (insert a S) := PeelsFrom.add_deg_le_one a hna hdeg1 PeelsFrom.refl
  have hstep2 : PeelsFrom H S (insert b (insert a S)) := PeelsFrom.add_deg_le_one b hnb hdeg2 hstep1
  rwa [huniv] at hstep2

private def prefixEquiv {v k : ℕ} (hk : k ≤ v) :
    Fin k ≃ (Finset.univ.filter (fun x : Fin v => x.val < k)) where
  toFun i := ⟨⟨i.val, by omega⟩, by simp [i.isLt]⟩
  invFun x := ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩
  left_inv i := Fin.ext rfl
  right_inv x := Subtype.ext (Fin.ext rfl)

theorem bowtiePlusTwoPendants_strict_zero_slack :
    HasBalancedRainbowProperty graphBowtiePlusTwoPendants ∧
    FCHasRainbowProperty graphBowtiePlusTwoPendants ∧
    ¬ HasPositiveRainbowDensity graphBowtiePlusTwoPendants :=
  strict_zero_slack_of_core_Bowtie_e8 graphBowtiePlusTwoPendants
    (card_edges_eq_half_sum_deg _ (by decide))
    (peelsFrom_prefix_add_two graphBowtiePlusTwoPendants (k := 5) rfl (by decide) (by decide))
    (prefixEquiv (by decide))
    (by decide)

theorem bowtiePlusP3_strict_zero_slack :
    HasBalancedRainbowProperty graphBowtiePlusP3 ∧
    FCHasRainbowProperty graphBowtiePlusP3 ∧
    ¬ HasPositiveRainbowDensity graphBowtiePlusP3 :=
  strict_zero_slack_of_core_Bowtie_e8 graphBowtiePlusP3
    (card_edges_eq_half_sum_deg _ (by decide))
    (peelsFrom_prefix_add_two graphBowtiePlusP3 (k := 5) rfl (by decide) (by decide))
    (prefixEquiv (by decide))
    (by decide)

theorem twoK3PlusTwoPendants_strict_zero_slack :
    HasBalancedRainbowProperty graph2K3PlusTwoPendants ∧
    FCHasRainbowProperty graph2K3PlusTwoPendants ∧
    ¬ HasPositiveRainbowDensity graph2K3PlusTwoPendants :=
  strict_zero_slack_of_core_2K3_e8 graph2K3PlusTwoPendants
    (card_edges_eq_half_sum_deg _ (by decide))
    (peelsFrom_prefix_add_two graph2K3PlusTwoPendants (k := 6) rfl (by decide) (by decide))
    (prefixEquiv (by decide))
    (by decide)

private lemma peelsFrom_prefix_add_one {v k : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hk : k + 1 = v)
    (hdeg : ((Finset.univ.filter (fun x : Fin v => x.val < k)).filter (H.Adj ⟨k, by omega⟩)).card ≤ 1) :
    PeelsFrom H (Finset.univ.filter (fun x : Fin v => x.val < k)) Finset.univ := by
  let S := Finset.univ.filter (fun x : Fin v => x.val < k)
  let a : Fin v := ⟨k, by omega⟩
  have hna : a ∉ S := by simp [S, a]
  have huniv : insert a S = Finset.univ := by
    ext x; simp only [mem_insert, S, mem_filter, mem_univ, true_and, iff_true, Fin.ext_iff, a]; omega
  have hstep : PeelsFrom H S (insert a S) := PeelsFrom.add_deg_le_one a hna hdeg PeelsFrom.refl
  rwa [huniv] at hstep

theorem bowtie_centerLeaf_strict_m0_lt_m0plus :
    ¬ HasBalancedRainbowPropertyAt graphBowtie_centerLeaf 7 ∧
    (∀ m : ℕ, 8 ≤ m → HasBalancedRainbowPropertyAt graphBowtie_centerLeaf m) ∧
    ¬ HasPositiveRainbowDensityAt graphBowtie_centerLeaf 8 :=
  strict_m0_lt_m0plus_of_core_Bowtie graphBowtie_centerLeaf
    (by have := card_edges_eq_half_sum_deg graphBowtie_centerLeaf (m := 7) (by decide); omega)
    (peelsFrom_prefix_add_one graphBowtie_centerLeaf (k := 5) rfl (by decide))
    (prefixEquiv (by decide))
    (by decide)

theorem bowtie_wingLeaf_strict_m0_lt_m0plus :
    ¬ HasBalancedRainbowPropertyAt graphBowtie_wingLeaf 7 ∧
    (∀ m : ℕ, 8 ≤ m → HasBalancedRainbowPropertyAt graphBowtie_wingLeaf m) ∧
    ¬ HasPositiveRainbowDensityAt graphBowtie_wingLeaf 8 :=
  strict_m0_lt_m0plus_of_core_Bowtie graphBowtie_wingLeaf
    (by have := card_edges_eq_half_sum_deg graphBowtie_wingLeaf (m := 7) (by decide); omega)
    (peelsFrom_prefix_add_one graphBowtie_wingLeaf (k := 5) rfl (by decide))
    (prefixEquiv (by decide))
    (by decide)

theorem twoK3_leaf_strict_m0_lt_m0plus :
    ¬ HasBalancedRainbowPropertyAt graph2K3_leaf 7 ∧
    (∀ m : ℕ, 8 ≤ m → HasBalancedRainbowPropertyAt graph2K3_leaf m) ∧
    ¬ HasPositiveRainbowDensityAt graph2K3_leaf 8 :=
  strict_m0_lt_m0plus_of_core_2K3 graph2K3_leaf
    (by have := card_edges_eq_half_sum_deg graph2K3_leaf (m := 7) (by decide); omega)
    (peelsFrom_prefix_add_one graph2K3_leaf (k := 6) rfl (by decide))
    (prefixEquiv (by decide))
    (by decide)

/-- **Infinite Order Family (`v = 7 + s, e = 8`, ALL `s : ℕ`):**
`Bowtie + 2 pendants` together with `s` isolated vertices (zero overlap with `C_{2^d - 2}`). -/
def graphBowtiePlusTwoPendantsIsolated (s : ℕ) : SimpleGraph (Fin (7 + s)) where
  Adj a b := ∃ (ha : a.val < 7) (hb : b.val < 7),
    graphBowtiePlusTwoPendants.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩
  symm := ⟨fun _ _ ⟨ha, hb, h⟩ => ⟨hb, ha, graphBowtiePlusTwoPendants.symm.symm _ _ h⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ => graphBowtiePlusTwoPendants.loopless.irrefl _ h⟩

instance instDecidableRelBowtieIso (s : ℕ) :
    DecidableRel (graphBowtiePlusTwoPendantsIsolated s).Adj :=
  fun _ _ => by unfold graphBowtiePlusTwoPendantsIsolated; infer_instance

lemma peelsFrom_add_isolated {v k : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hk : k ≤ v) (hiso : ∀ x y : Fin v, k ≤ x.val → ¬ H.Adj x y) :
    PeelsFrom H (Finset.univ.filter (fun x : Fin v => x.val < k)) Finset.univ := by
  have hstep : ∀ d : ℕ, k + d ≤ v →
      PeelsFrom H (Finset.univ.filter (fun x : Fin v => x.val < k))
        (Finset.univ.filter (fun x : Fin v => x.val < k + d)) := by
    intro d
    induction d with
    | zero => intro _; simpa using PeelsFrom.refl
    | succ d ih =>
      intro hd
      let T := Finset.univ.filter (fun x : Fin v => x.val < k + d)
      let x : Fin v := ⟨k + d, by omega⟩
      have hnx : x ∉ T := by simp [T, x]
      have hdeg0 : (T.filter (H.Adj x)).card ≤ 1 := by
        have hemp : T.filter (H.Adj x) = ∅ := Finset.filter_eq_empty_iff.mpr fun y _ =>
          hiso x y (by dsimp [x]; omega)
        simp [hemp]
      have hEq : insert x T = Finset.univ.filter (fun z : Fin v => z.val < k + (d + 1)) := by
        ext z; simp only [mem_insert, T, mem_filter, mem_univ, true_and, Fin.ext_iff, x]; omega
      rw [← hEq]
      exact PeelsFrom.add_deg_le_one x hnx hdeg0 (ih (by omega))
  have h := hstep (v - k) (by omega)
  have hU : Finset.univ.filter (fun x : Fin v => x.val < k + (v - k)) = Finset.univ := by
    ext x; simp only [mem_filter, mem_univ, true_and, iff_true]; have := x.isLt; omega
  rwa [hU] at h

private lemma bowtie_adj_pendants : ∀ a b : Fin 5, graphBowtie.Adj a b ↔
    graphBowtiePlusTwoPendants.Adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ := by decide

/-- **Infinite Zero-Slack Strict `m₀ < m₀⁺` Separation (`∀ s : ℕ`):**
Every `graphBowtiePlusTwoPendantsIsolated s` (`v = 7 + s, e = 8`) satisfies
`HasBalancedRainbowProperty`, `FCHasRainbowProperty`, and `¬ HasPositiveRainbowDensity`! -/
theorem bowtiePlusTwoPendantsIsolated_strict_zero_slack (s : ℕ) :
    HasBalancedRainbowProperty (graphBowtiePlusTwoPendantsIsolated s) ∧
    FCHasRainbowProperty (graphBowtiePlusTwoPendantsIsolated s) ∧
    ¬ HasPositiveRainbowDensity (graphBowtiePlusTwoPendantsIsolated s) := by
  have he : (graphBowtiePlusTwoPendantsIsolated s).edgeFinset.card = 8 := by
    have hbij : (graphBowtiePlusTwoPendantsIsolated s).edgeFinset.card =
        graphBowtiePlusTwoPendants.edgeFinset.card := by
      symm
      refine Finset.card_bij (fun e _ => Sym2.map (Fin.castLEEmb (Nat.le_add_right 7 s)) e) ?_ ?_ ?_
      · intro e he'; cases e using Sym2.ind with | _ u w =>
          exact SimpleGraph.mem_edgeFinset.mpr ⟨u.isLt, w.isLt, SimpleGraph.mem_edgeFinset.mp he'⟩
      · intro e₁ _ e₂ _ h; cases e₁ using Sym2.ind with | _ u₁ w₁ =>
          cases e₂ using Sym2.ind with | _ u₂ w₂ =>
            change s(Fin.castLEEmb _ u₁, Fin.castLEEmb _ w₁) = s(Fin.castLEEmb _ u₂, Fin.castLEEmb _ w₂) at h
            rw [Sym2.eq_iff] at h ⊢
            rcases h with ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inl ⟨(Fin.castLEEmb _).injective a, (Fin.castLEEmb _).injective b⟩
            · exact Or.inr ⟨(Fin.castLEEmb _).injective a, (Fin.castLEEmb _).injective b⟩
      · intro e he'; cases e using Sym2.ind with | _ a b =>
          rcases SimpleGraph.mem_edgeFinset.mp he' with ⟨ha, hb, hab⟩
          exact ⟨s(⟨a.val, ha⟩, ⟨b.val, hb⟩), SimpleGraph.mem_edgeFinset.mpr hab, rfl⟩
    rw [hbij]; exact card_edges_eq_half_sum_deg graphBowtiePlusTwoPendants (by decide)
  have hpeel7 : PeelsFrom (graphBowtiePlusTwoPendantsIsolated s)
      (Finset.univ.filter (fun x : Fin (7 + s) => x.val < 7)) Finset.univ :=
    peelsFrom_add_isolated _ (by omega) fun x _ hx ⟨hxa, _, _⟩ => by omega
  have hpeel5 : PeelsFrom (graphBowtiePlusTwoPendantsIsolated s)
      (Finset.univ.filter (fun x : Fin (7 + s) => x.val < 5))
      (Finset.univ.filter (fun x : Fin (7 + s) => x.val < 7)) := by
    let S5 := Finset.univ.filter (fun x : Fin (7 + s) => x.val < 5)
    let a : Fin (7 + s) := ⟨5, by omega⟩
    let b : Fin (7 + s) := ⟨6, by omega⟩
    have hdeg1 : (S5.filter ((graphBowtiePlusTwoPendantsIsolated s).Adj a)).card ≤ 1 := by
      have hsub : S5.filter ((graphBowtiePlusTwoPendantsIsolated s).Adj a) ⊆ {⟨0, by omega⟩} := by
        intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨hax, hx7, hadj⟩
        have hx0 : x.val = 0 := by
          have : (⟨x.val, hx7⟩ : Fin 7) = 0 := by
            have : ∀ u : Fin 7, graphBowtiePlusTwoPendants.Adj 5 u → u = 0 := by decide
            exact this ⟨x.val, hx7⟩ hadj
          exact congrArg Fin.val this
        exact Finset.mem_singleton.mpr (Fin.ext hx0)
      exact (Finset.card_le_card hsub).trans (by simp)
    have hdeg2 : ((insert a S5).filter ((graphBowtiePlusTwoPendantsIsolated s).Adj b)).card ≤ 1 := by
      have hsub : (insert a S5).filter ((graphBowtiePlusTwoPendantsIsolated s).Adj b) ⊆ {⟨0, by omega⟩} := by
        intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨hbx, hx7, hadj⟩
        have hx0 : x.val = 0 := by
          have : (⟨x.val, hx7⟩ : Fin 7) = 0 := by
            have : ∀ u : Fin 7, graphBowtiePlusTwoPendants.Adj 6 u → u = 0 := by decide
            exact this ⟨x.val, hx7⟩ hadj
          exact congrArg Fin.val this
        exact Finset.mem_singleton.mpr (Fin.ext hx0)
      exact (Finset.card_le_card hsub).trans (by simp)
    have hEq : insert b (insert a S5) = Finset.univ.filter (fun x : Fin (7 + s) => x.val < 7) := by
      ext x; simp only [mem_insert, S5, mem_filter, mem_univ, true_and, Fin.ext_iff, a, b]; omega
    rw [← hEq]
    exact PeelsFrom.add_deg_le_one b (by simp [S5, a, b]) hdeg2
      (PeelsFrom.add_deg_le_one a (by simp [S5, a]) hdeg1 PeelsFrom.refl)
  have hpeel_trans : ∀ {A B C : Finset (Fin (7 + s))},
      PeelsFrom (graphBowtiePlusTwoPendantsIsolated s) A B →
      PeelsFrom (graphBowtiePlusTwoPendantsIsolated s) B C →
      PeelsFrom (graphBowtiePlusTwoPendantsIsolated s) A C := by
    intro A B C h1 h2; induction h2 with
    | refl => exact h1
    | add_deg_le_one v hv hd _ ih => exact PeelsFrom.add_deg_le_one v hv hd ih
  have hadj5 : ∀ u w : Fin 5, graphBowtie.Adj u w ↔
      (graphBowtiePlusTwoPendantsIsolated s).Adj ((prefixEquiv (v := 7 + s) (by omega) u).1)
        ((prefixEquiv (v := 7 + s) (by omega) w).1) := fun u w => by
    have hu : (prefixEquiv (v := 7 + s) (k := 5) (by omega) u).1.val = u.val := rfl
    have hw : (prefixEquiv (v := 7 + s) (k := 5) (by omega) w).1.val = w.val := rfl
    constructor
    · intro h; exact ⟨by rw [hu]; omega, by rw [hw]; omega, (bowtie_adj_pendants u w).mp h⟩
    · rintro ⟨_, _, h⟩; exact (bowtie_adj_pendants u w).mpr h
  exact strict_zero_slack_of_core_Bowtie_e8 (graphBowtiePlusTwoPendantsIsolated s) he
    (hpeel_trans hpeel5 hpeel7) (prefixEquiv (by omega)) hadj5

end Erdos811.UniversalMadLowerBound
