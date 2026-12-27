import Erdos811.Core
import Erdos811.SlackEndToEnd
import Erdos811.ZeroDensityBarriers
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-!
# Zero-Repair-Edge Odd-Abelian `PolygonBlowup(𝔽_p^d, s)` Barriers & Exact Disproofs

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `native_decide`, 0 `admit`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

For ANY odd prime `p`, dimension `d ≥ 1`, and multiplicity `s ≥ 1`, the coloring
`polygonBlowupColoring` on `V = (𝔽_p^d × Fin s) ⊔ {∞}` (`n = p^d * s + 1`, `m = p^d`):
- `col (some (a, _)) (some (b, _)) = a + b` (**ZERO repair edges inside `𝔽_p^d × Fin s`!**)
- `col none (some (a, _)) = a + a`
is **100% exactly balanced** for every `s ≥ 1`!

Main theorems:
1. `polygonBlowupColoring` & `polyColRaw_deg_eq` — exact balance for all odd primes `p`, `d ≥ 1`, `s ≥ 1`.
2. `sum_univ_fpVec_eq_zero` & `sum_edges_fpVec_eq_sum_deg_odd` — finite-field sum identities.
3. **Infinite Planar / Treewidth-2 Counterexample Family `K_{2, (3^d - 1)/2} + e` (`∀ d ≥ 2, ∀ s ≥ 1`):**
   - `polygonBlowup_F3d_no_K2bPlusE`, `not_hasBalancedRainbowProperty_K2bPlusE_F3d`,
     `fc_not_hasBalancedRainbowProperty_K2bPlusE_F3d`.
   - Concrete `m = 9` (`d = 2`) corollary: `not_hasBalancedRainbowProperty_K24_plus_e` (+ `fc_*`).
4. **Second 9-Edge Planar / 2-Degenerate Counterexample `G_{9,b}` (`∀ s ≥ 1`):**
   - `polygonBlowup_F32_no_G9b`, `not_hasBalancedRainbowProperty_G9b`,
     `fc_not_hasBalancedRainbowProperty_G9b`.
5. **Universal Odd-Prime-Power Zero-Density Barriers (`∀` odd prime `p`, `d ≥ 1`):**
   - `card_rainbowEmbeddings_K2b_Fpd_le` (`b > ((p - 1) / 2) * p ^ (d - 1)`),
   - `not_hasPositiveRainbowDensity_of_two_mod_p`,
   - `not_hasPositiveRainbowDensity_of_four_mod_p`,
   - Concrete `m = 9` corollary: `not_hasPositiveRainbowDensity_B4` (`Book B_4 = K_2 + \overline{K_4}`).
-/

namespace Erdos811.PolygonAbelianBarriers

open Finset Erdos811 Erdos811.ZeroDensityBarriers
open scoped BigOperators

/-! ### 1. Odd-Prime-Power Vector Space `FpVec p d` & Exact Balanced `polygonBlowupColoring` -/

/-- The `d`-dimensional vector space over `ZMod p`. -/
abbrev FpVec (p d : ℕ) := Fin d → ZMod p

/-- Vertex set of `PolygonBlowup(𝔽_p^d, s)`: `none` is the apex `∞`, `some (a, i)` is `(a, i)`. -/
abbrev PolygonVert (p d s : ℕ) := Option (FpVec p d × Fin s)

/-- Multiplicative inverse of `2` in `ZMod p` for odd `p`. -/
def invTwo (p : ℕ) : ZMod p := ((p + 1) / 2 : ℕ)

lemma two_mul_invTwo {p : ℕ} (hp : p % 2 = 1) : (2 : ZMod p) * invTwo p = 1 := by
  unfold invTwo
  have hnat : 2 * ((p + 1) / 2) = p + 1 := by omega
  calc (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p)
      = ((2 * ((p + 1) / 2) : ℕ) : ZMod p) := by push_cast; rfl
    _ = ((p + 1 : ℕ) : ZMod p) := by rw [hnat]
    _ = (p : ZMod p) + 1 := by push_cast; rfl
    _ = 1 := by simp

lemma smul_two_cancel {p d : ℕ} (hp : p % 2 = 1) {x y : FpVec p d}
    (h : x + x = y + y) : x = y := by
  funext i
  have hi : (2 : ZMod p) * x i = (2 : ZMod p) * y i := by
    have := congrFun h i
    simpa [two_mul] using this
  have h1 := congrArg (fun z => invTwo p * z) hi
  have h2 : invTwo p * 2 = 1 := by rw [mul_comm]; exact two_mul_invTwo hp
  simpa [← mul_assoc, h2] using h1

lemma smul_two_eq_zero_iff {p d : ℕ} (hp : p % 2 = 1) {x : FpVec p d} :
    x + x = 0 ↔ x = 0 := by
  constructor
  · intro h; exact smul_two_cancel hp (by simpa using h)
  · rintro rfl; simp

/-- Scalar doubling bijection on `FpVec p d` for odd `p`. -/
def invTwoSmul {p d : ℕ} (x : FpVec p d) : FpVec p d := fun i => invTwo p * x i

lemma invTwoSmul_add_self {p d : ℕ} (hp : p % 2 = 1) (x : FpVec p d) :
    invTwoSmul x + invTwoSmul x = x := by
  funext i
  simp only [Pi.add_apply, invTwoSmul]
  rw [← two_mul, ← mul_assoc, two_mul_invTwo hp, one_mul]

lemma add_self_eq_iff {p d : ℕ} (hp : p % 2 = 1) {a c : FpVec p d} :
    a + a = c ↔ a = invTwoSmul c := by
  constructor
  · intro h
    exact smul_two_cancel hp (by rw [h, invTwoSmul_add_self hp])
  · rintro rfl; exact invTwoSmul_add_self hp c

lemma card_FpVec (p d : ℕ) [NeZero p] : Fintype.card (FpVec p d) = p ^ d := by
  simp [FpVec, ZMod.card]

lemma card_PolygonVert (p d s : ℕ) [NeZero p] :
    Fintype.card (PolygonVert p d s) = p ^ d * s + 1 := by
  simp [PolygonVert]

/-- Raw zero-repair-edge `PolygonBlowup(𝔽_p^d, s)` edge coloring. -/
def polyColRaw (p d s : ℕ) : PolygonVert p d s → PolygonVert p d s → FpVec p d
  | none, none => 0
  | none, some (a, _) => a + a
  | some (a, _), none => a + a
  | some (a, _), some (b, _) => a + b

lemma polyColRaw_symm {p d s : ℕ} (u v : PolygonVert p d s) :
    polyColRaw p d s u v = polyColRaw p d s v u := by
  cases u with
  | none => cases v <;> rfl
  | some a =>
    cases v with
    | none => rfl
    | some b => exact add_comm a.1 b.1

/-- **Exact Balance Lemma:** Every vertex sees every color `c ∈ 𝔽_p^d` EXACTLY `s` times
for ALL odd `p ≥ 3`, ALL `d ≥ 1`, and ALL `s ≥ 1`! -/
theorem polyColRaw_deg_eq {p d s : ℕ} [NeZero p] (hp : p % 2 = 1) (hs : 1 ≤ s)
    (u : PolygonVert p d s) (c : FpVec p d) :
    (Finset.univ.filter (fun v : PolygonVert p d s => v ≠ u ∧ polyColRaw p d s u v = c)).card = s := by
  classical
  cases u with
  | none =>
    let a0 := invTwoSmul c
    have hset : Finset.univ.filter (fun v : PolygonVert p d s => v ≠ none ∧ polyColRaw p d s none v = c) =
        Finset.univ.image (fun i : Fin s => (some (a0, i) : PolygonVert p d s)) := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_image]
      cases v with
      | none => simp
      | some ai =>
        rcases ai with ⟨a, i⟩
        simp only [polyColRaw, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
          add_self_eq_iff hp, Option.some.injEq, Prod.mk.injEq]
        constructor
        · intro ha; exact ⟨i, ha.symm, rfl⟩
        · rintro ⟨j, ha, hj⟩; exact ha.symm
    rw [hset, Finset.card_image_of_injective _ (fun i j h => by
      injection h with h'; exact (Prod.mk.inj h').2)]
    simp
  | some ai₀ =>
    rcases ai₀ with ⟨a₀, i₀⟩
    let b₀ := c - a₀
    have hb_eq : ∀ b : FpVec p d, a₀ + b = c ↔ b = b₀ := fun b => by
      simp [b₀, eq_sub_iff_add_eq']
    by_cases hab : b₀ = a₀
    · -- `c = 2 a₀`: apex `none` gives 1 edge, and `(a₀, i)` for `i ≠ i₀` gives `s - 1` edges!
      have hc : a₀ + a₀ = c := by
        rw [← hab]
        funext k; simp only [b₀, Pi.add_apply, Pi.sub_apply]
        have hk : c k - a₀ k = a₀ k := congrFun hab k
        calc c k - a₀ k + (c k - a₀ k) = a₀ k + (c k - a₀ k) := by rw [hk]
          _ = c k := by ring
      let S1 : Finset (PolygonVert p d s) := {none}
      let S2 : Finset (PolygonVert p d s) :=
        (Finset.univ.erase i₀).image (fun i : Fin s => (some (a₀, i) : PolygonVert p d s))
      have hset : Finset.univ.filter
          (fun v : PolygonVert p d s => v ≠ some (a₀, i₀) ∧ polyColRaw p d s (some (a₀, i₀)) v = c) =
          S1 ∪ S2 := by
        ext v
        simp only [S1, S2, mem_filter, mem_univ, true_and, mem_union, mem_singleton, mem_image,
          mem_erase]
        cases v with
        | none => simp [polyColRaw, hc]
        | some bi =>
          rcases bi with ⟨b, i⟩
          simp only [polyColRaw, hb_eq, hab, ne_eq, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
            false_or]
          constructor
          · rintro ⟨hne, rfl⟩
            exact ⟨i, ⟨fun hi => hne ⟨rfl, hi⟩, trivial⟩, rfl, rfl⟩
          · rintro ⟨j, hj, hb, rfl⟩
            exact ⟨fun h => hj.1 h.2, hb.symm⟩
      have hd12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        simp only [S1, S2, mem_singleton, mem_image] at h1 h2
        subst h1; rcases h2 with ⟨_, _, heq⟩; cases heq
      rw [hset, Finset.card_union_of_disjoint hd12, Finset.card_singleton,
        Finset.card_image_of_injective _ (fun i j h => by
          injection h with h'; exact (Prod.mk.inj h').2),
        Finset.card_erase_of_mem (mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      omega
    · -- `c ≠ 2 a₀`: `none` does not match; all `s` vertices `(b₀, i)` match!
      have hnc : a₀ + a₀ ≠ c := by intro h; exact hab ((hb_eq a₀).mp h).symm
      have hset : Finset.univ.filter
          (fun v : PolygonVert p d s => v ≠ some (a₀, i₀) ∧ polyColRaw p d s (some (a₀, i₀)) v = c) =
          Finset.univ.image (fun i : Fin s => (some (b₀, i) : PolygonVert p d s)) := by
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_image]
        cases v with
        | none => simp [polyColRaw, hnc]
        | some bi =>
          rcases bi with ⟨b, i⟩
          simp only [polyColRaw, hb_eq, ne_eq, Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨_, rfl⟩; exact ⟨i, rfl, rfl⟩
          · rintro ⟨j, hb, rfl⟩; exact ⟨fun h => hab (hb.trans h.1), hb.symm⟩
      rw [hset, Finset.card_image_of_injective _ (fun i j h => by
        injection h with h'; exact (Prod.mk.inj h').2)]
      simp

/-- Equivalence between `Fin (p^d * s + 1)` and `PolygonVert p d s`. -/
noncomputable def vertEquiv (p d s : ℕ) [NeZero p] : Fin (p ^ d * s + 1) ≃ PolygonVert p d s :=
  Fintype.equivFinOfCardEq (card_PolygonVert p d s) |>.symm

/-- Equivalence between `FpVec p d` and `Fin (p^d)`. -/
noncomputable def colEquiv (p d : ℕ) [NeZero p] : FpVec p d ≃ Fin (p ^ d) :=
  Fintype.equivFinOfCardEq (card_FpVec p d)

/-- **Exact Balanced Zero-Repair-Edge `PolygonBlowup(𝔽_p^d, s)` Coloring** on `K_{p^d * s + 1}`. -/
noncomputable def polygonBlowupColoring (p d s : ℕ) [NeZero p] (hp : p % 2 = 1) (hs : 1 ≤ s) :
    BalancedColoring (p ^ d * s + 1) (p ^ d) s where
  color u v := colEquiv p d (polyColRaw p d s (vertEquiv p d s u) (vertEquiv p d s v))
  symm u v := congrArg (colEquiv p d) (polyColRaw_symm _ _)
  deg_eq u c := by
    let eV := vertEquiv p d s
    let eC := colEquiv p d
    have hbij : (Finset.univ.filter (fun v : Fin (p ^ d * s + 1) =>
        v ≠ u ∧ eC (polyColRaw p d s (eV u) (eV v)) = c)).card =
        (Finset.univ.filter (fun w : PolygonVert p d s =>
          w ≠ eV u ∧ polyColRaw p d s (eV u) w = eC.symm c)).card := by
      refine Finset.card_bij (fun v _ => eV v) ?_ ?_ ?_
      · intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv ⊢
        exact ⟨fun h => hv.1 (eV.injective h), eC.injective (by simpa using hv.2)⟩
      · intro v₁ _ v₂ _ h; exact eV.injective h
      · intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw
        exact ⟨eV.symm w, by
          simp only [mem_filter, mem_univ, true_and, eV.apply_symm_apply]
          exact ⟨fun h => hw.1 (by rw [← eV.apply_symm_apply w, h]), by simp [hw.2]⟩,
          eV.apply_symm_apply w⟩
    rw [hbij]
    exact polyColRaw_deg_eq hp hs (eV u) (eC.symm c)

/-- In `FpVec p d` with odd `p`, the sum of ALL elements is `0`. -/
theorem sum_univ_fpVec_eq_zero {p d : ℕ} [NeZero p] (hp : p % 2 = 1) :
    ∑ x : FpVec p d, x = 0 := by
  have hneg : ∑ x : FpVec p d, (-x) = ∑ x : FpVec p d, x := by
    refine Fintype.sum_equiv (Equiv.neg (FpVec p d)) _ _ (fun _ => rfl)
  have h2 : (∑ x : FpVec p d, x) + (∑ x : FpVec p d, x) = 0 := by
    calc (∑ x : FpVec p d, x) + (∑ x : FpVec p d, x)
        = (∑ x : FpVec p d, x) + (∑ x : FpVec p d, (-x)) := by rw [hneg]
      _ = ∑ x : FpVec p d, (x + (-x)) := by rw [← Finset.sum_add_distrib]
      _ = 0 := by simp
  exact (smul_two_eq_zero_iff hp).mp h2

/-- Sum of `L u + L w` over all edges equals `∑ u, (deg u : ZMod p) • L u` (for odd `p`). -/
theorem sum_edges_fpVec_eq_sum_deg_odd {p d v : ℕ} (hp : p % 2 = 1)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (L : Fin v → FpVec p d) :
    ∑ e ∈ H.edgeFinset, Sym2.lift ⟨fun x y => L x + L y, fun x y => add_comm (L x) (L y)⟩ e =
      ∑ u : Fin v, (H.degree u : ZMod p) • L u := by
  let S_lhs := ∑ e ∈ H.edgeFinset, Sym2.lift ⟨fun x y => L x + L y, fun x y => add_comm (L x) (L y)⟩ e
  let P := Finset.univ.filter (fun q : Fin v × Fin v => H.Adj q.1 q.2)
  have hdouble : S_lhs + S_lhs = ∑ q ∈ P, (L q.1 + L q.2) := by
    rw [show S_lhs + S_lhs = ∑ e ∈ H.edgeFinset,
        (Sym2.lift ⟨fun x y => L x + L y, fun x y => add_comm (L x) (L y)⟩ e +
         Sym2.lift ⟨fun x y => L x + L y, fun x y => add_comm (L x) (L y)⟩ e)
        from (Finset.sum_add_distrib).symm]
    have hfib : ∑ q ∈ P, (L q.1 + L q.2) =
        ∑ e ∈ H.edgeFinset, ∑ q ∈ P.filter (fun q => s(q.1, q.2) = e), (L q.1 + L q.2) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext q
        simp only [mem_biUnion, mem_filter, P, SimpleGraph.mem_edgeFinset]
        constructor
        · intro hq; exact ⟨s(q.1, q.2), hq.2, hq, rfl⟩
        · rintro ⟨_, _, hq, _⟩; exact hq
      · intro e₁ _ e₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hfib]
    refine Finset.sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : H.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he
      have hne : x ≠ y := H.ne_of_adj hxy
      have hpair : P.filter (fun q => s(q.1, q.2) = s(x, y)) = {(x, y), (y, x)} := by
        ext q; simp only [mem_filter, P, mem_univ, true_and, Sym2.eq_iff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · left; exact Prod.ext h1 h2
          · right; exact Prod.ext h1 h2
        · rintro (rfl | rfl)
          · exact ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨(H.adj_comm _ _).mp hxy, Or.inr ⟨rfl, rfl⟩⟩
      rw [hpair, Finset.sum_pair (fun h => hne (Prod.mk.inj h).1)]
      simp [Sym2.lift_mk, add_comm]
  have hsumP : ∑ q ∈ P, (L q.1 + L q.2) =
      (∑ u : Fin v, (H.degree u : ZMod p) • L u) + (∑ u : Fin v, (H.degree u : ZMod p) • L u) := by
    have hsplit : ∑ q ∈ P, (L q.1 + L q.2) = (∑ q ∈ P, L q.1) + (∑ q ∈ P, L q.2) :=
      Finset.sum_add_distrib
    have hswap : ∑ q ∈ P, L q.2 = ∑ q ∈ P, L q.1 := by
      refine Finset.sum_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro q hq; simp only [P, mem_filter, mem_univ, true_and] at hq ⊢; exact (H.adj_comm _ _).mp hq
      · intro q₁ _ q₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro q hq; exact ⟨(q.2, q.1), by simp only [P, mem_filter, mem_univ, true_and] at hq ⊢; exact (H.adj_comm _ _).mp hq, rfl⟩
    have h1 : ∑ q ∈ P, L q.1 = ∑ u : Fin v, (H.degree u : ZMod p) • L u := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter]
      have hnb : Finset.univ.filter (H.Adj u) = H.neighborFinset u := by
        ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [hnb]
      simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree]
      funext i; simp [nsmul_eq_mul, smul_eq_mul]
    rw [hsplit, hswap, h1]
  exact smul_two_cancel hp (hdouble.trans hsumP)

/-- Helper transporting `col` equality on `polygonBlowupColoring` back to `polyColRaw`. -/
lemma polygonBlowup_edge_injective {p d s v : ℕ} [NeZero p] (hp : p % 2 = 1) (hs : 1 ≤ s)
    (H : SimpleGraph (Fin v))
    (h : HasRainbow (polygonBlowupColoring p d s hp hs) H) :
    ∃ g : Fin v → PolygonVert p d s, Function.Injective g ∧
      ∀ u₁ v₁ u₂ v₂ : Fin v, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
        polyColRaw p d s (g u₁) (g v₁) = polyColRaw p d s (g u₂) (g v₂) →
        s(u₁, v₁) = s(u₂, v₂) := by
  rcases h with ⟨f, hrain⟩
  let g := fun u => vertEquiv p d s (f u)
  refine ⟨g, (vertEquiv p d s).injective.comp f.injective, ?_⟩
  intro u₁ v₁ u₂ v₂ ha₁ ha₂ hcol
  exact hrain ha₁ ha₂ (congrArg (colEquiv p d) hcol)

/-- Helper casting a `BalancedColoring` across equal palette sizes `m = m'`. -/
private def castBC {m m' s : ℕ} (h : m = m')
    (c : BalancedColoring (m * s + 1) m s) : BalancedColoring (m' * s + 1) m' s :=
  h ▸ c

private lemma castBC_color {m m' s : ℕ} (h : m = m')
    (c : BalancedColoring (m * s + 1) m s) (u v : Fin (m' * s + 1)) :
    ((castBC h c).color u v).val = (c.color (Fin.cast (by rw [h]) u) (Fin.cast (by rw [h]) v)).val := by
  subst h; rfl

private lemma hasRainbow_castBC {m m' s v : ℕ} (h : m = m')
    (c : BalancedColoring (m * s + 1) m s) (H : SimpleGraph (Fin v)) :
    HasRainbow (castBC h c) H ↔ HasRainbow c H := by
  subst h; rfl

/-! ### 2. General Odd-Prime-Power `K_{2,b}` Coset-Orbit Pigeonhole Lemma -/

/-- For an odd prime `p`, `δ ≠ 0` in `FpVec p d`, every element `x` lies in a `p`-element
`⟨δ⟩`-coset `lineOrbit δ x = {x + k • δ | k : ZMod p}` (`card = p`), and distinct cosets
are disjoint. -/
private def lineOrbit {p d : ℕ} [Fact p.Prime] (δ x : FpVec p d) : Finset (FpVec p d) :=
  Finset.univ.image (fun k : ZMod p => x + k • δ)

private lemma mem_lineOrbit_self {p d : ℕ} [Fact p.Prime] (δ x : FpVec p d) :
    x ∈ lineOrbit δ x := by
  refine mem_image.mpr ⟨0, mem_univ _, by simp⟩

private lemma lineOrbit_eq_of_mem {p d : ℕ} [Fact p.Prime] {δ x y : FpVec p d}
    (h : y ∈ lineOrbit δ x) : lineOrbit δ y = lineOrbit δ x := by
  rcases mem_image.mp h with ⟨k₀, _, rfl⟩
  ext z; simp only [lineOrbit, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k₀ + k, by funext i; simp [add_mul, add_assoc]⟩
  · rintro ⟨k, rfl⟩; exact ⟨k - k₀, by funext i; simp [sub_mul, add_assoc]⟩

private lemma card_lineOrbit {p d : ℕ} [Fact p.Prime] {δ : FpVec p d} (hδ : δ ≠ 0)
    (x : FpVec p d) : (lineOrbit δ x).card = p := by
  have hne : ∃ i : Fin d, δ i ≠ 0 := by
    by_contra h; push Not at h; exact hδ (funext h)
  rcases hne with ⟨i₀, hi₀⟩
  rw [lineOrbit, Finset.card_image_of_injective]
  · simp [ZMod.card]
  · intro k₁ k₂ hk
    have hi := congrFun hk i₀
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    have hmul : k₁ * δ i₀ = k₂ * δ i₀ := add_left_cancel hi
    have h1 := congrArg (fun z => z * (δ i₀)⁻¹) hmul
    simp only [mul_assoc, mul_inv_cancel₀ hi₀, mul_one] at h1
    exact h1

/-- **Coset-Orbit Packing Lemma (ALL odd primes `p`, ALL `d ≥ 1`):**
If `b` pairwise disjoint 2-element subsets `P i = {x_i, x_i + t_i • δ}` (`t_i ≠ 0`) live in
`FpVec p d` (`δ ≠ 0`), then `b ≤ ((p - 1) / 2) * p ^ (d - 1)`. -/
theorem card_disjoint_pairs_in_lineOrbits_le {p d b : ℕ} [Fact p.Prime] (hp : p % 2 = 1)
    (hd : 1 ≤ d) {δ : FpVec p d} (hδ : δ ≠ 0)
    (a c : Fin b → FpVec p d)
    (hdiff : ∀ i : Fin b, ∃ t : ZMod p, t ≠ 0 ∧ c i = a i + t • δ)
    (hdisj_pair : ∀ i : Fin b, a i ≠ c i)
    (hdisj : ∀ i j : Fin b, i ≠ j →
      a i ≠ a j ∧ a i ≠ c j ∧ c i ≠ a j ∧ c i ≠ c j) :
    b ≤ ((p - 1) / 2) * p ^ (d - 1) := by
  classical
  -- Map each i to its lineOrbit O_i := lineOrbit δ (a i)
  let O : Fin b → Finset (FpVec p d) := fun i => lineOrbit δ (a i)
  let allOrbs : Finset (Finset (FpVec p d)) := Finset.univ.image O
  -- Each orbit S in allOrbs contains at most (p - 1) / 2 pairs i (since 2 * count <= p and p odd)
  have hper_orb : ∀ S ∈ allOrbs,
      (Finset.univ.filter (fun i : Fin b => O i = S)).card ≤ (p - 1) / 2 := by
    intro S hS
    rcases mem_image.mp hS with ⟨i₀, _, rfl⟩
    let I := Finset.univ.filter (fun i : Fin b => O i = O i₀)
    let U := I.biUnion (fun i => ({a i, c i} : Finset (FpVec p d)))
    have hU_sub : U ⊆ O i₀ := by
      intro x hx
      rcases mem_biUnion.mp hx with ⟨i, hi, hx'⟩
      have hOi : O i = O i₀ := (mem_filter.mp hi).2
      rw [← hOi]
      rcases mem_insert.mp hx' with rfl | hx''
      · exact mem_lineOrbit_self δ (a i)
      · rw [mem_singleton.mp hx'']
        rcases hdiff i with ⟨t, _, ht⟩
        rw [ht]; exact mem_image.mpr ⟨t, mem_univ _, rfl⟩
    have hU_card : U.card = 2 * I.card := by
      rw [Finset.card_biUnion]
      · have h2 : ∀ i ∈ I, ({a i, c i} : Finset (FpVec p d)).card = 2 := fun i _ =>
          Finset.card_pair (hdisj_pair i)
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro i _ j _ hne
        have hdij := hdisj i j hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_insert, mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact hdij.1 h
        · exact hdij.2.1 h
        · exact hdij.2.2.1 h
        · exact hdij.2.2.2 h
    have hle : 2 * I.card ≤ p := by
      calc 2 * I.card = U.card := hU_card.symm
        _ ≤ (O i₀).card := Finset.card_le_card hU_sub
        _ = p := card_lineOrbit hδ (a i₀)
    show I.card ≤ (p - 1) / 2
    omega
  -- Number of distinct orbits <= p ^ (d - 1) (since orbits partition FpVec p d into size-p sets!)
  have horb_count : allOrbs.card ≤ p ^ (d - 1) := by
    have hdisj_orbs : Set.PairwiseDisjoint (allOrbs : Set (Finset (FpVec p d))) id := by
      intro S₁ h1 S₂ h2 hne
      rcases mem_image.mp h1 with ⟨i₁, _, rfl⟩
      rcases mem_image.mp h2 with ⟨i₂, _, rfl⟩
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((lineOrbit_eq_of_mem hx1).symm.trans (lineOrbit_eq_of_mem hx2))
    have hcard_union : (allOrbs.biUnion id).card = p * allOrbs.card := by
      rw [Finset.card_biUnion hdisj_orbs]
      have hc : ∀ S ∈ allOrbs, (id S).card = p := by
        intro S hS; rcases mem_image.mp hS with ⟨i, _, rfl⟩; exact card_lineOrbit hδ (a i)
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    have hle : p * allOrbs.card ≤ p ^ d := by
      calc p * allOrbs.card = (allOrbs.biUnion id).card := hcard_union.symm
        _ ≤ (Finset.univ : Finset (FpVec p d)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = p ^ d := by simp
    have hpd : p ^ d = p * p ^ (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [hpd] at hle
    exact Nat.le_of_mul_le_mul_left hle (Fact.out (p := p.Prime)).pos
  -- Sum over allOrbs
  have hsum : b = ∑ S ∈ allOrbs, (Finset.univ.filter (fun i : Fin b => O i = S)).card := by
    have := Finset.card_eq_sum_card_fiberwise (f := O) (s := Finset.univ) (t := allOrbs)
      (fun i _ => mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    simpa using this
  calc b = ∑ S ∈ allOrbs, (Finset.univ.filter (fun i : Fin b => O i = S)).card := hsum
    _ ≤ ∑ _S ∈ allOrbs, ((p - 1) / 2) := Finset.sum_le_sum hper_orb
    _ = allOrbs.card * ((p - 1) / 2) := by simp [Finset.sum_const, smul_eq_mul]
    _ ≤ p ^ (d - 1) * ((p - 1) / 2) := Nat.mul_le_mul_right _ horb_count
    _ = ((p - 1) / 2) * p ^ (d - 1) := mul_comm _ _

/-- Key lemma: if a `K_{2,b}` sits inside `polygonBlowupColoring p d s` with `b > ((p-1)/2)*p^(d-1)`,
then any rainbow embedding MUST send vertex `0` or vertex `1` to the apex `none`! -/
lemma K2b_rainbow_hits_apex_0_or_1 {p d s b : ℕ} [Fact p.Prime] (hp : p % 2 = 1)
    (hd : 1 ≤ d) (hb : ((p - 1) / 2) * p ^ (d - 1) < b)
    (g : Fin (b + 2) → PolygonVert p d s) (_hinj : Function.Injective g)
    (hcol : ∀ i j : Fin b,
      polyColRaw p d s (g ⟨0, by omega⟩) (g ⟨i.val + 2, by omega⟩) ≠
        polyColRaw p d s (g ⟨1, by omega⟩) (g ⟨j.val + 2, by omega⟩))
    (hcol0 : ∀ i j : Fin b, i ≠ j →
      polyColRaw p d s (g ⟨0, by omega⟩) (g ⟨i.val + 2, by omega⟩) ≠
        polyColRaw p d s (g ⟨0, by omega⟩) (g ⟨j.val + 2, by omega⟩))
    (hcol1 : ∀ i j : Fin b, i ≠ j →
      polyColRaw p d s (g ⟨1, by omega⟩) (g ⟨i.val + 2, by omega⟩) ≠
        polyColRaw p d s (g ⟨1, by omega⟩) (g ⟨j.val + 2, by omega⟩)) :
    g ⟨0, by omega⟩ = none ∨ g ⟨1, by omega⟩ = none := by
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨h0, h1⟩
  cases hg0 : g ⟨0, by omega⟩ with
  | none => exact h0 hg0
  | some p0 =>
    cases hg1 : g ⟨1, by omega⟩ with
    | none => exact h1 hg1
    | some p1 =>
      let u0 := p0.1
      let u1 := p1.1
      let δ := u1 - u0
      have hδ : δ ≠ 0 := by
        intro hz
        have heq : u0 = u1 := by funext k; have := congrFun hz k; simp [δ, sub_eq_zero] at this; exact this.symm
        have hpos : 0 < b := by omega
        let i0 : Fin b := ⟨0, hpos⟩
        cases hgi : g ⟨i0.val + 2, by omega⟩ with
        | none =>
          have hc := hcol i0 i0
          rw [hg0, hg1, hgi] at hc; exact hc (by simp [polyColRaw, u0, u1, heq])
        | some xi =>
          have hc := hcol i0 i0
          rw [hg0, hg1, hgi] at hc; exact hc (by simp [polyColRaw, u0, u1, heq])
      let a : Fin b → FpVec p d := fun i => polyColRaw p d s (g ⟨0, by omega⟩) (g ⟨i.val + 2, by omega⟩)
      let c : Fin b → FpVec p d := fun i => polyColRaw p d s (g ⟨1, by omega⟩) (g ⟨i.val + 2, by omega⟩)
      have hdiff : ∀ i : Fin b, ∃ t : ZMod p, t ≠ 0 ∧ c i = a i + t • δ := fun i => by
        cases hgi : g ⟨i.val + 2, by omega⟩ with
        | none =>
          refine ⟨2, ?_, ?_⟩
          · intro h2z
            have := congrArg (fun z => z * invTwo p) h2z
            rw [two_mul_invTwo hp, zero_mul] at this
            exact one_ne_zero this
          · simp only [a, c, hg0, hg1, hgi, polyColRaw, u0, u1, δ]
            funext k; simp; ring
        | some xi =>
          refine ⟨1, one_ne_zero, ?_⟩
          simp only [a, c, hg0, hg1, hgi, polyColRaw, u0, u1, δ]
          funext k; simp; ring
      have hle := card_disjoint_pairs_in_lineOrbits_le hp hd hδ a c hdiff
        (fun i => hcol i i)
        (fun i j hij => ⟨hcol0 i j hij, hcol i j, (hcol j i).symm, hcol1 i j hij⟩)
      omega

/-! ### 3. Theorem A: Infinite Family `K_{2, (3^d - 1)/2} + e` (`∀ d ≥ 2, ∀ s ≥ 1`) -/

/-- The complete bipartite graph `K_{2,b}` (`A = {0, 1}`, `B = {2, ..., b+1}`) plus one edge `(2, 3)`. -/
def graphK2bPlusE (b : ℕ) (_hb : 2 ≤ b) : SimpleGraph (Fin (b + 2)) where
  Adj u v :=
    (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2) ∨
    (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2)
  symm := ⟨fun _ _ h => by rcases h with h | h | h | h <;> omega⟩
  loopless := ⟨fun _ h => by rcases h with h | h | h | h <;> omega⟩

instance (b : ℕ) (hb : 2 ≤ b) : DecidableRel (graphK2bPlusE b hb).Adj := fun u v => by
  unfold graphK2bPlusE; infer_instance

private lemma mem_nb_k2bPlusE {b : ℕ} {hb : 2 ≤ b} (u v : Fin (b + 2)) :
    v ∈ (graphK2bPlusE b hb).neighborFinset u ↔
      (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2) ∨
      (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2) :=
  SimpleGraph.mem_neighborFinset _ _ _

/-- Exact edge count: `e(K_{2,b} + e) = 2 * b + 1`. -/
theorem card_edges_graphK2bPlusE (b : ℕ) (hb : 2 ≤ b) :
    (graphK2bPlusE b hb).edgeFinset.card = 2 * b + 1 := by
  have hsum : ∑ u : Fin (b + 2), (graphK2bPlusE b hb).degree u = 2 * (2 * b + 1) := by
    have hdeg : ∀ u : Fin (b + 2), (graphK2bPlusE b hb).degree u =
        if u.val < 2 then b else if u.val = 2 ∨ u.val = 3 then 3 else 2 := by
      intro u
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      by_cases hu0 : u.val < 2
      · have hnb : (graphK2bPlusE b hb).neighborFinset u =
            Finset.univ.filter (fun v : Fin (b + 2) => 2 ≤ v.val) := by
          ext v; rw [mem_nb_k2bPlusE, mem_filter]
          constructor
          · intro h; refine ⟨mem_univ _, ?_⟩; rcases h with h | h | h | h <;> omega
          · rintro ⟨_, hv⟩; exact Or.inl ⟨hu0, hv⟩
        rw [if_pos hu0, hnb]
        have hbij : (Finset.univ.filter (fun v : Fin (b + 2) => 2 ≤ v.val)).card =
            (Finset.univ : Finset (Fin b)).card := by
          refine Finset.card_bij (fun v hv => ⟨v.val - 2, by have := (mem_filter.mp hv).2; omega⟩)
            (fun _ _ => mem_univ _)
            (fun v₁ hv₁ v₂ hv₂ h => Fin.ext (by
              have h1 := (mem_filter.mp hv₁).2; have h2 := (mem_filter.mp hv₂).2
              have := congrArg Fin.val h; dsimp at this; omega))
            (fun i _ => ⟨⟨i.val + 2, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩)
        simpa using hbij
      · rw [if_neg hu0]
        by_cases hu2 : u.val = 2
        · have hnb : (graphK2bPlusE b hb).neighborFinset u =
              ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩} : Finset (Fin (b + 2))) := by
            ext v; rw [mem_nb_k2bPlusE]; simp only [mem_insert, mem_singleton, Fin.ext_iff]
            constructor
            · intro h; rcases h with h | h | h | h <;> omega
            · rintro (h | h | h)
              · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
              · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨hu2, h⟩))
          rw [if_pos (Or.inl hu2), hnb,
            Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega),
            Finset.card_insert_of_notMem (by simp only [mem_singleton, Fin.ext_iff]; omega),
            Finset.card_singleton]
        · by_cases hu3 : u.val = 3
          · have hnb : (graphK2bPlusE b hb).neighborFinset u =
                ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (b + 2))) := by
              ext v; rw [mem_nb_k2bPlusE]; simp only [mem_insert, mem_singleton, Fin.ext_iff]
              constructor
              · intro h; rcases h with h | h | h | h <;> omega
              · rintro (h | h | h)
                · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
                · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
                · exact Or.inr (Or.inr (Or.inr ⟨hu3, h⟩))
            rw [if_pos (Or.inr hu3), hnb,
              Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega),
              Finset.card_insert_of_notMem (by simp only [mem_singleton, Fin.ext_iff]; omega),
              Finset.card_singleton]
          · have hnb : (graphK2bPlusE b hb).neighborFinset u =
                ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (b + 2))) := by
              ext v; rw [mem_nb_k2bPlusE]; simp only [mem_insert, mem_singleton, Fin.ext_iff]
              constructor
              · intro h; rcases h with h | h | h | h <;> omega
              · rintro (h | h) <;> exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            rw [if_neg (by omega), hnb,
              Finset.card_insert_of_notMem (by simp only [mem_singleton, Fin.ext_iff]; omega),
              Finset.card_singleton]
    simp_rw [hdeg]
    let S01 : Finset (Fin (b + 2)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    let S23 : Finset (Fin (b + 2)) := {⟨2, by omega⟩, ⟨3, by omega⟩}
    let Srest : Finset (Fin (b + 2)) := Finset.univ.filter (fun u : Fin (b + 2) => 4 ≤ u.val)
    have hpart : (Finset.univ : Finset (Fin (b + 2))) = (S01 ∪ S23) ∪ Srest := by
      ext u; simp only [mem_univ, true_iff, mem_union, S01, S23, Srest, mem_insert, mem_singleton,
        mem_filter, Fin.ext_iff, true_and]
      omega
    have hd1 : Disjoint S01 S23 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [S01, S23, mem_insert, mem_singleton, Fin.ext_iff] at h1 h2; omega
    have hd2 : Disjoint (S01 ∪ S23) Srest := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [mem_union, S01, S23, Srest, mem_insert, mem_singleton, mem_filter, Fin.ext_iff] at h1 h2; omega
    rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
    have hs1 : ∑ u ∈ S01, (if u.val < 2 then b else if u.val = 2 ∨ u.val = 3 then 3 else 2) = ∑ _u ∈ S01, b :=
      Finset.sum_congr rfl fun u hu => by
        simp only [S01, mem_insert, mem_singleton, Fin.ext_iff] at hu; rw [if_pos (by omega)]
    have hs2 : ∑ u ∈ S23, (if u.val < 2 then b else if u.val = 2 ∨ u.val = 3 then 3 else 2) = ∑ _u ∈ S23, 3 :=
      Finset.sum_congr rfl fun u hu => by
        simp only [S23, mem_insert, mem_singleton, Fin.ext_iff] at hu; rw [if_neg (by omega), if_pos (by omega)]
    have hs3 : ∑ u ∈ Srest, (if u.val < 2 then b else if u.val = 2 ∨ u.val = 3 then 3 else 2) = ∑ _u ∈ Srest, 2 :=
      Finset.sum_congr rfl fun u hu => by
        have := (mem_filter.mp hu).2; rw [if_neg (by omega), if_neg (by omega)]
    rw [hs1, hs2, hs3]
    have hc01 : S01.card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp only [mem_singleton, Fin.ext_iff]; omega), Finset.card_singleton]
    have hc23 : S23.card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp only [mem_singleton, Fin.ext_iff]; omega), Finset.card_singleton]
    have hcrest : Srest.card = b - 2 := by
      have hbij : Srest.card = (Finset.univ : Finset (Fin (b - 2))).card :=
        Finset.card_bij (fun u hu => ⟨u.val - 4, by have := (mem_filter.mp hu).2; omega⟩)
          (fun _ _ => mem_univ _)
          (fun u₁ hu₁ u₂ hu₂ h => Fin.ext (by
            have h1 := (mem_filter.mp hu₁).2; have h2 := (mem_filter.mp hu₂).2
            have := congrArg Fin.val h; dsimp at this; omega))
          (fun i _ => ⟨⟨i.val + 4, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
      simpa using hbij
    simp only [Finset.sum_const, smul_eq_mul, hc01, hc23, hcrest]
    omega
  have hhand := (graphK2bPlusE b hb).sum_degrees_eq_twice_card_edges
  omega

private lemma pow_three_ge_nine {d : ℕ} (hd : 2 ≤ d) : 9 ≤ 3 ^ d := by
  calc 9 = 3 ^ 2 := by norm_num
    _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd

private lemma pow_three_odd (d : ℕ) : 3 ^ d % 2 = 1 := by
  induction d with
  | zero => rfl
  | succ k ih => rw [pow_succ]; omega

/-- **Theorem A (`∀ d ≥ 2, ∀ s ≥ 1`):** `PolygonBlowup(𝔽_3^d, s)` contains ZERO rainbow copies
of `K_{2, (3^d - 1)/2} + e` (ZERO repair edges, ZERO `s ≥ s₀` threshold)! -/
theorem polygonBlowup_F3d_no_K2bPlusE (d s : ℕ) (hd : 2 ≤ d) (hs : 1 ≤ s) :
    ¬ HasRainbow (polygonBlowupColoring 3 d s (by decide) hs)
        (graphK2bPlusE ((3 ^ d - 1) / 2) (by have := pow_three_ge_nine hd; omega)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let b := (3 ^ d - 1) / 2
  have h9 : 9 ≤ 3 ^ d := pow_three_ge_nine hd
  have hodd3 : 3 ^ d % 2 = 1 := pow_three_odd d
  have hb_eq : 2 * b + 1 = 3 ^ d := by dsimp [b]; omega
  have hb2 : 2 ≤ b := by omega
  have hb_gt : ((3 - 1) / 2) * 3 ^ (d - 1) < b := by
    have hpow : 3 ^ d = 3 * 3 ^ (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    omega
  intro hrain
  obtain ⟨g, hinj, hdiff_col⟩ := polygonBlowup_edge_injective (by decide) hs (graphK2bPlusE b hb2) hrain
  have hne_sym : ∀ u₁ v₁ u₂ v₂ : Fin (b + 2),
      (graphK2bPlusE b hb2).Adj u₁ v₁ → (graphK2bPlusE b hb2).Adj u₂ v₂ →
      polyColRaw 3 d s (g u₁) (g v₁) = polyColRaw 3 d s (g u₂) (g v₂) →
      (u₁.val = u₂.val ∧ v₁.val = v₂.val) ∨ (u₁.val = v₂.val ∧ v₁.val = u₂.val) := by
    intro u₁ v₁ u₂ v₂ h1 h2 hc
    have hs' := hdiff_col u₁ v₁ u₂ v₂ h1 h2 hc
    rw [Sym2.eq_iff] at hs'
    rcases hs' with ⟨a, b'⟩ | ⟨a, b'⟩
    · exact Or.inl ⟨congrArg Fin.val a, congrArg Fin.val b'⟩
    · exact Or.inr ⟨congrArg Fin.val a, congrArg Fin.val b'⟩
  -- Step 1: Coset-orbit pigeonhole => g(0) = none or g(1) = none!
  have hapex : g ⟨0, by omega⟩ = none ∨ g ⟨1, by omega⟩ = none := by
    have hmod1 : 1 % (b + 2) = 1 := Nat.mod_eq_of_lt (by omega)
    refine K2b_rainbow_hits_apex_0_or_1 (by decide) (by omega) hb_gt g hinj ?_ ?_ ?_
    · intro i j heq
      have h := hne_sym ⟨0, by omega⟩ ⟨i.val + 2, by omega⟩ ⟨1, by omega⟩ ⟨j.val + 2, by omega⟩
        (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩) (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩) heq
      dsimp at h; omega
    · intro i j hij heq
      have h := hne_sym ⟨0, by omega⟩ ⟨i.val + 2, by omega⟩ ⟨0, by omega⟩ ⟨j.val + 2, by omega⟩
        (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩) (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩) heq
      dsimp at h; exact hij (Fin.ext (by omega))
    · intro i j hij heq
      have h := hne_sym ⟨1, by omega⟩ ⟨i.val + 2, by omega⟩ ⟨1, by omega⟩ ⟨j.val + 2, by omega⟩
        (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩) (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩) heq
      dsimp at h; exact hij (Fin.ext (by omega))
  -- Step 2: WLOG g(aV) = none, g(bV) = some (v0, _)
  have hcase : ∀ (aV bV : Fin (b + 2)), aV.val < 2 → bV.val < 2 → aV ≠ bV → g aV = none → False := by
    intro aV bV haV hbV hab hgA
    have hab_v : aV.val ≠ bV.val := fun h => hab (Fin.ext h)
    cases hgB : g bV with
    | none => exact hab (hinj (hgA.trans hgB.symm))
    | some pv =>
      let v0 := pv.1
      have hgi_ne : ∀ i : Fin b, g ⟨i.val + 2, by omega⟩ ≠ none := fun i h => by
        have := congrArg Fin.val (hinj (hgA.trans h.symm)); dsimp at this; omega
      let y : Fin b → FpVec 3 d := fun i =>
        match g ⟨i.val + 2, by omega⟩ with
        | none => 0
        | some px => px.1 - v0
      have hcol_a : ∀ i : Fin b, polyColRaw 3 d s (g aV) (g ⟨i.val + 2, by omega⟩) =
          (y i + y i) + (v0 + v0) := fun i => by
        have hne := hgi_ne i
        cases hgi : g ⟨i.val + 2, by omega⟩ with
        | none => exact (hne hgi).elim
        | some px => simp only [hgA, hgi, polyColRaw, y]; funext k; simp; ring
      have hcol_b : ∀ i : Fin b, polyColRaw 3 d s (g bV) (g ⟨i.val + 2, by omega⟩) =
          y i + (v0 + v0) := fun i => by
        have hne := hgi_ne i
        cases hgi : g ⟨i.val + 2, by omega⟩ with
        | none => exact (hne hgi).elim
        | some px => simp only [hgB, hgi, polyColRaw, y]; funext k; simp; ring
      have hcol_e : polyColRaw 3 d s (g ⟨2, by omega⟩) (g ⟨3, by omega⟩) =
          (y ⟨0, by omega⟩ + y ⟨1, by omega⟩) + (v0 + v0) := by
        have hne0 := hgi_ne ⟨0, by omega⟩; have hne1 := hgi_ne ⟨1, by omega⟩
        cases hg2 : g ⟨2, by omega⟩ with
        | none => exact (hne0 hg2).elim
        | some p2 =>
          cases hg3 : g ⟨3, by omega⟩ with
          | none => exact (hne1 hg3).elim
          | some p3 =>
            have hy0 : y ⟨0, by omega⟩ = p2.1 - v0 := by simp [y, hg2]
            have hy1 : y ⟨1, by omega⟩ = p3.1 - v0 := by simp [y, hg3]
            simp only [polyColRaw, hy0, hy1]; funext k; simp; ring
      have hy_ne0 : ∀ i : Fin b, y i ≠ 0 := fun i hz => by
        have hc : polyColRaw 3 d s (g aV) (g ⟨i.val + 2, by omega⟩) =
            polyColRaw 3 d s (g bV) (g ⟨i.val + 2, by omega⟩) := by
          rw [hcol_a i, hcol_b i, hz]; simp
        have h := hne_sym aV ⟨i.val + 2, by omega⟩ bV ⟨i.val + 2, by omega⟩
          (Or.inl ⟨haV, by dsimp; omega⟩) (Or.inl ⟨hbV, by dsimp; omega⟩) hc
        dsimp at h; omega
      let S_a : Finset (FpVec 3 d) := Finset.univ.image (fun i : Fin b => y i + y i)
      let S_b : Finset (FpVec 3 d) := Finset.univ.image y
      have hdisj_ab : Disjoint S_a S_b := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        rcases mem_image.mp hz1 with ⟨i, _, rfl⟩
        rcases mem_image.mp hz2 with ⟨j, _, hj⟩
        have hc : polyColRaw 3 d s (g aV) (g ⟨i.val + 2, by omega⟩) =
            polyColRaw 3 d s (g bV) (g ⟨j.val + 2, by omega⟩) := by
          rw [hcol_a i, hcol_b j, hj]
        have h := hne_sym aV ⟨i.val + 2, by omega⟩ bV ⟨j.val + 2, by omega⟩
          (Or.inl ⟨haV, by dsimp; omega⟩) (Or.inl ⟨hbV, by dsimp; omega⟩) hc
        dsimp at h; omega
      have hSa_card : S_a.card = b := by
        rw [Finset.card_image_of_injective]; · simp
        · intro i j hij
          dsimp only at hij
          have hc : polyColRaw 3 d s (g aV) (g ⟨i.val + 2, by omega⟩) =
              polyColRaw 3 d s (g aV) (g ⟨j.val + 2, by omega⟩) := by
            rw [hcol_a i, hcol_a j, hij]
          have h := hne_sym aV ⟨i.val + 2, by omega⟩ aV ⟨j.val + 2, by omega⟩
            (Or.inl ⟨haV, by dsimp; omega⟩) (Or.inl ⟨haV, by dsimp; omega⟩) hc
          dsimp at h; exact Fin.ext (by omega)
      have hSb_card : S_b.card = b := by
        rw [Finset.card_image_of_injective]; · simp
        · intro i j hij
          have hc : polyColRaw 3 d s (g bV) (g ⟨i.val + 2, by omega⟩) =
              polyColRaw 3 d s (g bV) (g ⟨j.val + 2, by omega⟩) := by
            rw [hcol_b i, hcol_b j, hij]
          have h := hne_sym bV ⟨i.val + 2, by omega⟩ bV ⟨j.val + 2, by omega⟩
            (Or.inl ⟨hbV, by dsimp; omega⟩) (Or.inl ⟨hbV, by dsimp; omega⟩) hc
          dsimp at h; exact Fin.ext (by omega)
      have hS_sub : S_a ∪ S_b ⊆ Finset.univ.erase 0 := by
        intro z hz; refine mem_erase.mpr ⟨?_, mem_univ _⟩
        rcases mem_union.mp hz with hz1 | hz2
        · rcases mem_image.mp hz1 with ⟨i, _, rfl⟩
          intro h2z; exact hy_ne0 i ((smul_two_eq_zero_iff (by decide)).mp h2z)
        · rcases mem_image.mp hz2 with ⟨i, _, rfl⟩; exact hy_ne0 i
      have hS_eq : S_a ∪ S_b = Finset.univ.erase 0 := by
        refine Finset.eq_of_subset_of_card_le hS_sub ?_
        rw [Finset.card_union_of_disjoint hdisj_ab, hSa_card, hSb_card,
          Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, card_FpVec]
        omega
      have hze_not_mem : y ⟨0, by omega⟩ + y ⟨1, by omega⟩ ∉ S_a ∪ S_b := by
        intro hm
        rcases mem_union.mp hm with h1 | h2
        · rcases mem_image.mp h1 with ⟨i, _, hi⟩
          have hc : polyColRaw 3 d s (g ⟨2, by omega⟩) (g ⟨3, by omega⟩) =
              polyColRaw 3 d s (g aV) (g ⟨i.val + 2, by omega⟩) := by
            rw [hcol_e, hcol_a i, hi]
          have h := hne_sym ⟨2, by omega⟩ ⟨3, by omega⟩ aV ⟨i.val + 2, by omega⟩
            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inl ⟨haV, by dsimp; omega⟩) hc
          dsimp at h; omega
        · rcases mem_image.mp h2 with ⟨i, _, hi⟩
          have hc : polyColRaw 3 d s (g ⟨2, by omega⟩) (g ⟨3, by omega⟩) =
              polyColRaw 3 d s (g bV) (g ⟨i.val + 2, by omega⟩) := by
            rw [hcol_e, hcol_b i, hi]
          have h := hne_sym ⟨2, by omega⟩ ⟨3, by omega⟩ bV ⟨i.val + 2, by omega⟩
            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inl ⟨hbV, by dsimp; omega⟩) hc
          dsimp at h; omega
      rw [hS_eq] at hze_not_mem
      have hze0 : y ⟨0, by omega⟩ + y ⟨1, by omega⟩ = 0 := by
        by_contra hnz; exact hze_not_mem (mem_erase.mpr ⟨hnz, mem_univ _⟩)
      have hy1_eq : y ⟨1, by omega⟩ = y ⟨0, by omega⟩ + y ⟨0, by omega⟩ := by
        funext k
        have hk : y ⟨0, by omega⟩ k + y ⟨1, by omega⟩ k = 0 := congrFun hze0 k
        have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
        have hs : y ⟨0, by omega⟩ k + (y ⟨0, by omega⟩ k + y ⟨0, by omega⟩ k) = 0 := by
          calc y ⟨0, by omega⟩ k + (y ⟨0, by omega⟩ k + y ⟨0, by omega⟩ k)
              = (3 : ZMod 3) * y ⟨0, by omega⟩ k := by ring
            _ = 0 := by rw [h3, zero_mul]
        exact (eq_neg_of_add_eq_zero_right hk).trans (eq_neg_of_add_eq_zero_right hs).symm
      have hcoll : polyColRaw 3 d s (g aV) (g ⟨2, by omega⟩) =
          polyColRaw 3 d s (g bV) (g ⟨3, by omega⟩) := by
        rw [hcol_a ⟨0, by omega⟩, hcol_b ⟨1, by omega⟩, hy1_eq]
      have h := hne_sym aV ⟨2, by omega⟩ bV ⟨3, by omega⟩
        (Or.inl ⟨haV, by dsimp; omega⟩) (Or.inl ⟨hbV, by dsimp; omega⟩) hcoll
      dsimp at h; omega
  have hmod1_end : 1 % (b + 2) = 1 := Nat.mod_eq_of_lt (by omega)
  rcases hapex with h0 | h1
  · exact hcase ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      (Fin.ne_of_val_ne (by dsimp; omega)) h0
  · exact hcase ⟨1, by omega⟩ ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      (Fin.ne_of_val_ne (by dsimp; omega)) h1

/-- **Infinite Disproof Family (`∀ d ≥ 2`):** `¬ HasBalancedRainbowProperty (K_{2, (3^d - 1)/2} + e)`. -/
theorem not_hasBalancedRainbowProperty_K2bPlusE_F3d (d : ℕ) (hd : 2 ≤ d) :
    ¬ HasBalancedRainbowProperty
        (graphK2bPlusE ((3 ^ d - 1) / 2) (by have := pow_three_ge_nine hd; omega)) := by
  rintro ⟨t₀, ht₀⟩
  let b := (3 ^ d - 1) / 2
  have h9 : 9 ≤ 3 ^ d := pow_three_ge_nine hd
  have hodd3 : 3 ^ d % 2 = 1 := pow_three_odd d
  have hb2 : 2 ≤ b := by dsimp [b]; omega
  have he : (graphK2bPlusE b hb2).edgeFinset.card = 3 ^ d := by
    rw [card_edges_graphK2bPlusE b hb2]; omega
  let s := max t₀ 1
  have hcs := ht₀ s (le_max_left _ _) (castBC he.symm (polygonBlowupColoring 3 d s (by decide) (le_max_right _ _)))
  rw [hasRainbow_castBC] at hcs
  exact polygonBlowup_F3d_no_K2bPlusE d s hd (le_max_right _ _) hcs

/-- `FormalConjectures` bridge for `K_{2, (3^d - 1)/2} + e` (`∀ d ≥ 2`). -/
theorem fc_not_hasBalancedRainbowProperty_K2bPlusE_F3d (d : ℕ) (hd : 2 ≤ d) :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty
        (graphK2bPlusE ((3 ^ d - 1) / 2) (by have := pow_three_ge_nine hd; omega)) := by
  rw [← Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc _
    (by rw [card_edges_graphK2bPlusE]; omega)]
  exact not_hasBalancedRainbowProperty_K2bPlusE_F3d d hd

/-- Concrete `m = 9` planar treewidth-2 counterexample: `K_{2,4} + e`. -/
theorem not_hasBalancedRainbowProperty_K24_plus_e :
    ¬ HasBalancedRainbowProperty (graphK2bPlusE 4 (by omega)) :=
  not_hasBalancedRainbowProperty_K2bPlusE_F3d 2 (by omega)

/-- `FormalConjectures` bridge for `K_{2,4} + e` (`m = 9`). -/
theorem fc_not_hasBalancedRainbowProperty_K24_plus_e :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphK2bPlusE 4 (by omega)) :=
  fc_not_hasBalancedRainbowProperty_K2bPlusE_F3d 2 (by omega)

/-! ### 4. Theorem B: Second 9-Edge Planar / 2-Degenerate Counterexample `G_{9,b}` (`∀ s ≥ 1`) -/

private def g9bAdjBool (u v : Fin 6) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 | 0, 3 | 3, 0 | 0, 4 | 4, 0 | 0, 5 | 5, 0
  | 1, 2 | 2, 1 | 1, 5 | 5, 1 | 2, 3 | 3, 2 | 2, 5 | 5, 2
  | 3, 4 | 4, 3 => true
  | _, _ => false

/-- `G_{9,b}` (`v = 6, e = 9`, degs `(4,3,3,3,2,3)`): `W_4` with a `K_3` ear on `(0, 3)`.
Edges: `(0,1),(0,3),(0,4),(0,5),(1,2),(1,5),(2,3),(2,5),(3,4)`. -/
def graphG9b : SimpleGraph (Fin 6) where
  Adj u v := g9bAdjBool u v = true
  symm := ⟨fun u v => by fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u => by fin_cases u <;> decide⟩

instance : DecidableRel graphG9b.Adj := fun u v =>
  inferInstanceAs (Decidable (g9bAdjBool u v = true))

private lemma deg_graphG9b (u : Fin 6) : graphG9b.degree u =
    (match u.val with | 0 => 4 | 4 => 2 | _ => 3) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  fin_cases u <;> decide

theorem card_edges_graphG9b : graphG9b.edgeFinset.card = 9 := by
  have h := graphG9b.sum_degrees_eq_twice_card_edges
  simp_rw [deg_graphG9b] at h
  have : ∑ u : Fin 6, (match u.val with | 0 => 4 | 4 => 2 | _ => 3) = 18 := by decide
  omega

private lemma z3_eq_of_add_two {d : ℕ} {x y : FpVec 3 d} (h : x + (y + y) = 0) : x = y := by
  funext k
  have hk : x k + (y k + y k) = 0 := congrFun h k
  have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  have hy : y k + (y k + y k) = 0 := by
    calc y k + (y k + y k) = (3 : ZMod 3) * y k := by ring
      _ = 0 := by rw [h3, zero_mul]
  exact add_right_cancel (hk.trans hy.symm)

private lemma z3_add_self_eq_neg (x : ZMod 3) : x + x = -x := by
  have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  have h : x + (x + x) = 0 := by
    calc x + (x + x) = (3 : ZMod 3) * x := by ring
      _ = 0 := by rw [h3, zero_mul]
  exact (eq_neg_of_add_eq_zero_right h)

private lemma z3_mul_inv_cancel {x : ZMod 3} (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact mul_inv_cancel₀ hx

private lemma z3_eq_zero_of_mul_ne {x y : ZMod 3} (hx : x ≠ 0) (h : x * y = 0) : y = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (mul_eq_zero.mp h).resolve_left hx

/-- Pure-algebraic proof of the `u₀ = 2` apex case for `G_{9,b}` over `𝔽_3^2`. -/
private lemma G9b_apex2_no_rainbow (a b c d : FpVec 3 2)
    (hsurj : Function.Injective (fun e : Fin 9 =>
      match e.val with
      | 0 => a + b | 1 => a + c | 2 => (a + a) + b + c + d | 3 => a + d
      | 4 => b + b | 5 => b + d | 6 => c + c | 7 => d + d
      | _ => a + b + (c + c) + d)) : False := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let col : Fin 9 → FpVec 3 2 := fun e =>
    match e.val with
    | 0 => a + b | 1 => a + c | 2 => (a + a) + b + c + d | 3 => a + d
    | 4 => b + b | 5 => b + d | 6 => c + c | 7 => d + d
    | _ => a + b + (c + c) + d
  have hc0 : col 0 = a + b := rfl
  have hc1 : col 1 = a + c := rfl
  have hc2 : col 2 = (a + a) + b + c + d := rfl
  have hc3 : col 3 = a + d := rfl
  have hc4 : col 4 = b + b := rfl
  have hc5 : col 5 = b + d := rfl
  have hc7 : col 7 = d + d := rfl
  have hc8 : col 8 = a + b + (c + c) + d := rfl
  have h1ne : ∀ i j : Fin 9, i ≠ j → col i ≠ col j := fun i j hne hc => hne (hsurj hc)
  have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  let shift := b + d
  let e1 := b - d
  let e2 := a - c
  have he1_ne : e1 ≠ 0 := fun h => h1ne 4 7 (by decide) (by
    have hbd : b = d := sub_eq_zero.mp h; simp [col, hbd])
  have he2_ne : e2 ≠ 0 := fun h => h1ne 1 6 (by decide) (by
    have hac : a = c := sub_eq_zero.mp h; simp [col, hac])
  let det : FpVec 3 2 → FpVec 3 2 → ZMod 3 := fun x y => x 0 * y 1 - x 1 * y 0
  have hdet_ne : det e1 e2 ≠ 0 := by
    intro hd0
    -- Either e2 = e1 or e2 = -e1 in F_3^2 (check all 9 values of e1!)
    have hcases : e2 = e1 ∨ e2 = -e1 := by
      have hi : e1 0 ≠ 0 ∨ e1 1 ≠ 0 := by
        by_contra h; push Not at h; exact he1_ne (funext fun i => by fin_cases i <;> tauto)
      have hcol_e : ∃ r : ZMod 3, e2 = r • e1 := by
        rcases hi with h0 | h1
        · refine ⟨e2 0 * (e1 0)⁻¹, funext fun i => ?_⟩
          fin_cases i
          · change e2 0 = (e2 0 * (e1 0)⁻¹) * e1 0
            rw [mul_assoc, inv_mul_cancel₀ h0, mul_one]
          · simp only [Pi.smul_apply, smul_eq_mul]
            have hdet' : e1 0 * e2 1 = e1 1 * e2 0 := sub_eq_zero.mp hd0
            have hsub0 : e1 0 * (e2 1 - e2 0 * (e1 0)⁻¹ * e1 1) = 0 := by
              calc e1 0 * (e2 1 - e2 0 * (e1 0)⁻¹ * e1 1)
                  = e1 0 * e2 1 - (e1 0 * (e1 0)⁻¹) * (e1 1 * e2 0) := by ring
                _ = e1 0 * e2 1 - 1 * (e1 1 * e2 0) := by rw [z3_mul_inv_cancel h0]
                _ = 0 := by rw [one_mul, hdet', sub_self]
            exact sub_eq_zero.mp (z3_eq_zero_of_mul_ne h0 hsub0)
        · refine ⟨e2 1 * (e1 1)⁻¹, funext fun i => ?_⟩
          fin_cases i
          · simp only [Pi.smul_apply, smul_eq_mul]
            have hdet' : e1 0 * e2 1 = e1 1 * e2 0 := sub_eq_zero.mp hd0
            have hsub0 : e1 1 * (e2 0 - e2 1 * (e1 1)⁻¹ * e1 0) = 0 := by
              calc e1 1 * (e2 0 - e2 1 * (e1 1)⁻¹ * e1 0)
                  = e1 1 * e2 0 - (e1 1 * (e1 1)⁻¹) * (e1 0 * e2 1) := by ring
                _ = e1 1 * e2 0 - 1 * (e1 0 * e2 1) := by rw [z3_mul_inv_cancel h1]
                _ = 0 := by rw [one_mul, hdet', sub_self]
            exact sub_eq_zero.mp (z3_eq_zero_of_mul_ne h1 hsub0)
          · change e2 1 = (e2 1 * (e1 1)⁻¹) * e1 1
            rw [mul_assoc, inv_mul_cancel₀ h1, mul_one]
      rcases hcol_e with ⟨r, hr⟩
      fin_cases r
      · exact (he2_ne (by rw [hr]; funext k; change (0 : ZMod 3) * e1 k = 0; simp)).elim
      · exact Or.inl (by rw [hr]; funext k; change (1 : ZMod 3) * e1 k = e1 k; simp)
      · exact Or.inr (by
          rw [hr]; funext k
          change (2 : ZMod 3) * e1 k = -e1 k
          rw [two_mul]; exact z3_add_self_eq_neg (e1 k))
    have h5 : ({col 2, col 4, col 5, col 7, col 8} : Finset (FpVec 3 2)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨h1ne 2 4 (by decide), h1ne 2 5 (by decide), h1ne 2 7 (by decide), h1ne 2 8 (by decide)⟩),
          Finset.card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨h1ne 4 5 (by decide), h1ne 4 7 (by decide), h1ne 4 8 (by decide)⟩),
          Finset.card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨h1ne 5 7 (by decide), h1ne 5 8 (by decide)⟩),
          Finset.card_insert_of_notMem (by
            simp only [mem_singleton]; exact h1ne 7 8 (by decide)),
          Finset.card_singleton]
    have hle3 : ({shift, shift + e1, shift - e1} : Finset (FpVec 3 2)).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    have hsub_line : ({col 2, col 4, col 5, col 7, col 8} : Finset (FpVec 3 2)) ⊆
        ({shift, shift + e1, shift - e1} : Finset (FpVec 3 2)) := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hcases with heq | heq <;> rcases hz with rfl | rfl | rfl | rfl | rfl
      · right; right; rw [hc2]; funext k; have hk := congrFun heq k
        simp only [shift, e1, e2, Pi.add_apply, Pi.sub_apply] at hk ⊢
        calc a k + a k + b k + c k + d k = (b k + d k) - (a k - c k) + (3 : ZMod 3) * a k := by ring
          _ = (b k + d k) - (b k - d k) := by rw [hk, h3, zero_mul, add_zero]
      · right; left; rw [hc4]; funext k; simp only [shift, e1, Pi.add_apply, Pi.sub_apply]; ring
      · left; rw [hc5]
      · right; right; rw [hc7]; funext k; simp only [shift, e1, Pi.add_apply, Pi.sub_apply]; ring
      · right; left; rw [hc8]; funext k; have hk := congrFun heq k
        simp only [shift, e1, e2, Pi.add_apply, Pi.sub_apply] at hk ⊢
        calc a k + b k + (c k + c k) + d k = (b k + d k) + (a k - c k) + (3 : ZMod 3) * c k := by ring
          _ = (b k + d k) + (b k - d k) := by rw [hk, h3, zero_mul, add_zero]
      · right; left; rw [hc2]; funext k; have hk := congrFun heq k
        simp only [shift, e1, e2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hk ⊢
        calc a k + a k + b k + c k + d k = (b k + d k) - (a k - c k) + (3 : ZMod 3) * a k := by ring
          _ = (b k + d k) + (b k - d k) := by rw [hk, h3, zero_mul, add_zero, sub_neg_eq_add]
      · right; left; rw [hc4]; funext k; simp only [shift, e1, Pi.add_apply, Pi.sub_apply]; ring
      · left; rw [hc5]
      · right; right; rw [hc7]; funext k; simp only [shift, e1, Pi.add_apply, Pi.sub_apply]; ring
      · right; right; rw [hc8]; funext k; have hk := congrFun heq k
        simp only [shift, e1, e2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hk ⊢
        calc a k + b k + (c k + c k) + d k = (b k + d k) + (a k - c k) + (3 : ZMod 3) * c k := by ring
          _ = (b k + d k) - (b k - d k) := by rw [hk, h3, zero_mul, add_zero, ← sub_eq_add_neg]
    have h5le3 := Finset.card_le_card hsub_line
    omega
  -- Now det(e1, e2) ≠ 0! Define φ(x) = det(x - shift, e2) * (det e1 e2)⁻¹
  let φ : FpVec 3 2 → ZMod 3 := fun x => det (x - shift) e2 * (det e1 e2)⁻¹
  have hφ_col2 : φ (col 2) = 0 := by
    have h2 : col 2 - shift = -e2 := by
      rw [hc2]; funext k; simp only [shift, e2, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
      calc a k + a k + b k + c k + d k - (b k + d k)
          = -(a k - c k) + (3 : ZMod 3) * a k := by ring
        _ = -(a k - c k) := by rw [h3, zero_mul, add_zero]
    simp only [φ, h2]
    have : det (-e2) e2 = 0 := by simp only [det, Pi.neg_apply]; ring
    rw [this, zero_mul]
  have hφ_col5 : φ (col 5) = 0 := by
    have : col 5 = shift := hc5
    simp only [φ, this, sub_self]; simp [det]
  have hφ_col8 : φ (col 8) = 0 := by
    have h8 : col 8 - shift = e2 := by
      rw [hc8]; funext k; simp only [shift, e2, Pi.sub_apply, Pi.add_apply]
      calc a k + b k + (c k + c k) + d k - (b k + d k)
          = (a k - c k) + (3 : ZMod 3) * c k := by ring
        _ = a k - c k := by rw [h3, zero_mul, add_zero]
    simp only [φ, h8]
    have : det e2 e2 = 0 := by simp only [det]; ring
    rw [this, zero_mul]
  have h3_zero : (Finset.univ.filter (fun x : FpVec 3 2 => φ x = 0)).card = 3 := by
    have hbij : (Finset.univ.filter (fun x : FpVec 3 2 => φ x = 0)).card =
        (Finset.univ : Finset (ZMod 3)).card := by
      refine Finset.card_bij (fun x _ => -(det (x - shift) e1)) (fun _ _ => mem_univ _) ?_ ?_
      · intro x₁ hx₁ x₂ hx₂ hd1
        have h01 : det (x₁ - shift) e2 = 0 :=
          (mul_eq_zero.mp (mem_filter.mp hx₁).2).resolve_right (inv_ne_zero hdet_ne)
        have h02 : det (x₂ - shift) e2 = 0 :=
          (mul_eq_zero.mp (mem_filter.mp hx₂).2).resolve_right (inv_ne_zero hdet_ne)
        have hd1' : det (x₁ - shift) e1 = det (x₂ - shift) e1 := neg_injective hd1
        have hlin1 : det (x₁ - x₂) e2 = 0 := by
          have : det (x₁ - x₂) e2 = det (x₁ - shift) e2 - det (x₂ - shift) e2 := by
            simp only [det, Pi.sub_apply]; ring
          rw [this, h01, h02, sub_self]
        have hlin2 : det (x₁ - x₂) e1 = 0 := by
          have : det (x₁ - x₂) e1 = det (x₁ - shift) e1 - det (x₂ - shift) e1 := by
            simp only [det, Pi.sub_apply]; ring
          rw [this, hd1', sub_self]
        funext k
        fin_cases k
        · have h0 : det e1 e2 * (x₁ - x₂) 0 = 0 := by
            calc det e1 e2 * (x₁ - x₂) 0
                = e1 0 * det (x₁ - x₂) e2 - e2 0 * det (x₁ - x₂) e1 := by simp only [det]; ring
              _ = 0 := by rw [hlin1, hlin2]; ring
          exact sub_eq_zero.mp (z3_eq_zero_of_mul_ne hdet_ne h0)
        · have h1 : det e1 e2 * (x₁ - x₂) 1 = 0 := by
            calc det e1 e2 * (x₁ - x₂) 1
                = e1 1 * det (x₁ - x₂) e2 - e2 1 * det (x₁ - x₂) e1 := by simp only [det]; ring
              _ = 0 := by rw [hlin1, hlin2]; ring
          exact sub_eq_zero.mp (z3_eq_zero_of_mul_ne hdet_ne h1)
      · intro r _
        refine ⟨shift + (r * (det e1 e2)⁻¹) • e2, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and, φ, add_sub_cancel_left]
          have : det ((r * (det e1 e2)⁻¹) • e2) e2 = 0 := by
            simp only [det, Pi.smul_apply, smul_eq_mul]; ring
          rw [this, zero_mul]
        · simp only [add_sub_cancel_left, det, Pi.smul_apply, smul_eq_mul]
          calc -(r * (det e1 e2)⁻¹ * e2 0 * e1 1 - r * (det e1 e2)⁻¹ * e2 1 * e1 0)
              = r * ((e1 0 * e2 1 - e1 1 * e2 0) * (det e1 e2)⁻¹) := by ring
            _ = r * (det e1 e2 * (det e1 e2)⁻¹) := rfl
            _ = r := by rw [z3_mul_inv_cancel hdet_ne, mul_one]
    simpa [ZMod.card] using hbij
  have hzero_set : ({col 2, col 5, col 8} : Finset (FpVec 3 2)) =
      Finset.univ.filter (fun x : FpVec 3 2 => φ x = 0) :=
    Finset.eq_of_subset_of_card_le
      (fun x hx => by
        simp only [mem_insert, mem_singleton] at hx
        exact mem_filter.mpr ⟨mem_univ _, by
          rcases hx with rfl | rfl | rfl
          · exact hφ_col2
          · exact hφ_col5
          · exact hφ_col8⟩)
      (by
        rw [h3_zero,
            Finset.card_insert_of_notMem (by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨h1ne 2 5 (by decide), h1ne 2 8 (by decide)⟩),
            Finset.card_insert_of_notMem (by
              simp only [mem_singleton]; exact h1ne 5 8 (by decide)),
            Finset.card_singleton])
  have hne_of_not258 : ∀ i : Fin 9, i ≠ 2 → i ≠ 5 → i ≠ 8 → φ (col i) ≠ 0 := by
    intro i h2 h5 h8 h0
    have hm : col i ∈ ({col 2, col 5, col 8} : Finset (FpVec 3 2)) :=
      hzero_set.symm ▸ mem_filter.mpr ⟨mem_univ _, h0⟩
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with hm | hm | hm
    · exact h2 (hsurj hm)
    · exact h5 (hsurj hm)
    · exact h8 (hsurj hm)
  have hne_0 := hne_of_not258 0 (by decide) (by decide) (by decide)
  have hne_1 := hne_of_not258 1 (by decide) (by decide) (by decide)
  have hne_3 := hne_of_not258 3 (by decide) (by decide) (by decide)
  set s0 := φ (col 3)
  have h0_eq : φ (col 0) = s0 + 1 := by
    have : col 0 - shift = (col 3 - shift) + e1 := by
      rw [hc0, hc3]; funext k; simp only [shift, e1, Pi.sub_apply, Pi.add_apply]; ring
    simp only [φ, s0, this]
    have hadd : det ((col 3 - shift) + e1) e2 = det (col 3 - shift) e2 + det e1 e2 := by
      simp only [det, Pi.add_apply]; ring
    rw [hadd, add_mul, z3_mul_inv_cancel hdet_ne]
  have h1_eq : φ (col 1) = s0 + s0 + 1 := by
    have : col 1 - shift = ((col 3 - shift) + (col 3 - shift)) + e1 - e2 := by
      rw [hc1, hc3]; funext k; simp only [shift, e1, e2, Pi.sub_apply, Pi.add_apply]; ring
    simp only [φ, s0, this]
    have hlin : det (((col 3 - shift) + (col 3 - shift)) + e1 - e2) e2 =
        det (col 3 - shift) e2 + det (col 3 - shift) e2 + det e1 e2 := by
      simp only [det, Pi.add_apply, Pi.sub_apply]; ring
    rw [hlin, add_mul, add_mul, z3_mul_inv_cancel hdet_ne]
  rw [h0_eq] at hne_0; rw [h1_eq] at hne_1
  have hz3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by
    intro x
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hz3 s0 with hs0 | hs0 | hs0 <;> rw [hs0] at hne_3 hne_0 hne_1
  · exact hne_3 rfl
  · exact hne_1 (by calc (1 : ZMod 3) + 1 + 1 = 3 := by ring
      _ = 0 := h3)
  · exact hne_0 (by calc (2 : ZMod 3) + 1 = 3 := by ring
      _ = 0 := h3)

/-- **Theorem B (`∀ s ≥ 1`):** `PolygonBlowup(𝔽_3^2, s)` contains ZERO rainbow copies of `G_{9,b}`! -/
theorem polygonBlowup_F32_no_G9b (s : ℕ) (hs : 1 ≤ s) :
    ¬ HasRainbow (polygonBlowupColoring 3 2 s (by decide) hs) graphG9b := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro hrain
  obtain ⟨g, hinj, hdiff_col⟩ := polygonBlowup_edge_injective (by decide) hs graphG9b hrain
  let edgeList : Fin 9 → Fin 6 × Fin 6
    | 0 => (0, 1) | 1 => (0, 3) | 2 => (0, 4) | 3 => (0, 5)
    | 4 => (1, 2) | 5 => (1, 5) | 6 => (2, 3) | 7 => (2, 5) | 8 => (3, 4)
  let edgeCol : Fin 9 → FpVec 3 2 := fun i => polyColRaw 3 2 s (g (edgeList i).1) (g (edgeList i).2)
  have hcol_inj : Function.Injective edgeCol := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (
      exfalso
      have hs' := hdiff_col _ _ _ _ (by decide) (by decide) hij
      revert hs'; decide)
  have hsum_zero : ∑ i : Fin 9, edgeCol i = 0 := by
    have himg : Finset.univ.image edgeCol = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        rw [Finset.card_image_of_injective _ hcol_inj, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, card_FpVec]; norm_num)
    calc ∑ i : Fin 9, edgeCol i
        = ∑ x ∈ Finset.univ.image edgeCol, x :=
          (Finset.sum_image (f := id) (fun a _ b _ h => hcol_inj h)).symm
      _ = ∑ x : FpVec 3 2, x := by rw [himg]
      _ = 0 := sum_univ_fpVec_eq_zero (by decide)
  have hsum_expanded :
      polyColRaw 3 2 s (g 0) (g 1) + polyColRaw 3 2 s (g 0) (g 3) +
      polyColRaw 3 2 s (g 0) (g 4) + polyColRaw 3 2 s (g 0) (g 5) +
      polyColRaw 3 2 s (g 1) (g 2) + polyColRaw 3 2 s (g 1) (g 5) +
      polyColRaw 3 2 s (g 2) (g 3) + polyColRaw 3 2 s (g 2) (g 5) +
      polyColRaw 3 2 s (g 3) (g 4) = 0 := by
    have hexp : ∑ i : Fin 9, edgeCol i =
        edgeCol 0 + edgeCol 1 + edgeCol 2 + edgeCol 3 + edgeCol 4 +
        edgeCol 5 + edgeCol 6 + edgeCol 7 + edgeCol 8 := by
      simp [Fin.sum_univ_succ]; abel
    rw [hexp] at hsum_zero; exact hsum_zero
  have hne_pair : ∀ (u₁ v₁ u₂ v₂ : Fin 6), graphG9b.Adj u₁ v₁ → graphG9b.Adj u₂ v₂ →
      s(u₁, v₁) ≠ s(u₂, v₂) → polyColRaw 3 2 s (g u₁) (g v₁) ≠ polyColRaw 3 2 s (g u₂) (g v₂) :=
    fun u₁ v₁ u₂ v₂ h1 h2 hne hc => hne (hdiff_col u₁ v₁ u₂ v₂ h1 h2 hc)
  have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  by_cases hex : ∃ u : Fin 6, g u = none
  · rcases hex with ⟨u0, hu0⟩
    have hother : ∀ u : Fin 6, u ≠ u0 → ∃ px, g u = some px := fun u hne => by
      cases hgu : g u with
      | none => exact (hne (hinj (hgu.trans hu0.symm))).elim
      | some px => exact ⟨px, rfl⟩
    fin_cases u0
    · obtain ⟨p1, hg1⟩ := hother 1 (by decide)
      obtain ⟨p2, hg2⟩ := hother 2 (by decide)
      obtain ⟨p3, hg3⟩ := hother 3 (by decide)
      obtain ⟨p4, hg4⟩ := hother 4 (by decide)
      obtain ⟨p5, hg5⟩ := hother 5 (by decide)
      change g 0 = none at hu0
      rw [hu0, hg1, hg2, hg3, hg4, hg5] at hsum_expanded
      have h15_eq : p1.1 + p5.1 = p3.1 + p3.1 := by
        funext k; have hk := congrFun hsum_expanded k
        simp only [polyColRaw, Pi.add_apply, Pi.zero_apply] at hk ⊢
        calc p1.1 k + p5.1 k
            = (p1.1 k + p1.1 k + (p3.1 k + p3.1 k) + (p4.1 k + p4.1 k) + (p5.1 k + p5.1 k) +
               (p1.1 k + p2.1 k) + (p1.1 k + p5.1 k) + (p2.1 k + p3.1 k) + (p2.1 k + p5.1 k) +
               (p3.1 k + p4.1 k)) - (3 : ZMod 3) * (p1.1 k + p2.1 k + p3.1 k + p4.1 k + p5.1 k) +
              (p3.1 k + p3.1 k) - (3 : ZMod 3) * p3.1 k := by ring
          _ = p3.1 k + p3.1 k := by rw [hk, h3]; ring
      exact hne_pair 1 5 0 3 (by decide) (by decide) (by decide) (by rw [hg1, hg5, hu0, hg3]; exact h15_eq)
    · obtain ⟨p0, hg0⟩ := hother 0 (by decide)
      obtain ⟨p2, hg2⟩ := hother 2 (by decide)
      obtain ⟨p3, hg3⟩ := hother 3 (by decide)
      obtain ⟨p4, hg4⟩ := hother 4 (by decide)
      obtain ⟨p5, hg5⟩ := hother 5 (by decide)
      change g 1 = none at hu0
      rw [hg0, hu0, hg2, hg3, hg4, hg5] at hsum_expanded
      have hlin : p2.1 + p5.1 = p0.1 + p4.1 := by
        funext k; have hk := congrFun hsum_expanded k
        simp only [polyColRaw, Pi.add_apply, Pi.zero_apply] at hk ⊢
        calc p2.1 k + p5.1 k
            = (p0.1 k + p0.1 k + (p0.1 k + p3.1 k) + (p0.1 k + p4.1 k) + (p0.1 k + p5.1 k) +
               (p2.1 k + p2.1 k) + (p5.1 k + p5.1 k) + (p2.1 k + p3.1 k) + (p2.1 k + p5.1 k) +
               (p3.1 k + p4.1 k)) - (3 : ZMod 3) * (2 * p0.1 k + p2.1 k + p3.1 k + p4.1 k + p5.1 k) +
              (p0.1 k + p4.1 k) := by ring
          _ = p0.1 k + p4.1 k := by rw [hk, h3]; ring
      exact hne_pair 2 5 0 4 (by decide) (by decide) (by decide) (by rw [hg2, hg5, hg0, hg4]; exact hlin)
    · obtain ⟨p0, hg0⟩ := hother 0 (by decide)
      obtain ⟨p1, hg1⟩ := hother 1 (by decide)
      obtain ⟨p3, hg3⟩ := hother 3 (by decide)
      obtain ⟨p4, hg4⟩ := hother 4 (by decide)
      obtain ⟨p5, hg5⟩ := hother 5 (by decide)
      change g 2 = none at hu0
      rw [hg0, hg1, hu0, hg3, hg4, hg5] at hsum_expanded
      have h4_eq : p4.1 = p0.1 + p1.1 + p3.1 + p5.1 := by
        funext k; have hk := congrFun hsum_expanded k
        simp only [polyColRaw, Pi.add_apply, Pi.zero_apply] at hk ⊢
        calc p4.1 k
            = -(p0.1 k + p1.1 k + (p0.1 k + p3.1 k) + (p0.1 k + p4.1 k) + (p0.1 k + p5.1 k) +
                (p1.1 k + p1.1 k) + (p1.1 k + p5.1 k) + (p3.1 k + p3.1 k) + (p5.1 k + p5.1 k) +
                (p3.1 k + p4.1 k)) + (3 : ZMod 3) * (p0.1 k + p1.1 k + p3.1 k + p4.1 k + p5.1 k) +
              (p0.1 k + p1.1 k + p3.1 k + p5.1 k) := by ring
          _ = p0.1 k + p1.1 k + p3.1 k + p5.1 k := by rw [hk, h3]; ring
      refine G9b_apex2_no_rainbow p0.1 p1.1 p3.1 p5.1 ?_
      intro i j hij
      have hce : ∀ e : Fin 9, edgeCol e =
          (match e.val with
          | 0 => p0.1 + p1.1 | 1 => p0.1 + p3.1 | 2 => (p0.1 + p0.1) + p1.1 + p3.1 + p5.1
          | 3 => p0.1 + p5.1 | 4 => p1.1 + p1.1 | 5 => p1.1 + p5.1 | 6 => p3.1 + p3.1
          | 7 => p5.1 + p5.1 | _ => p0.1 + p1.1 + (p3.1 + p3.1) + p5.1) := fun e => by
        fin_cases e
        · simp only [edgeCol, edgeList, hg0, hg1, polyColRaw]
        · simp only [edgeCol, edgeList, hg0, hg3, polyColRaw]
        · simp only [edgeCol, edgeList, hg0, hg4, polyColRaw, h4_eq]; funext k; simp only [Pi.add_apply]; ring
        · simp only [edgeCol, edgeList, hg0, hg5, polyColRaw]
        · simp only [edgeCol, edgeList, hg1, hu0, polyColRaw]
        · simp only [edgeCol, edgeList, hg1, hg5, polyColRaw]
        · simp only [edgeCol, edgeList, hu0, hg3, polyColRaw]
        · simp only [edgeCol, edgeList, hu0, hg5, polyColRaw]
        · simp only [edgeCol, edgeList, hg3, hg4, polyColRaw, h4_eq]; funext k; simp only [Pi.add_apply]; ring
      exact hcol_inj ((hce i).trans (hij.trans (hce j).symm))
    · obtain ⟨p0, hg0⟩ := hother 0 (by decide)
      obtain ⟨p1, hg1⟩ := hother 1 (by decide)
      obtain ⟨p2, hg2⟩ := hother 2 (by decide)
      obtain ⟨p4, hg4⟩ := hother 4 (by decide)
      obtain ⟨p5, hg5⟩ := hother 5 (by decide)
      change g 3 = none at hu0
      rw [hg0, hg1, hg2, hu0, hg4, hg5] at hsum_expanded
      have hlin : p2.1 + (p0.1 + p0.1) = 0 := by
        funext k; have hk := congrFun hsum_expanded k
        simp only [polyColRaw, Pi.add_apply, Pi.zero_apply] at hk ⊢
        calc p2.1 k + (p0.1 k + p0.1 k)
            = (p0.1 k + p1.1 k + (p0.1 k + p0.1 k) + (p0.1 k + p4.1 k) + (p0.1 k + p5.1 k) +
               (p1.1 k + p2.1 k) + (p1.1 k + p5.1 k) + (p2.1 k + p2.1 k) + (p2.1 k + p5.1 k) +
               (p4.1 k + p4.1 k)) - (3 : ZMod 3) * (p0.1 k + p1.1 k + p2.1 k + p4.1 k + p5.1 k) := by ring
          _ = 0 := by rw [hk, h3]; ring
      have h02 : p0.1 = p2.1 := (z3_eq_of_add_two hlin).symm
      exact hne_pair 3 0 3 2 (by decide) (by decide) (by decide) (by rw [hu0, hg0, hg2]; simp [polyColRaw, h02])
    · obtain ⟨p0, hg0⟩ := hother 0 (by decide)
      obtain ⟨p1, hg1⟩ := hother 1 (by decide)
      obtain ⟨p2, hg2⟩ := hother 2 (by decide)
      obtain ⟨p3, hg3⟩ := hother 3 (by decide)
      obtain ⟨p5, hg5⟩ := hother 5 (by decide)
      change g 4 = none at hu0
      rw [hg0, hg1, hg2, hg3, hu0, hg5] at hsum_expanded
      have hlin : p3.1 + (p0.1 + p0.1) = 0 := by
        funext k; have hk := congrFun hsum_expanded k
        simp only [polyColRaw, Pi.add_apply, Pi.zero_apply] at hk ⊢
        calc p3.1 k + (p0.1 k + p0.1 k)
            = (p0.1 k + p1.1 k + (p0.1 k + p3.1 k) + (p0.1 k + p0.1 k) + (p0.1 k + p5.1 k) +
               (p1.1 k + p2.1 k) + (p1.1 k + p5.1 k) + (p2.1 k + p3.1 k) + (p2.1 k + p5.1 k) +
               (p3.1 k + p3.1 k)) - (3 : ZMod 3) * (p0.1 k + p1.1 k + p2.1 k + p3.1 k + p5.1 k) := by ring
          _ = 0 := by rw [hk, h3]; ring
      have h03 : p0.1 = p3.1 := (z3_eq_of_add_two hlin).symm
      exact hne_pair 4 0 4 3 (by decide) (by decide) (by decide) (by rw [hu0, hg0, hg3]; simp [polyColRaw, h03])
    · obtain ⟨p0, hg0⟩ := hother 0 (by decide)
      obtain ⟨p1, hg1⟩ := hother 1 (by decide)
      obtain ⟨p2, hg2⟩ := hother 2 (by decide)
      obtain ⟨p3, hg3⟩ := hother 3 (by decide)
      obtain ⟨p4, hg4⟩ := hother 4 (by decide)
      change g 5 = none at hu0
      rw [hg0, hg1, hg2, hg3, hg4, hu0] at hsum_expanded
      have hlin : p1.1 + p2.1 = p0.1 + p4.1 := by
        funext k; have hk := congrFun hsum_expanded k
        simp only [polyColRaw, Pi.add_apply, Pi.zero_apply] at hk ⊢
        calc p1.1 k + p2.1 k
            = (p0.1 k + p1.1 k + (p0.1 k + p3.1 k) + (p0.1 k + p4.1 k) + (p0.1 k + p0.1 k) +
               (p1.1 k + p2.1 k) + (p1.1 k + p1.1 k) + (p2.1 k + p3.1 k) + (p2.1 k + p2.1 k) +
               (p3.1 k + p4.1 k)) - (3 : ZMod 3) * (2 * p0.1 k + p1.1 k + p2.1 k + p3.1 k + p4.1 k) +
              (p0.1 k + p4.1 k) := by ring
          _ = p0.1 k + p4.1 k := by rw [hk, h3]; ring
      exact hne_pair 1 2 0 4 (by decide) (by decide) (by decide) (by rw [hg1, hg2, hg0, hg4]; exact hlin)
  · push Not at hex
    have hsome : ∀ u : Fin 6, ∃ px, g u = some px := fun u => by
      cases hgu : g u with
      | none => exact (hex u hgu).elim
      | some px => exact ⟨px, rfl⟩
    obtain ⟨p0, hg0⟩ := hsome 0; obtain ⟨p1, hg1⟩ := hsome 1; obtain ⟨p2, hg2⟩ := hsome 2
    obtain ⟨p3, hg3⟩ := hsome 3; obtain ⟨p4, hg4⟩ := hsome 4; obtain ⟨p5, hg5⟩ := hsome 5
    rw [hg0, hg1, hg2, hg3, hg4, hg5] at hsum_expanded
    have hlin : p0.1 + (p4.1 + p4.1) = 0 := by
      funext k; have hk := congrFun hsum_expanded k
      simp only [polyColRaw, Pi.add_apply, Pi.zero_apply] at hk ⊢
      calc p0.1 k + (p4.1 k + p4.1 k)
          = (p0.1 k + p1.1 k + (p0.1 k + p3.1 k) + (p0.1 k + p4.1 k) + (p0.1 k + p5.1 k) +
             (p1.1 k + p2.1 k) + (p1.1 k + p5.1 k) + (p2.1 k + p3.1 k) + (p2.1 k + p5.1 k) +
             (p3.1 k + p4.1 k)) - (3 : ZMod 3) * (p0.1 k + p1.1 k + p2.1 k + p3.1 k + p5.1 k) := by ring
        _ = 0 := by rw [hk, h3]; ring
    have h04 : p0.1 = p4.1 := z3_eq_of_add_two hlin
    exact hne_pair 0 3 3 4 (by decide) (by decide) (by decide) (by rw [hg0, hg3, hg4]; simp [polyColRaw, h04, add_comm])

/-- **Exact `0`-copy disproof of `G_{9,b}` (`m = 9`).** -/
theorem not_hasBalancedRainbowProperty_G9b : ¬ HasBalancedRainbowProperty graphG9b := by
  rintro ⟨t₀, ht₀⟩
  let s := max t₀ 1
  have hcs := ht₀ s (le_max_left _ _) (castBC card_edges_graphG9b.symm
    (polygonBlowupColoring 3 2 s (by decide) (le_max_right _ _)))
  rw [hasRainbow_castBC] at hcs
  exact polygonBlowup_F32_no_G9b s (le_max_right _ _) hcs

/-- `FormalConjectures` bridge for `G_{9,b}` (`m = 9`). -/
theorem fc_not_hasBalancedRainbowProperty_G9b :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty graphG9b := by
  rw [← Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc _ (by rw [card_edges_graphG9b]; omega)]
  exact not_hasBalancedRainbowProperty_G9b

/-! ### 5. Theorem C: Universal Odd-Prime-Power Zero-Density Barriers -/

private lemma card_rainbowEmbeddings_castBC {m m' s v : ℕ} (h : m = m')
    (c : BalancedColoring (m * s + 1) m s) (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] :
    (rainbowEmbeddings (castBC h c) H).card = (rainbowEmbeddings c H).card := by
  subst h; rfl

private lemma card_rainbowEmbeddings_le_of_hits_apex {p d s v : ℕ} [NeZero p]
    (hp : p % 2 = 1) (hs : 1 ≤ s) (_hv : 1 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (_he : H.edgeFinset.card = p ^ d)
    (S : Finset (Fin v))
    (hhits : ∀ g : Fin v → PolygonVert p d s, Function.Injective g →
      (∀ u₁ v₁ u₂ v₂ : Fin v, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
        polyColRaw p d s (g u₁) (g v₁) = polyColRaw p d s (g u₂) (g v₂) →
        s(u₁, v₁) = s(u₂, v₂)) →
      ∃ u ∈ S, g u = none) :
    (rainbowEmbeddings (polygonBlowupColoring p d s hp hs) H).card ≤
      S.card * (p ^ d * s + 1) ^ (v - 1) := by
  classical
  let n := p ^ d * s + 1
  let eV := vertEquiv p d s
  let apexFin : Fin n := eV.symm none
  have hcov : rainbowEmbeddings (polygonBlowupColoring p d s hp hs) H ⊆
      S.biUnion (fun u => Finset.univ.filter (fun f : Fin v → Fin n => f u = apexFin)) := by
    intro f hf
    rw [rainbowEmbeddings, mem_filter] at hf
    rcases hhits (fun x => eV (f x)) (eV.injective.comp hf.2.1)
      (fun u₁ v₁ u₂ v₂ h1 h2 hc => hf.2.2 u₁ v₁ u₂ v₂ h1 h2 (congrArg (colEquiv p d) hc))
      with ⟨u, huS, hgu⟩
    exact mem_biUnion.mpr ⟨u, huS, mem_filter.mpr ⟨mem_univ _, eV.injective (by simpa [apexFin] using hgu)⟩⟩
  have hfib : ∀ u ∈ S,
      (Finset.univ.filter (fun f : Fin v → Fin n => f u = apexFin)).card ≤ n ^ (v - 1) := by
    intro u _
    let rem : Finset (Fin v) := Finset.univ.erase u
    have hrem : rem.card = v - 1 := by simp [rem]
    have hcard : (Finset.univ.filter (fun f : Fin v → Fin n => f u = apexFin)).card ≤
        Fintype.card (rem → Fin n) := by
      refine Finset.card_le_card_of_injOn (fun f (x : rem) => f x.1) (fun _ _ => mem_univ _) ?_
      intro f₁ h₁ f₂ h₂ heq
      funext w
      by_cases hw : w = u
      · subst hw; exact (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm
      · exact congrFun heq ⟨w, mem_erase.mpr ⟨hw, mem_univ _⟩⟩
    exact le_trans hcard (le_of_eq (by rw [Fintype.card_fun, Fintype.card_coe, hrem, Fintype.card_fin]))
  calc (rainbowEmbeddings (polygonBlowupColoring p d s hp hs) H).card
      ≤ (S.biUnion (fun u => Finset.univ.filter (fun f : Fin v → Fin n => f u = apexFin))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ u ∈ S, (Finset.univ.filter (fun f : Fin v → Fin n => f u = apexFin)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ S, n ^ (v - 1) := Finset.sum_le_sum hfib
    _ = S.card * n ^ (v - 1) := by simp [Finset.sum_const, smul_eq_mul]

private lemma not_pos_density_of_hits_apex {p d v : ℕ} [NeZero p]
    (hp : p % 2 = 1) (hv : 1 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (he : H.edgeFinset.card = p ^ d)
    (S : Finset (Fin v))
    (hhits : ∀ (s : ℕ) (g : Fin v → PolygonVert p d s), Function.Injective g →
      (∀ u₁ v₁ u₂ v₂ : Fin v, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
        polyColRaw p d s (g u₁) (g v₁) = polyColRaw p d s (g u₂) (g v₂) →
        s(u₁, v₁) = s(u₂, v₂)) →
      ∃ u ∈ S, g u = none) :
    ¬ HasPositiveRainbowDensity H := by
  rintro ⟨ε, hε, t₀, ht₀⟩
  let m := p ^ d
  have hm_pos : 0 < m := Nat.pow_pos (NeZero.pos p)
  obtain ⟨s0, hs0⟩ := exists_nat_gt ((S.card : ℝ) / ε)
  let s := max 1 (max t₀ s0)
  have hs1 : 1 ≤ s := le_max_left _ _
  have ht_ge : t₀ ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
  have hs_ge : s0 ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
  let n := m * s + 1
  have hlb : ε * (n : ℝ) ^ v ≤ ((rainbowEmbeddings (polygonBlowupColoring p d s hp hs1) H).card : ℝ) := by
    have h0 := ht₀ s ht_ge (castBC he.symm (polygonBlowupColoring p d s hp hs1))
    rw [card_rainbowEmbeddings_castBC] at h0
    simpa [he, n, m] using h0
  have hub : ((rainbowEmbeddings (polygonBlowupColoring p d s hp hs1) H).card : ℝ) ≤
      (S.card : ℝ) * (n : ℝ) ^ (v - 1) := by
    exact_mod_cast card_rainbowEmbeddings_le_of_hits_apex hp hs1 hv H he S (hhits s)
  have hcomb : ε * (n : ℝ) ^ v ≤ (S.card : ℝ) * (n : ℝ) ^ (v - 1) := le_trans hlb hub
  have hn_pow : (n : ℝ) ^ v = (n : ℝ) * (n : ℝ) ^ (v - 1) := by
    have : v = (v - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rw [hn_pow] at hcomb
  have hεn : ε * (n : ℝ) ≤ (S.card : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) ^ (v - 1) := by positivity
    nlinarith
  have hsn : (s : ℝ) < (n : ℝ) := by
    have : s < m * s + 1 := by have := Nat.le_mul_of_pos_left s hm_pos; omega
    exact_mod_cast this
  have hs0_lt : (S.card : ℝ) < ε * (s : ℝ) := by
    have h3 : (S.card : ℝ) / ε < (s : ℝ) := lt_of_lt_of_le hs0 (by exact_mod_cast hs_ge)
    have := (div_lt_iff₀ hε).mp h3
    linarith
  nlinarith

/-- **Zero-Density Bound for `K_{2,b}` in `PolygonBlowup(𝔽_p^d, s)`** (`b > ((p-1)/2) * p^(d-1)`). -/
theorem card_rainbowEmbeddings_K2b_Fpd_le {p d s b : ℕ} [Fact p.Prime] (hp : p % 2 = 1)
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hb : ((p - 1) / 2) * p ^ (d - 1) < b)
    (H : SimpleGraph (Fin (b + 2))) [DecidableRel H.Adj] (he : H.edgeFinset.card = p ^ d)
    (hK2b : ∀ i : Fin b, H.Adj ⟨0, by omega⟩ ⟨i.val + 2, by omega⟩ ∧
      H.Adj ⟨1, by omega⟩ ⟨i.val + 2, by omega⟩) :
    (rainbowEmbeddings (polygonBlowupColoring p d s hp hs) H).card ≤
      2 * (p ^ d * s + 1) ^ (b + 1) := by
  have hle := card_rainbowEmbeddings_le_of_hits_apex hp hs (by omega) H he
    ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (b + 2))) (fun g hinj hdiff => by
      have hmod1 : 1 % (b + 2) = 1 := Nat.mod_eq_of_lt (by omega)
      have hap := K2b_rainbow_hits_apex_0_or_1 hp hd hb g hinj
        (fun i j hc => by
          have hs' := hdiff _ _ _ _ (hK2b i).1 (hK2b j).2 hc
          rw [Sym2.eq_iff] at hs'; rcases hs' with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            (have := congrArg Fin.val h1; dsimp at this; omega))
        (fun i j hij hc => by
          have hs' := hdiff _ _ _ _ (hK2b i).1 (hK2b j).1 hc
          rw [Sym2.eq_iff] at hs'; rcases hs' with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hij (Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega))
          · have := congrArg Fin.val h1; dsimp at this; omega)
        (fun i j hij hc => by
          have hs' := hdiff _ _ _ _ (hK2b i).2 (hK2b j).2 hc
          rw [Sym2.eq_iff] at hs'; rcases hs' with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hij (Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega))
          · have := congrArg Fin.val h1; dsimp at this; omega)
      rcases hap with h0 | h1
      · exact ⟨⟨0, by omega⟩, by simp, h0⟩
      · exact ⟨⟨1, by omega⟩, by simp, h1⟩)
  have hcard2 : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (b + 2))).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp only [mem_singleton, Fin.ext_iff]; omega), Finset.card_singleton]
  simpa [hcard2] using hle

/-- **Universal Odd-Prime-Power Zero-Density Barrier (2 non-`p`-divisible vertices):** -/
theorem not_hasPositiveRainbowDensity_of_two_mod_p {p d v : ℕ} [Fact p.Prime] (hp : p % 2 = 1)
    (hv : 3 ≤ v) (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (he : H.edgeFinset.card = p ^ d)
    (u₁ u₂ w : Fin v) (hne : u₁ ≠ u₂)
    (hnz : Finset.univ.filter (fun u : Fin v => (H.degree u : ZMod p) ≠ 0) = {u₁, u₂})
    (h1w : H.Adj u₁ w) (h2w : H.Adj u₂ w) :
    ¬ HasPositiveRainbowDensity H := by
  refine not_pos_density_of_hits_apex hp (by omega) H he Finset.univ (fun s g _hinj hdiff => ?_)
  by_contra hno
  push Not at hno
  let L : Fin v → FpVec p d := fun u => match g u with | none => 0 | some px => px.1
  have hcol_L : ∀ a b : Fin v, polyColRaw p d s (g a) (g b) = L a + L b := fun a b => by
    have ha := hno a (mem_univ _); have hb := hno b (mem_univ _)
    cases hga : g a with
    | none => exact (ha hga).elim
    | some pa =>
      cases hgb : g b with
      | none => exact (hb hgb).elim
      | some pb => simp [L, hga, hgb, polyColRaw]
  let fE : H.edgeFinset → FpVec p d := fun e =>
    Sym2.lift ⟨fun x y => L x + L y, fun x y => add_comm (L x) (L y)⟩ e.1
  have hfE_inj : Function.Injective fE := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hfe
    apply Subtype.ext
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        have h1 : H.Adj x₁ y₁ := by simpa [SimpleGraph.mem_edgeFinset] using he₁
        have h2 : H.Adj x₂ y₂ := by simpa [SimpleGraph.mem_edgeFinset] using he₂
        exact hdiff x₁ y₁ x₂ y₂ h1 h2 (by rw [hcol_L, hcol_L]; exact hfe)
  have hfE_img : Finset.univ.image fE = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_image_of_injective _ hfE_inj, Finset.card_univ, Finset.card_univ,
        Fintype.card_coe, he, card_FpVec])
  have hsum_zero : ∑ u : Fin v, (H.degree u : ZMod p) • L u = 0 := by
    rw [← sum_edges_fpVec_eq_sum_deg_odd hp H L]
    calc ∑ e ∈ H.edgeFinset, Sym2.lift ⟨fun x y => L x + L y, fun x y => add_comm (L x) (L y)⟩ e
        = ∑ e : H.edgeFinset, fE e := (Finset.sum_coe_sort H.edgeFinset _).symm
      _ = ∑ z ∈ Finset.univ.image fE, z :=
          (Finset.sum_image (f := id) (fun a _ b _ h => hfE_inj h)).symm
      _ = ∑ z : FpVec p d, z := by rw [hfE_img]
      _ = 0 := sum_univ_fpVec_eq_zero hp
  have hd_pos : 1 ≤ d := by
    by_contra h0; push Not at h0
    have hd0 : d = 0 := by omega
    subst hd0; simp at he
    have h1ne : s(u₁, w) ≠ s(u₂, w) := fun heq => by
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact hne h
      · exact H.ne_of_adj h1w h
    have h2le : 2 ≤ H.edgeFinset.card :=
      calc 2 = ({s(u₁, w), s(u₂, w)} : Finset (Sym2 (Fin v))).card := (Finset.card_pair h1ne).symm
        _ ≤ H.edgeFinset.card := Finset.card_le_card (fun e he' => by
            simp only [mem_insert, mem_singleton] at he'
            rcases he' with rfl | rfl
            · exact SimpleGraph.mem_edgeFinset.mpr h1w
            · exact SimpleGraph.mem_edgeFinset.mpr h2w)
    omega
  have hu1_mem : u₁ ∈ Finset.univ.filter (fun u : Fin v => (H.degree u : ZMod p) ≠ 0) := by
    rw [hnz]; simp
  have hc1_ne : (H.degree u₁ : ZMod p) ≠ 0 := (mem_filter.mp hu1_mem).2
  have hd_sum : (H.degree u₁ : ZMod p) + (H.degree u₂ : ZMod p) = 0 := by
    have hhand : ∑ u : Fin v, (H.degree u : ZMod p) = 0 := by
      have htot : ∑ u : Fin v, H.degree u = 2 * p ^ d := by
        rw [H.sum_degrees_eq_twice_card_edges, he]
      calc ∑ u : Fin v, (H.degree u : ZMod p)
          = ((∑ u : Fin v, H.degree u : ℕ) : ZMod p) := by push_cast; rfl
        _ = ((2 * p ^ d : ℕ) : ZMod p) := by rw [htot]
        _ = 0 := by push_cast; rw [ZMod.natCast_self p, zero_pow (by omega), mul_zero]
    have hfilt : ∑ u : Fin v, (H.degree u : ZMod p) =
        ∑ u ∈ ({u₁, u₂} : Finset (Fin v)), (H.degree u : ZMod p) := by
      rw [← hnz]
      refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_).symm
      by_contra h; exact hu (mem_filter.mpr ⟨mem_univ _, h⟩)
    rw [hfilt, Finset.sum_pair hne] at hhand; exact hhand
  have hLsum : (H.degree u₁ : ZMod p) • L u₁ + (H.degree u₂ : ZMod p) • L u₂ = 0 := by
    have hfilt : ∑ u : Fin v, (H.degree u : ZMod p) • L u =
        ∑ u ∈ ({u₁, u₂} : Finset (Fin v)), (H.degree u : ZMod p) • L u := by
      rw [← hnz]
      refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_).symm
      have hz : (H.degree u : ZMod p) = 0 := by
        by_contra h; exact hu (mem_filter.mpr ⟨mem_univ _, h⟩)
      simp [hz]
    rw [hfilt, Finset.sum_pair hne] at hsum_zero; exact hsum_zero
  have hL_eq : L u₁ = L u₂ := by
    have hd2 : (H.degree u₂ : ZMod p) = -(H.degree u₁ : ZMod p) := eq_neg_of_add_eq_zero_right hd_sum
    rw [hd2, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hLsum
    funext k
    have hk : (H.degree u₁ : ZMod p) * (L u₁ k - L u₂ k) = 0 := congrFun hLsum k
    exact sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left hc1_ne)
  have hcoll : polyColRaw p d s (g u₁) (g w) = polyColRaw p d s (g u₂) (g w) := by
    rw [hcol_L, hcol_L, hL_eq]
  have hs' := hdiff u₁ w u₂ w h1w h2w hcoll
  rw [Sym2.eq_iff] at hs'; rcases hs' with ⟨h, _⟩ | ⟨h, _⟩
  · exact hne h
  · exact H.ne_of_adj h1w h

/-- **Universal Odd-Prime-Power Zero-Density Barrier (4 non-`p`-divisible vertices):** -/
theorem not_hasPositiveRainbowDensity_of_four_mod_p {p d v : ℕ} [Fact p.Prime] (hp : p % 2 = 1)
    (hv : 4 ≤ v) (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (he : H.edgeFinset.card = p ^ d)
    (a b c d₀ : Fin v)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d₀) (hbc : b ≠ c) (hbd : b ≠ d₀) (hcd : c ≠ d₀)
    (hnz : Finset.univ.filter (fun u : Fin v => (H.degree u : ZMod p) ≠ 0) = {a, b, c, d₀})
    (heq_ab : (H.degree a : ZMod p) = (H.degree b : ZMod p))
    (heq_ac : (H.degree a : ZMod p) + (H.degree c : ZMod p) = 0)
    (heq_ad : (H.degree a : ZMod p) + (H.degree d₀ : ZMod p) = 0)
    (h_ab : H.Adj a b) (h_cd : H.Adj c d₀) :
    ¬ HasPositiveRainbowDensity H := by
  refine not_pos_density_of_hits_apex hp (by omega) H he Finset.univ (fun s g _hinj hdiff => ?_)
  by_contra hno
  push Not at hno
  let L : Fin v → FpVec p d := fun u => match g u with | none => 0 | some px => px.1
  have hcol_L : ∀ x y : Fin v, polyColRaw p d s (g x) (g y) = L x + L y := fun x y => by
    have hx := hno x (mem_univ _); have hy := hno y (mem_univ _)
    cases hgx : g x with
    | none => exact (hx hgx).elim
    | some px =>
      cases hgy : g y with
      | none => exact (hy hgy).elim
      | some py => simp [L, hgx, hgy, polyColRaw]
  let fE : H.edgeFinset → FpVec p d := fun e =>
    Sym2.lift ⟨fun x y => L x + L y, fun x y => add_comm (L x) (L y)⟩ e.1
  have hfE_inj : Function.Injective fE := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hfe
    apply Subtype.ext
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        have h1 : H.Adj x₁ y₁ := by simpa [SimpleGraph.mem_edgeFinset] using he₁
        have h2 : H.Adj x₂ y₂ := by simpa [SimpleGraph.mem_edgeFinset] using he₂
        exact hdiff x₁ y₁ x₂ y₂ h1 h2 (by rw [hcol_L, hcol_L]; exact hfe)
  have hfE_img : Finset.univ.image fE = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_image_of_injective _ hfE_inj, Finset.card_univ, Finset.card_univ,
        Fintype.card_coe, he, card_FpVec])
  have hsum_zero : ∑ u : Fin v, (H.degree u : ZMod p) • L u = 0 := by
    rw [← sum_edges_fpVec_eq_sum_deg_odd hp H L]
    calc ∑ e ∈ H.edgeFinset, Sym2.lift ⟨fun x y => L x + L y, fun x y => add_comm (L x) (L y)⟩ e
        = ∑ e : H.edgeFinset, fE e := (Finset.sum_coe_sort H.edgeFinset _).symm
      _ = ∑ z ∈ Finset.univ.image fE, z :=
          (Finset.sum_image (f := id) (fun a _ b _ h => hfE_inj h)).symm
      _ = ∑ z : FpVec p d, z := by rw [hfE_img]
      _ = 0 := sum_univ_fpVec_eq_zero hp
  have h4 : (H.degree a : ZMod p) • L a + (H.degree b : ZMod p) • L b +
      (H.degree c : ZMod p) • L c + (H.degree d₀ : ZMod p) • L d₀ = 0 := by
    have hfilt : ∑ u : Fin v, (H.degree u : ZMod p) • L u =
        ∑ u ∈ ({a, b, c, d₀} : Finset (Fin v)), (H.degree u : ZMod p) • L u := by
      rw [← hnz]
      refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_).symm
      have hz : (H.degree u : ZMod p) = 0 := by
        by_contra h; exact hu (mem_filter.mpr ⟨mem_univ _, h⟩)
      simp [hz]
    rw [hfilt,
      Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]),
      Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton] at hsum_zero
    simpa [add_assoc] using hsum_zero
  have ha_mem : a ∈ Finset.univ.filter (fun u : Fin v => (H.degree u : ZMod p) ≠ 0) := by
    rw [hnz]; simp
  have ha_ne : (H.degree a : ZMod p) ≠ 0 := (mem_filter.mp ha_mem).2
  have hc_eq : (H.degree c : ZMod p) = -(H.degree a : ZMod p) := eq_neg_of_add_eq_zero_right heq_ac
  have hd_eq : (H.degree d₀ : ZMod p) = -(H.degree a : ZMod p) := eq_neg_of_add_eq_zero_right heq_ad
  have hL_eq : L a + L b = L c + L d₀ := by
    rw [← heq_ab, hc_eq, hd_eq] at h4
    funext k
    have hk := congrFun h4 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have hfac : (H.degree a : ZMod p) * ((L a k + L b k) - (L c k + L d₀ k)) = 0 := by
      linear_combination hk
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left ha_ne)
  have hcoll : polyColRaw p d s (g a) (g b) = polyColRaw p d s (g c) (g d₀) := by
    rw [hcol_L, hcol_L, hL_eq]
  have hs' := hdiff a b c d₀ h_ab h_cd hcoll
  rw [Sym2.eq_iff] at hs'; rcases hs' with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hac h1
  · exact had h1

/-- Concrete `m = 9` zero-density barrier: Book `B_4 = K_2 + \overline{K_4}` (`v = 6, e = 9`). -/
def graphBookB4 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2) ∨
    (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)
  symm := ⟨fun _ _ h => by rcases h with h | h | h | h <;> omega⟩
  loopless := ⟨fun _ h => by rcases h with h | h | h | h <;> omega⟩

instance : DecidableRel graphBookB4.Adj := fun u v => by unfold graphBookB4; infer_instance

theorem not_hasPositiveRainbowDensity_B4 : ¬ HasPositiveRainbowDensity graphBookB4 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdeg : ∀ u : Fin 6, graphBookB4.degree u = (if u.val < 2 then 5 else 2) := by
    intro u; rw [← SimpleGraph.card_neighborFinset_eq_degree]; fin_cases u <;> decide
  have he : graphBookB4.edgeFinset.card = 3 ^ 2 := by
    have h := graphBookB4.sum_degrees_eq_twice_card_edges
    simp_rw [hdeg] at h
    have : ∑ u : Fin 6, (if u.val < 2 then 5 else 2) = 18 := by decide
    omega
  rintro ⟨ε, hε, t₀, ht₀⟩
  obtain ⟨s0, hs0⟩ := exists_nat_gt ((2 : ℝ) / ε)
  let s := max 1 (max t₀ s0)
  have hs1 : 1 ≤ s := le_max_left _ _
  have ht_ge : t₀ ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
  have hs_ge : s0 ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
  let n := 3 ^ 2 * s + 1
  have hlb : ε * (n : ℝ) ^ 6 ≤ ((rainbowEmbeddings (polygonBlowupColoring 3 2 s (by decide) hs1) graphBookB4).card : ℝ) := by
    have h0 := ht₀ s ht_ge (castBC he.symm (polygonBlowupColoring 3 2 s (by decide) hs1))
    rw [card_rainbowEmbeddings_castBC] at h0; simpa [he, n] using h0
  have hub_nat := card_rainbowEmbeddings_K2b_Fpd_le (p := 3) (d := 2) (s := s) (b := 4)
    (by decide) (by omega) hs1 (by norm_num) graphBookB4 he
    (fun i => ⟨Or.inl ⟨by dsimp; omega, by dsimp; omega⟩, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩⟩)
  have hub : ((rainbowEmbeddings (polygonBlowupColoring 3 2 s (by decide) hs1) graphBookB4).card : ℝ) ≤
      2 * (n : ℝ) ^ 5 := by exact_mod_cast hub_nat
  have hcomb : ε * (n : ℝ) ^ 6 ≤ 2 * (n : ℝ) ^ 5 := le_trans hlb hub
  have hεn : ε * (n : ℝ) ≤ 2 := by
    have : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
    nlinarith
  have hsn : (s : ℝ) < (n : ℝ) := by
    have : s < 3 ^ 2 * s + 1 := by omega
    exact_mod_cast this
  have hlt : (2 : ℝ) < ε * (s : ℝ) := by
    have h3 : (2 : ℝ) / ε < (s : ℝ) := lt_of_lt_of_le hs0 (by exact_mod_cast hs_ge)
    have := (div_lt_iff₀ hε).mp h3
    linarith
  nlinarith

end Erdos811.PolygonAbelianBarriers
