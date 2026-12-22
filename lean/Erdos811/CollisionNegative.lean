import Erdos811.Core
import Erdos811.Negative
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm

/-!
# Collision-Exclusion Negative Theorem: Complete Disproof of `K_{6,6,6}` & `K_{10}` Sharpening

Integrated pure-kernel `Erdos811` module, zero `sorry`, zero `native_decide`,
zero custom axioms. Imports `Erdos811.Core` and `Erdos811.Negative` (read-only).

## Main Results
1. **Odd-Order Dihedral `D_N` Free-Action & Cyclic `r`-Partition Existence Theorem**
   - `dihedral_stabilizer_trivial_of_distinct_dist`
   - `exists_rainbow_free_cyclic_of_bound`
2. **Pair (`N_2`) and Recursive Triple (`N_3`) Inclusion–Exclusion Collision Bounds**
   - `finset_bonferroni_le`
   - `card_block0_le`
   - `card_valid_pair_le`
   - `card_valid_triple_le`
3. **Concrete Disproofs & Bounds (Zero `native_decide`, Pure Kernel!)**
   - `exists_rainbow_free_K666_N649`
   - `not_hasBalancedRainbowProperty_K666`
   - `not_fcHasRainbowProperty_K666`
   - `exists_rainbow_free_K10_N271`
-/

namespace Erdos811.CollisionNegative

open Finset SimpleGraph Erdos811

/-! ### Section 1: Cyclic Distance, Balanced `r`-Partitions, and `D_N` Free Action -/

/-- Unordered cyclic distance `δ(u, v) ∈ {0, 1, ..., rm}` on `ZMod (2*r*m + 1)`. -/
def absDist (r m : ℕ) (u v : ZMod (2 * r * m + 1)) : ℕ :=
  min ((u - v).val) ((v - u).val)

lemma absDist_symm {r m : ℕ} (u v : ZMod (2 * r * m + 1)) :
    absDist r m u v = absDist r m v u :=
  Nat.min_comm _ _

lemma absDist_eq_zero_iff {r m : ℕ} (u v : ZMod (2 * r * m + 1)) :
    absDist r m u v = 0 ↔ u = v := by
  have : NeZero (2 * r * m + 1) := ⟨by omega⟩
  unfold absDist
  constructor
  · intro h
    rcases min_choice (u - v).val (v - u).val with h1 | h2
    · rw [h1] at h; exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h)
    · rw [h2] at h; exact (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h)).symm
  · intro h; subst h; simp

lemma absDist_le_rm {r m : ℕ} (u v : ZMod (2 * r * m + 1)) :
    absDist r m u v ≤ r * m := by
  have : NeZero (2 * r * m + 1) := ⟨by omega⟩
  unfold absDist
  by_cases h : u = v
  · subst h; simp
  · have hne : u - v ≠ 0 := sub_ne_zero.mpr h
    have hv_pos : 0 < (u - v).val := Nat.pos_of_ne_zero fun hz => hne ((ZMod.val_eq_zero _).mp hz)
    have hsum : (u - v).val + (v - u).val = 2 * (r * m) + 1 := by
      have hneg : v - u = -(u - v) := by ring
      rw [hneg, ZMod.neg_val, if_neg hne]
      have hlt : (u - v).val < 2 * r * m + 1 := (u - v).val_lt
      have : 2 * r * m = 2 * (r * m) := mul_assoc 2 r m
      omega
    have := min_le_left (u - v).val (v - u).val
    have := min_le_right (u - v).val (v - u).val
    omega

lemma absDist_eq_iff {r m : ℕ} (u₁ v₁ u₂ v₂ : ZMod (2 * r * m + 1)) :
    absDist r m u₁ v₁ = absDist r m u₂ v₂ ↔ (u₁ - v₁ = u₂ - v₂ ∨ u₁ - v₁ = -(u₂ - v₂)) := by
  have : NeZero (2 * r * m + 1) := ⟨by omega⟩
  have hval_neg : ∀ x : ZMod (2 * r * m + 1), x ≠ 0 → x.val + (-x).val = 2 * r * m + 1 := by
    intro x hx; rw [ZMod.neg_val, if_neg hx]; have := x.val_lt; omega
  have hneg_sub : ∀ a b : ZMod (2 * r * m + 1), b - a = -(a - b) := fun a b => by ring
  constructor
  · intro h
    by_cases hz1 : u₁ - v₁ = 0
    · left
      have h0 : absDist r m u₂ v₂ = 0 := by
        rw [← h, (absDist_eq_zero_iff u₁ v₁).mpr (sub_eq_zero.mp hz1)]
      rw [hz1, sub_eq_zero.mpr ((absDist_eq_zero_iff u₂ v₂).mp h0)]
    · by_cases hz2 : u₂ - v₂ = 0
      · exfalso
        have h0 : absDist r m u₁ v₁ = 0 := by
          rw [h, (absDist_eq_zero_iff u₂ v₂).mpr (sub_eq_zero.mp hz2)]
        exact hz1 (sub_eq_zero.mpr ((absDist_eq_zero_iff u₁ v₁).mp h0))
      · have hs1 := hval_neg (u₁ - v₁) hz1
        have hs2 := hval_neg (u₂ - v₂) hz2
        unfold absDist at h
        rw [hneg_sub u₁ v₁, hneg_sub u₂ v₂] at h
        have hc : (u₁ - v₁).val = (u₂ - v₂).val ∨ (u₁ - v₁).val = (-(u₂ - v₂)).val := by
          rcases min_choice (u₁ - v₁).val (-(u₁ - v₁)).val with h1 | h1 <;>
          rcases min_choice (u₂ - v₂).val (-(u₂ - v₂)).val with h2 | h2
          · left; omega
          · right; omega
          · right; omega
          · left; omega
        rcases hc with hv | hv
        · left; exact ZMod.val_injective _ hv
        · right; exact ZMod.val_injective _ hv
  · rintro (h | h)
    · unfold absDist; rw [h, hneg_sub u₁ v₁, hneg_sub u₂ v₂, h]
    · unfold absDist; rw [hneg_sub u₁ v₁, hneg_sub u₂ v₂, h, neg_neg, Nat.min_comm]

/-- Action of `D_N` on `ZMod N`: `(false, a)` is translation `x ↦ x + a`;
`(true, a)` is reflection `x ↦ a - x`. -/
def dihedralAct (N : ℕ) (g : Bool × ZMod N) (x : ZMod N) : ZMod N :=
  if g.1 then g.2 - x else x + g.2

lemma dihedralAct_injective (N : ℕ) (g : Bool × ZMod N) :
    Function.Injective (dihedralAct N g) := by
  intro x y h
  cases g with
  | mk b a =>
    cases b
    · dsimp [dihedralAct] at h; exact add_right_cancel h
    · dsimp [dihedralAct] at h
      have := congrArg (fun z => a - z) h
      simpa using this

lemma absDist_dihedralAct {r m : ℕ} (g : Bool × ZMod (2 * r * m + 1))
    (u v : ZMod (2 * r * m + 1)) :
    absDist r m (dihedralAct _ g u) (dihedralAct _ g v) = absDist r m u v := by
  rw [absDist_eq_iff]
  cases g with
  | mk b a =>
    cases b
    · left; dsimp [dihedralAct]; ring
    · right; dsimp [dihedralAct]; ring

/-- Non-zero distance elements `Fin (r * m)` corresponding to `{1, ..., r * m}`. -/
def distZ {r m : ℕ} (d : Fin (r * m)) : ZMod (2 * r * m + 1) :=
  ((d.val + 1 : ℕ) : ZMod (2 * r * m + 1))

lemma absDist_eq_distZ {r m : ℕ} (u v : ZMod (2 * r * m + 1)) (huv : u ≠ v) :
    ∃! d : Fin (r * m), absDist r m u v = d.val + 1 := by
  have hpos : 0 < absDist r m u v := Nat.pos_of_ne_zero fun h => huv ((absDist_eq_zero_iff u v).mp h)
  have hle : absDist r m u v ≤ r * m := absDist_le_rm u v
  refine ⟨⟨absDist r m u v - 1, by omega⟩, by dsimp; omega, ?_⟩
  intro d hd; apply Fin.ext; dsimp; omega

lemma absDist_add_distZ {r m : ℕ} (u : ZMod (2 * r * m + 1)) (d : Fin (r * m)) :
    absDist r m u (u + distZ d) = d.val + 1 := by
  have : NeZero (2 * r * m + 1) := ⟨by omega⟩
  have h2rm : 2 * r * m = 2 * (r * m) := mul_assoc 2 r m
  have hlt : d.val + 1 < 2 * r * m + 1 := by have := d.isLt; omega
  have hv1 : (distZ d).val = d.val + 1 := ZMod.val_natCast_of_lt hlt
  have hne0 : distZ d ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hv1; omega
  have hv2 : (-distZ d).val = 2 * r * m + 1 - (d.val + 1) := by
    rw [ZMod.neg_val, if_neg hne0, hv1]
  unfold absDist
  rw [show u - (u + distZ d) = -distZ d by ring,
      show (u + distZ d) - u = distZ d by ring, hv1, hv2]
  have hdlt : d.val < r * m := d.isLt
  exact min_eq_right (by omega)

/-- A balanced cyclic `r`-partition assigns each distance `d ∈ Fin (r * m)` to a color `Fin m`
so that every color receives exact cardinality `r`. -/
def IsBalancedCyclicPartition (r m : ℕ) (π : Fin (r * m) → Fin m) : Prop :=
  ∀ col : Fin m, (Finset.univ.filter (fun d => π d = col)).card = r

/-- The balanced `m`-coloring of `K_{2*r*m+1}` induced by a balanced cyclic `r`-partition `π`. -/
def cyclicColoring {r m : ℕ} (hm : 1 ≤ m) (π : Fin (r * m) → Fin m)
    (hπ : IsBalancedCyclicPartition r m π) :
    BalancedColoring (2 * r * m + 1) m (2 * r) where
  color u v :=
    let zu : ZMod (2 * r * m + 1) := (u.val : ZMod (2 * r * m + 1))
    let zv : ZMod (2 * r * m + 1) := (v.val : ZMod (2 * r * m + 1))
    let ad := absDist r m zu zv
    if h : 0 < ad ∧ ad ≤ r * m then π ⟨ad - 1, by omega⟩ else ⟨0, by omega⟩
  symm u v := by
    dsimp only; simp only [absDist_symm]
  deg_eq u col := by
    have : NeZero (2 * r * m + 1) := ⟨by omega⟩
    let zu : ZMod (2 * r * m + 1) := (u.val : ZMod (2 * r * m + 1))
    let Dcol : Finset (Fin (r * m)) := Finset.univ.filter (fun d => π d = col)
    let Targets : Finset (ZMod (2 * r * m + 1)) :=
      Dcol.image (fun d => zu + distZ d) ∪ Dcol.image (fun d => zu - distZ d)
    have hdisj : Disjoint (Dcol.image (fun d => zu + distZ d)) (Dcol.image (fun d => zu - distZ d)) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      rcases mem_image.mp h1 with ⟨d₁, _, rfl⟩
      rcases mem_image.mp h2 with ⟨d₂, _, heq⟩
      have hz : ((d₁.val + 1 + (d₂.val + 1) : ℕ) : ZMod (2 * r * m + 1)) = 0 := by
        have h0 : distZ d₁ + distZ d₂ = 0 := by
          have := congrArg (fun x => x - zu + distZ d₂) heq
          dsimp [distZ] at this ⊢; ring_nf at this ⊢; exact this.symm
        simpa [distZ, Nat.cast_add] using h0
      have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hz
      have h2rm : 2 * r * m = 2 * (r * m) := mul_assoc 2 r m
      have hpos : 0 < d₁.val + 1 + (d₂.val + 1) := by omega
      have hlt : d₁.val + 1 + (d₂.val + 1) ≤ 2 * r * m := by
        have := d₁.isLt; have := d₂.isLt; omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    have hinj_add : Function.Injective (fun d : Fin (r * m) => zu + distZ d) := by
      intro d₁ d₂ h
      have h2rm : 2 * r * m = 2 * (r * m) := mul_assoc 2 r m
      have hv := congrArg ZMod.val (add_left_cancel h)
      have hlt1 : d₁.val + 1 < 2 * r * m + 1 := by have := d₁.isLt; omega
      have hlt2 : d₂.val + 1 < 2 * r * m + 1 := by have := d₂.isLt; omega
      dsimp [distZ] at hv
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      exact Fin.ext (by omega)
    have hinj_sub : Function.Injective (fun d : Fin (r * m) => zu - distZ d) := by
      intro d₁ d₂ h
      have h2rm : 2 * r * m = 2 * (r * m) := mul_assoc 2 r m
      have h1 : distZ d₁ = distZ d₂ := by
        have := congrArg (fun x => zu - x) h; simpa using this
      have hv := congrArg ZMod.val h1
      have hlt1 : d₁.val + 1 < 2 * r * m + 1 := by have := d₁.isLt; omega
      have hlt2 : d₂.val + 1 < 2 * r * m + 1 := by have := d₂.isLt; omega
      dsimp [distZ] at hv
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      exact Fin.ext (by omega)
    have hT_card : Targets.card = 2 * r := by
      rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ hinj_add,
          Finset.card_image_of_injective _ hinj_sub,
          hπ col]; ring
    have hbij : (Finset.univ.filter (fun v : Fin (2 * r * m + 1) => v ≠ u ∧
        (if h : 0 < absDist r m zu (v.val : ZMod (2 * r * m + 1)) ∧
                absDist r m zu (v.val : ZMod (2 * r * m + 1)) ≤ r * m
         then π ⟨absDist r m zu (v.val : ZMod (2 * r * m + 1)) - 1, by omega⟩
         else ⟨0, by omega⟩) = col)).card = Targets.card := by
      refine Finset.card_bij (fun v _ => (v.val : ZMod (2 * r * m + 1))) ?_ ?_ ?_
      · intro v hv
        rcases mem_filter.mp hv with ⟨_, hne, hcol⟩
        let zv : ZMod (2 * r * m + 1) := (v.val : ZMod (2 * r * m + 1))
        have hzne : zu ≠ zv := by
          intro h; apply hne; apply Fin.ext
          have := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt u.isLt, ZMod.val_natCast_of_lt v.isLt] at this
          exact this.symm
        rcases absDist_eq_distZ zu zv hzne with ⟨d, hd, _⟩
        have hcond : 0 < absDist r m zu zv ∧ absDist r m zu zv ≤ r * m := by
          have := d.isLt; omega
        rw [dif_pos hcond] at hcol
        have hdeq : (⟨absDist r m zu zv - 1, by omega⟩ : Fin (r * m)) = d :=
          Fin.ext (by dsimp; omega)
        rw [hdeq] at hcol
        have hd_mem : d ∈ Dcol := mem_filter.mpr ⟨mem_univ d, hcol⟩
        have hdist_eq : absDist r m zu zv = absDist r m zu (zu + distZ d) := by
          rw [hd, absDist_add_distZ]
        rcases (absDist_eq_iff zu zv zu (zu + distZ d)).mp hdist_eq with h1 | h2
        · apply mem_union_left
          refine mem_image.mpr ⟨d, hd_mem, ?_⟩
          linear_combination h1
        · apply mem_union_right
          refine mem_image.mpr ⟨d, hd_mem, ?_⟩
          linear_combination h2
      · intro v₁ _ v₂ _ h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt v₁.isLt, ZMod.val_natCast_of_lt v₂.isLt] at hv
        exact Fin.ext hv
      · intro z hz
        let v : Fin (2 * r * m + 1) := ⟨z.val, z.val_lt⟩
        have hzv : (v.val : ZMod (2 * r * m + 1)) = z := ZMod.natCast_zmod_val z
        have hex : ∃ d ∈ Dcol, z = zu + distZ d ∨ z = zu - distZ d := by
          rcases mem_union.mp hz with h | h
          · rcases mem_image.mp h with ⟨d, hd, rfl⟩; exact ⟨d, hd, Or.inl rfl⟩
          · rcases mem_image.mp h with ⟨d, hd, rfl⟩; exact ⟨d, hd, Or.inr rfl⟩
        rcases hex with ⟨d, hd, hpm⟩
        have had : absDist r m zu z = d.val + 1 := by
          rcases hpm with rfl | rfl
          · exact absDist_add_distZ zu d
          · have h := absDist_add_distZ (zu - distZ d) d
            rw [show (zu - distZ d) + distZ d = zu by ring, absDist_symm] at h
            exact h
        refine ⟨v, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, hzv⟩
        · intro heq; have hz_eq : z = zu := by rw [← hzv, heq]
          have := (absDist_eq_zero_iff zu z).mpr hz_eq.symm; omega
        · simp only [hzv]
          have hcond : 0 < absDist r m zu z ∧ absDist r m zu z ≤ r * m := by have := d.isLt; omega
          rw [dif_pos hcond]
          have hdeq : (⟨absDist r m zu z - 1, by omega⟩ : Fin (r * m)) = d :=
            Fin.ext (by dsimp; omega)
          rw [hdeq]; exact (mem_filter.mp hd).2
    exact hbij.trans hT_card

/-- Distinct-distance edge embeddings of `H` into `ZMod (2*r*m + 1)`. -/
def isDistDist {k r m : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (f : Fin k → ZMod (2 * r * m + 1)) : Prop :=
  Function.Injective f ∧
  ∀ u₁ v₁ u₂ v₂ : Fin k, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
    absDist r m (f u₁) (f v₁) = absDist r m (f u₂) (f v₂) → s(u₁, v₁) = s(u₂, v₂)

/-- Distinct-distance embeddings of `H` into `ZMod (2*r*m + 1)` rooted at `f v₀ = 0`. -/
noncomputable def Idist0 {k r m : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (v₀ : Fin k) :
    Finset (Fin k → ZMod (2 * r * m + 1)) := by
  classical
  exact Finset.univ.filter (fun f => f v₀ = 0 ∧ isDistDist H f)

/-- Edge set of an embedding `f` inside `Sym2 (ZMod N)`. -/
def embedEdges {k r m : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (f : Fin k → ZMod (2 * r * m + 1)) : Finset (Sym2 (ZMod (2 * r * m + 1))) :=
  H.edgeFinset.image (Sym2.map f)

/-- **Odd-Order Dihedral `D_N` Free-Action Lemma**:
If `N = 2*r*m + 1` (`m ≥ 1`), `H` has at least one vertex of degree `≥ 2`, and `f` is a
distinct-distance embedding of `H` into `ZMod N`, then any `g ∈ D_N` preserving `embedEdges H f`
is the identity `(false, 0)`! -/
theorem dihedral_stabilizer_trivial_of_distinct_dist {k r m : ℕ} (hm : 1 ≤ m)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hΔ : ∃ v : Fin k, 2 ≤ (H.neighborFinset v).card)
    (f : Fin k → ZMod (2 * r * m + 1))
    (hcard_E : H.edgeFinset.card = m)
    (hdist : isDistDist H f)
    (g : Bool × ZMod (2 * r * m + 1))
    (hstab : (embedEdges H f).image (Sym2.map (dihedralAct _ g)) = embedEdges H f) :
    g = (false, 0) := by
  have : NeZero (2 * r * m + 1) := ⟨by omega⟩
  have hE_card : (embedEdges H f).card = m := by
    rw [embedEdges, Finset.card_image_of_injective _ (Sym2.map.injective hdist.1), hcard_E]
  have hno_diag : ∀ e ∈ embedEdges H f, ¬ e.IsDiag := by
    intro e he
    rcases mem_image.mp he with ⟨e0, he0, rfl⟩
    induction e0 using Sym2.ind with
    | _ u v =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff]
      exact hdist.1.ne (H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he0))
  have hfix_edge : ∀ e ∈ embedEdges H f, Sym2.map (dihedralAct _ g) e = e := by
    intro e he
    have hmem : Sym2.map (dihedralAct _ g) e ∈ embedEdges H f := by
      rw [← hstab]; exact mem_image.mpr ⟨e, he, rfl⟩
    rcases mem_image.mp he with ⟨e1, he1, rfl⟩
    rcases mem_image.mp hmem with ⟨e2, he2, hEq⟩
    induction e1 using Sym2.ind with
    | _ u1 v1 =>
      induction e2 using Sym2.ind with
      | _ u2 v2 =>
        have ha1 := SimpleGraph.mem_edgeFinset.mp he1
        have ha2 := SimpleGraph.mem_edgeFinset.mp he2
        have hdeq : absDist r m (f u1) (f v1) = absDist r m (f u2) (f v2) := by
          rw [← absDist_dihedralAct g (f u1) (f v1)]
          simp only [Sym2.map_mk, Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, absDist_symm]
        have hs := hdist.2 u1 v1 u2 v2 ha1 ha2 hdeq
        rw [← hEq, hs]
  cases g with
  | mk b a =>
    cases b
    · have ha0 : a = 0 := cyclic_edge_stabilizer_trivial hm (embedEdges H f) hE_card hno_diag a
        (by
          have hfn : dihedralAct (2 * r * m + 1) (false, a) = fun x => x + a := by funext x; rfl
          rwa [← hfn])
      subst ha0; rfl
    · exfalso
      rcases hΔ with ⟨w, hw⟩
      rcases Finset.one_lt_card.mp (by omega : 1 < (H.neighborFinset w).card) with ⟨u₁, hu₁, u₂, hu₂, hu12⟩
      have ha1 : H.Adj w u₁ := (SimpleGraph.mem_neighborFinset H w u₁).mp hu₁
      have ha2 : H.Adj w u₂ := (SimpleGraph.mem_neighborFinset H w u₂).mp hu₂
      have hfix1 := hfix_edge s(f w, f u₁) (mem_image.mpr ⟨s(w, u₁), SimpleGraph.mem_edgeFinset.mpr ha1, rfl⟩)
      have hfix2 := hfix_edge s(f w, f u₂) (mem_image.mpr ⟨s(w, u₂), SimpleGraph.mem_edgeFinset.mpr ha2, rfl⟩)
      simp only [Sym2.map_mk, dihedralAct, ↓reduceIte, Sym2.eq_iff] at hfix1 hfix2
      have hodd_inj : ∀ x y : ZMod (2 * r * m + 1), a - x = x → a - y = y → x = y := by
        intro x y hx hy
        have h2 : (2 : ZMod (2 * r * m + 1)) * (x - y) = 0 := by
          have e1 : x + x = a := by linear_combination -hx
          have e2 : y + y = a := by linear_combination -hy
          linear_combination e1 - e2
        have hcop : Nat.Coprime 2 (2 * r * m + 1) := Nat.coprime_two_left.mpr ⟨r * m, by ring⟩
        have hunit : IsUnit (2 : ZMod (2 * r * m + 1)) := (ZMod.isUnit_iff_coprime 2 _).mpr hcop
        exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp h2)
      rcases hfix1 with ⟨h1w, h1u⟩ | ⟨h1w, _⟩ <;> rcases hfix2 with ⟨h2w, h2u⟩ | ⟨h2w, _⟩
      · exact hu12 (hdist.1 (hodd_inj _ _ h1u h2u))
      · exact H.ne_of_adj ha1 (hdist.1 (hodd_inj _ _ h1w h1u))
      · exact H.ne_of_adj ha2 (hdist.1 (hodd_inj _ _ h2w h2u))
      · exact hu12 (hdist.1 (h1w.symm.trans h2w))

/-- **Exact First-Moment `D_N` Existence Theorem (Cyclic `r`-Partitions)**:
If `H` has `m ≥ 1` edges, some vertex of degree `≥ 2`, `v₀ : Fin k`, `AutSet` is any finite set
of graph automorphisms of `H`, and
  `(Idist0 H v₀).card * r ^ m < 2 * AutSet.card * (r * m).choose m`,
then there exists a balanced `m`-coloring of `K_{2*r*m+1}` with NO rainbow copy of `H`! -/
theorem exists_rainbow_free_cyclic_of_bound {k r m : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (v₀ : Fin k)
    (hcard_E : H.edgeFinset.card = m)
    (hΔ : ∃ v : Fin k, 2 ≤ (H.neighborFinset v).card)
    (AutSet : Finset (Equiv.Perm (Fin k)))
    (hAut : ∀ σ ∈ AutSet, ∀ u v : Fin k, H.Adj (σ u) (σ v) ↔ H.Adj u v)
    (hbound : (Idist0 (r := r) (m := m) H v₀).card * r ^ m < 2 * AutSet.card * (r * m).choose m) :
    ∃ c : BalancedColoring (2 * r * m + 1) m (2 * r), ¬ HasRainbow c H := by
  classical
  let N := 2 * r * m + 1
  have : NeZero N := ⟨by omega⟩
  have hAut_pos : 0 < AutSet.card := by
    by_contra h0; have : AutSet.card = 0 := by omega
    rw [this] at hbound; simp at hbound
  let Parts : Finset (Fin (r * m) → Fin m) := Finset.univ.filter (IsBalancedCyclicPartition r m)
  have hParts_pos : 0 < Parts.card := by
    let π0 : Fin (r * m) → Fin m := fun d => ⟨d.val / r, Nat.div_lt_of_lt_mul d.isLt⟩
    refine Finset.card_pos.mpr ⟨π0, mem_filter.mpr ⟨mem_univ _, fun col => ?_⟩⟩
    have hbij : (Finset.univ.filter (fun d : Fin (r * m) => π0 d = col)).card = (Finset.univ : Finset (Fin r)).card := by
      refine Finset.card_bij (fun d _ => (⟨d.val % r, Nat.mod_lt d.val hr⟩ : Fin r)) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro d₁ hd₁ d₂ hd₂ hmod
        have e1 : d₁.val / r = col.val := congrArg Fin.val (mem_filter.mp hd₁).2
        have e2 : d₂.val / r = col.val := congrArg Fin.val (mem_filter.mp hd₂).2
        have em : d₁.val % r = d₂.val % r := congrArg Fin.val hmod
        have h1 := Nat.div_add_mod d₁.val r
        have h2 := Nat.div_add_mod d₂.val r
        exact Fin.ext (by rw [e1, em] at h1; rw [e2] at h2; omega)
      · intro j _
        have hlt : col.val * r + j.val < r * m := by
          have hc : col.val + 1 ≤ m := col.isLt
          have h1 : col.val * r + j.val < (col.val + 1) * r := by rw [Nat.add_mul, one_mul]; omega
          exact lt_of_lt_of_le h1 (by rw [mul_comm r m]; exact Nat.mul_le_mul_right r hc)
        refine ⟨⟨col.val * r + j.val, hlt⟩, mem_filter.mpr ⟨mem_univ _, Fin.ext ?_⟩, Fin.ext ?_⟩
        · dsimp [π0]; rw [mul_comm col.val r, Nat.mul_add_div hr, Nat.div_eq_of_lt j.isLt, add_zero]
        · dsimp; rw [mul_comm col.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    simpa using hbij
  -- Full set IdistAll = ZMod N × Idist0 (bijection via translation)
  let IdistAll : Finset (Fin k → ZMod N) := Finset.univ.filter (isDistDist H)
  have hIdistAll_card : IdistAll.card = N * (Idist0 (r := r) (m := m) H v₀).card := by
    have hbij : IdistAll.card = ((Finset.univ : Finset (ZMod N)) ×ˢ Idist0 (r := r) (m := m) H v₀).card := by
      refine Finset.card_bij (fun f _ => (f v₀, fun i => f i - f v₀)) ?_ ?_ ?_
      · intro f hf
        have hd := (mem_filter.mp hf).2
        refine mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, sub_self _, ?_, ?_⟩⟩
        · intro i j h; exact hd.1 (sub_left_inj.mp h)
        · intro u₁ v₁ u₂ v₂ h1 h2 hdeq
          apply hd.2 u₁ v₁ u₂ v₂ h1 h2
          rwa [show absDist r m (f u₁ - f v₀) (f v₁ - f v₀) = absDist r m (f u₁) (f v₁) by
                rw [absDist_eq_iff]; left; ring,
              show absDist r m (f u₂ - f v₀) (f v₂ - f v₀) = absDist r m (f u₂) (f v₂) by
                rw [absDist_eq_iff]; left; ring] at hdeq
      · intro f₁ _ f₂ _ h
        rcases Prod.mk.inj h with ⟨h0, hdiff⟩
        funext i
        have := congrFun hdiff i
        exact sub_left_inj.mp (by rw [h0] at this; exact this)
      · rintro ⟨a, f₀⟩ h
        rcases mem_product.mp h with ⟨_, hf₀⟩
        rcases (mem_filter.mp hf₀).2 with ⟨hf0_zero, hf0_dist⟩
        refine ⟨fun i => f₀ i + a, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
        · intro i j h; exact hf0_dist.1 (add_right_cancel h)
        · intro u₁ v₁ u₂ v₂ h1 h2 hdeq
          apply hf0_dist.2 u₁ v₁ u₂ v₂ h1 h2
          rwa [show absDist r m (f₀ u₁ + a) (f₀ v₁ + a) = absDist r m (f₀ u₁) (f₀ v₁) by
                rw [absDist_eq_iff]; left; ring,
              show absDist r m (f₀ u₂ + a) (f₀ v₂ + a) = absDist r m (f₀ u₂) (f₀ v₂) by
                rw [absDist_eq_iff]; left; ring] at hdeq
        · dsimp only at hf0_zero
          refine Prod.ext (by simp [hf0_zero]) (by funext i; simp [hf0_zero])
    rw [hbij, Finset.card_product, Finset.card_univ, ZMod.card]
  -- Unlabeled edge sets Uedges and fiber bound: AutSet.card * Uedges.card ≤ IdistAll.card
  let Uedges : Finset (Finset (Sym2 (ZMod N))) := IdistAll.image (embedEdges H)
  have hU_mul_Aut : Uedges.card * AutSet.card ≤ IdistAll.card := by
    have hfiber : ∀ E ∈ Uedges, AutSet.card ≤ (IdistAll.filter (fun f => embedEdges H f = E)).card := by
      intro E hE
      rcases mem_image.mp hE with ⟨f, hf, rfl⟩
      have hd := (mem_filter.mp hf).2
      have hsub : AutSet.image (fun σ : Equiv.Perm (Fin k) => f ∘ (σ : Fin k → Fin k)) ⊆ IdistAll.filter (fun g => embedEdges H g = embedEdges H f) := by
        intro g hg
        rcases mem_image.mp hg with ⟨σ, hσ, rfl⟩
        have hσ_adj := hAut σ hσ
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd.1.comp σ.injective, ?_⟩, ?_⟩
        · intro u₁ v₁ u₂ v₂ h1 h2 hdeq
          have hs := hd.2 (σ u₁) (σ v₁) (σ u₂) (σ v₂) ((hσ_adj u₁ v₁).mpr h1) ((hσ_adj u₂ v₂).mpr h2) hdeq
          rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨σ.injective e1, σ.injective e2⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨σ.injective e1, σ.injective e2⟩)
        · ext e; simp only [embedEdges, mem_image]
          constructor
          · rintro ⟨e0, he0, rfl⟩
            refine ⟨Sym2.map σ e0, ?_, by induction e0 using Sym2.ind with | _ u v => rfl⟩
            induction e0 using Sym2.ind with
            | _ u v => exact SimpleGraph.mem_edgeFinset.mpr ((hσ_adj u v).mpr (SimpleGraph.mem_edgeFinset.mp he0))
          · rintro ⟨e0, he0, rfl⟩
            refine ⟨Sym2.map σ.symm e0, ?_, by
              induction e0 using Sym2.ind with | _ u v => simp [Function.comp]⟩
            induction e0 using Sym2.ind with
            | _ u v =>
              have := SimpleGraph.mem_edgeFinset.mp he0
              exact SimpleGraph.mem_edgeFinset.mpr ((hσ_adj (σ.symm u) (σ.symm v)).mp (by simpa using this))
      have hinj : Set.InjOn (fun σ : Equiv.Perm (Fin k) => f ∘ (σ : Fin k → Fin k)) (AutSet : Set (Equiv.Perm (Fin k))) := by
        intro σ₁ _ σ₂ _ heq; apply Equiv.ext; intro i
        exact hd.1 (congrFun heq i)
      calc AutSet.card = (AutSet.image (fun σ : Equiv.Perm (Fin k) => f ∘ (σ : Fin k → Fin k))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hsum : ∑ E ∈ Uedges, (IdistAll.filter (fun f => embedEdges H f = E)).card = IdistAll.card := by
      have hdisj : (Uedges : Set (Finset (Sym2 (ZMod N)))).PairwiseDisjoint
          (fun E => IdistAll.filter (fun f => embedEdges H f = E)) := by
        intro E₁ _ E₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro f h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [← Finset.card_biUnion hdisj]
      congr 1; ext f; simp only [mem_biUnion, mem_filter]
      exact ⟨fun ⟨_, _, hf, _⟩ => hf, fun hf => ⟨embedEdges H f, mem_image.mpr ⟨f, hf, rfl⟩, hf, rfl⟩⟩
    calc Uedges.card * AutSet.card
        = ∑ _E ∈ Uedges, AutSet.card := by simp
      _ ≤ ∑ E ∈ Uedges, (IdistAll.filter (fun f => embedEdges H f = E)).card := Finset.sum_le_sum hfiber
      _ = IdistAll.card := hsum
  -- Distance set of an edge set E ⊆ Sym2 (ZMod N)
  let edgeDistSet (E : Finset (Sym2 (ZMod N))) : Finset (Fin (r * m)) :=
    Finset.univ.filter (fun d => ∃ e ∈ E, absDist r m e.out.1 e.out.2 = d.val + 1)
  have hED_card : ∀ E ∈ Uedges, (edgeDistSet E).card = m := by
    intro E hE
    rcases mem_image.mp hE with ⟨f, hf, rfl⟩
    have hd := (mem_filter.mp hf).2
    have hE_card : (embedEdges H f).card = m := by
      rw [embedEdges, Finset.card_image_of_injective _ (Sym2.map.injective hd.1), hcard_E]
    have hdist_inj : ∀ e₁ ∈ embedEdges H f, ∀ e₂ ∈ embedEdges H f,
        absDist r m e₁.out.1 e₁.out.2 = absDist r m e₂.out.1 e₂.out.2 → e₁ = e₂ := by
      intro e₁ h1 e₂ h2 hdeq
      rcases mem_image.mp h1 with ⟨a1, ha1, rfl⟩
      rcases mem_image.mp h2 with ⟨a2, ha2, rfl⟩
      induction a1 using Sym2.ind with | _ u1 v1 =>
      induction a2 using Sym2.ind with | _ u2 v2 =>
        have hda : ∀ (u v : Fin k), absDist r m (Sym2.map f s(u, v)).out.1 (Sym2.map f s(u, v)).out.2 =
            absDist r m (f u) (f v) := fun u v => by
          have ho : s((Sym2.map f s(u, v)).out.1, (Sym2.map f s(u, v)).out.2) = s(f u, f v) := Quot.out_eq _
          rcases Sym2.eq_iff.mp ho with ⟨x, y⟩ | ⟨x, y⟩
          · rw [x, y]
          · rw [x, y, absDist_symm]
        rw [hda u1 v1, hda u2 v2] at hdeq
        have hs := hd.2 u1 v1 u2 v2 (SimpleGraph.mem_edgeFinset.mp ha1) (SimpleGraph.mem_edgeFinset.mp ha2) hdeq
        rw [hs]
    refine Eq.trans ?_ hE_card
    refine Finset.card_bij (fun d hd_mem => Classical.choose (mem_filter.mp hd_mem).2) ?_ ?_ ?_
    · intro d hd_mem; exact (Classical.choose_spec (mem_filter.mp hd_mem).2).1
    · intro d₁ h1 d₂ h2 heq
      have s1 := (Classical.choose_spec (mem_filter.mp h1).2).2
      have s2 := (Classical.choose_spec (mem_filter.mp h2).2).2
      rw [heq] at s1; exact Fin.ext (by omega)
    · intro e he
      rcases mem_image.mp he with ⟨a, ha, rfl⟩
      have hne : (Sym2.map f a).out.1 ≠ (Sym2.map f a).out.2 := by
        induction a using Sym2.ind with | _ u v =>
          have ho : s((Sym2.map f s(u, v)).out.1, (Sym2.map f s(u, v)).out.2) = s(f u, f v) := Quot.out_eq _
          have hfne := hd.1.ne (H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp ha))
          rcases Sym2.eq_iff.mp ho with ⟨x, y⟩ | ⟨x, y⟩
          · rw [x, y]; exact hfne
          · rw [x, y]; exact hfne.symm
      rcases absDist_eq_distZ (Sym2.map f a).out.1 (Sym2.map f a).out.2 hne with ⟨d, hd_eq, _⟩
      have hdm : d ∈ edgeDistSet (embedEdges H f) := mem_filter.mpr ⟨mem_univ _, Sym2.map f a, he, hd_eq⟩
      refine ⟨d, hdm, ?_⟩
      have hs := Classical.choose_spec (mem_filter.mp hdm).2
      exact hdist_inj _ hs.1 _ he (hs.2.trans hd_eq.symm)
  -- Double counting: for ANY S ⊆ Fin (r*m) of card m, (r*m).choose m * #{π ∈ Parts : InjOn π S} = Parts.card * r^m
  have hcount_S : ∀ S : Finset (Fin (r * m)), S.card = m →
      (r * m).choose m * (Parts.filter (fun π => Set.InjOn π (S : Set (Fin (r * m))))).card =
      Parts.card * r ^ m := by
    intro S hS
    let GoodPairs := (Parts ×ˢ (Finset.univ : Finset (Fin (r * m))).powersetCard m).filter
      (fun p => Set.InjOn p.1 (p.2 : Set (Fin (r * m))))
    have hRHS : GoodPairs.card = Parts.card * r ^ m := by
      have hfix : ∀ π ∈ Parts,
          (((Finset.univ : Finset (Fin (r * m))).powersetCard m).filter (fun (T : Finset (Fin (r * m))) => Set.InjOn π (T : Set (Fin (r * m))))).card = r ^ m := by
        intro π hπ
        have hbal := (mem_filter.mp hπ).2
        let Ccls (c : Fin m) : Finset (Fin (r * m)) := Finset.univ.filter (fun d => π d = c)
        have hbij : (((Finset.univ : Finset (Fin (r * m))).powersetCard m).filter (fun (T : Finset (Fin (r * m))) => Set.InjOn π (T : Set (Fin (r * m))))).card =
            (Fintype.piFinset Ccls).card := by
          refine Finset.card_bij (fun T _ => fun c =>
            if hc : ∃ d ∈ T, π d = c then Classical.choose hc else ⟨0, Nat.mul_pos hr hm⟩) ?_ ?_ ?_
          · intro T hT
            rcases mem_filter.mp hT with ⟨hTpc, hTinj⟩
            have hsurj : ∀ c : Fin m, ∃ d ∈ T, π d = c := fun c => by
              have hfull : T.image π = Finset.univ := Finset.eq_univ_of_card _
                (by rw [Finset.card_image_of_injOn (fun x hx y hy h => hTinj hx hy h), (mem_powersetCard.mp hTpc).2, Fintype.card_fin])
              exact mem_image.mp (by rw [hfull]; exact mem_univ c)
            rw [Fintype.mem_piFinset]; intro c; rw [dif_pos (hsurj c)]
            exact mem_filter.mpr ⟨mem_univ _, (Classical.choose_spec (hsurj c)).2⟩
          · intro T₁ hT₁ T₂ hT₂ heq
            have h1 := mem_filter.mp hT₁; have h2 := mem_filter.mp hT₂
            have hsurj1 : ∀ c : Fin m, ∃ d ∈ T₁, π d = c := fun c => by
              have hfull : T₁.image π = Finset.univ := Finset.eq_univ_of_card _
                (by rw [Finset.card_image_of_injOn h1.2, (mem_powersetCard.mp h1.1).2, Fintype.card_fin])
              exact mem_image.mp (by rw [hfull]; exact mem_univ c)
            have hsurj2 : ∀ c : Fin m, ∃ d ∈ T₂, π d = c := fun c => by
              have hfull : T₂.image π = Finset.univ := Finset.eq_univ_of_card _
                (by rw [Finset.card_image_of_injOn h2.2, (mem_powersetCard.mp h2.1).2, Fintype.card_fin])
              exact mem_image.mp (by rw [hfull]; exact mem_univ c)
            ext d; constructor
            · intro hd1
              have hc := congrFun heq (π d)
              rw [dif_pos (hsurj1 (π d)), dif_pos (hsurj2 (π d))] at hc
              have hd_eq : Classical.choose (hsurj1 (π d)) = d :=
                h1.2 (Classical.choose_spec (hsurj1 (π d))).1 hd1 (Classical.choose_spec (hsurj1 (π d))).2
              rw [← hd_eq, hc]; exact (Classical.choose_spec (hsurj2 (π d))).1
            · intro hd2
              have hc := congrFun heq (π d)
              rw [dif_pos (hsurj1 (π d)), dif_pos (hsurj2 (π d))] at hc
              have hd_eq : Classical.choose (hsurj2 (π d)) = d :=
                h2.2 (Classical.choose_spec (hsurj2 (π d))).1 hd2 (Classical.choose_spec (hsurj2 (π d))).2
              rw [← hd_eq, ← hc]; exact (Classical.choose_spec (hsurj1 (π d))).1
          · intro g hg
            rw [Fintype.mem_piFinset] at hg
            have hginj : Function.Injective g := fun c₁ c₂ h => by
              have h1 := (mem_filter.mp (hg c₁)).2; have h2 := (mem_filter.mp (hg c₂)).2
              rw [h] at h1; exact h1.symm.trans h2
            let T : Finset (Fin (r * m)) := Finset.univ.image g
            have hTcard : T.card = m := by
              rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
            have hTinj : Set.InjOn π (T : Set (Fin (r * m))) := by
              intro d₁ hd1 d₂ hd2 hp
              rcases mem_image.mp hd1 with ⟨c₁, _, rfl⟩
              rcases mem_image.mp hd2 with ⟨c₂, _, rfl⟩
              rw [(mem_filter.mp (hg c₁)).2, (mem_filter.mp (hg c₂)).2] at hp; rw [hp]
            refine ⟨T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hTcard⟩, hTinj⟩, ?_⟩
            funext c
            have hex_c : ∃ d ∈ T, π d = c := ⟨g c, mem_image.mpr ⟨c, mem_univ c, rfl⟩, (mem_filter.mp (hg c)).2⟩
            rw [dif_pos hex_c]
            exact hTinj (Classical.choose_spec hex_c).1 (mem_image.mpr ⟨c, mem_univ c, rfl⟩)
              ((Classical.choose_spec hex_c).2.trans (mem_filter.mp (hg c)).2.symm)
        rw [hbij, Fintype.card_piFinset]
        have hcard : ∀ c, (Ccls c).card = r := hbal
        simp only [hcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc GoodPairs.card
          = ∑ π ∈ Parts, (((Finset.univ : Finset (Fin (r * m))).powersetCard m).filter (fun (T : Finset (Fin (r * m))) => Set.InjOn π (T : Set (Fin (r * m))))).card := by
            simp only [GoodPairs, Finset.card_filter, Finset.sum_product]
        _ = ∑ _π ∈ Parts, r ^ m := Finset.sum_congr rfl hfix
        _ = Parts.card * r ^ m := by simp
    have hconst : ∀ T ∈ (Finset.univ : Finset (Fin (r * m))).powersetCard m,
        (Parts.filter (fun π => Set.InjOn π (T : Set (Fin (r * m))))).card =
        (Parts.filter (fun π => Set.InjOn π (S : Set (Fin (r * m))))).card := by
      intro T hT
      have hTcard : T.card = m := (mem_powersetCard.mp hT).2
      have hSc_card : (Finset.univ \ S).card = (Finset.univ \ T).card := by
        have h1 := Finset.card_sdiff_add_card_eq_card (subset_univ S)
        have h2 := Finset.card_sdiff_add_card_eq_card (subset_univ T)
        omega
      let eST : S ≃ T := Fintype.equivOfCardEq (by simp [hS, hTcard])
      let eRest : (↑(Finset.univ \ S) : Type) ≃ (↑(Finset.univ \ T) : Type) :=
        Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hSc_card])
      let σ : Equiv.Perm (Fin (r * m)) := {
        toFun := fun x => if hx : x ∈ S then (eST ⟨x, hx⟩).1 else (eRest ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).1
        invFun := fun y => if hy : y ∈ T then (eST.symm ⟨y, hy⟩).1 else (eRest.symm ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩).1
        left_inv := fun x => by
          by_cases hx : x ∈ S
          · dsimp only; rw [dif_pos hx, dif_pos (eST ⟨x, hx⟩).2]; simp
          · dsimp only; rw [dif_neg hx, dif_neg (mem_sdiff.mp (eRest ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).2).2]; simp
        right_inv := fun y => by
          by_cases hy : y ∈ T
          · dsimp only; rw [dif_pos hy, dif_pos (eST.symm ⟨y, hy⟩).2]; simp
          · dsimp only; rw [dif_neg hy, dif_neg (mem_sdiff.mp (eRest.symm ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩).2).2]; simp
      }
      have hσS : ∀ x ∈ S, σ x ∈ T := fun x hx => by dsimp [σ]; rw [dif_pos hx]; exact (eST ⟨x, hx⟩).2
      have hσT : ∀ y ∈ T, σ.symm y ∈ S := fun y hy => by dsimp [σ]; rw [dif_pos hy]; exact (eST.symm ⟨y, hy⟩).2
      refine Finset.card_bij (fun π _ => π ∘ σ) ?_ ?_ ?_
      · intro π hπ
        rcases mem_filter.mp hπ with ⟨hπP, hπInj⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun col => ?_⟩, ?_⟩
        · have hb := (mem_filter.mp hπP).2 col
          refine Eq.trans ?_ hb
          refine Finset.card_bij (fun x _ => σ x)
            (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
            (fun _ _ _ _ h => σ.injective h)
            (fun y hy => ⟨σ.symm y, mem_filter.mpr ⟨mem_univ _, by simpa [Function.comp] using (mem_filter.mp hy).2⟩, by simp⟩)
        · intro x₁ hx₁ x₂ hx₂ heq
          exact σ.injective (hπInj (hσS x₁ hx₁) (hσS x₂ hx₂) heq)
      · intro π₁ _ π₂ _ heq; funext y
        have := congrFun heq (σ.symm y); simpa [Function.comp] using this
      · intro π' hπ'
        rcases mem_filter.mp hπ' with ⟨hπ'P, hπ'Inj⟩
        refine ⟨π' ∘ σ.symm, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun col => ?_⟩, ?_⟩, by funext x; simp [Function.comp]⟩
        · have hb := (mem_filter.mp hπ'P).2 col
          refine Eq.trans ?_ hb
          refine Finset.card_bij (fun y _ => σ.symm y)
            (fun y hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩)
            (fun _ _ _ _ h => σ.symm.injective h)
            (fun x hx => ⟨σ x, mem_filter.mpr ⟨mem_univ _, by simpa [Function.comp] using (mem_filter.mp hx).2⟩, by simp⟩)
        · intro y₁ hy₁ y₂ hy₂ heq
          exact σ.symm.injective (hπ'Inj (hσT y₁ hy₁) (hσT y₂ hy₂) heq)
    have hLHS : GoodPairs.card =
        (r * m).choose m * (Parts.filter (fun π => Set.InjOn π (S : Set (Fin (r * m))))).card := by
      calc GoodPairs.card
          = ∑ T ∈ (Finset.univ : Finset (Fin (r * m))).powersetCard m,
              (Parts.filter (fun π => Set.InjOn π (T : Set (Fin (r * m))))).card := by
            simp only [GoodPairs, Finset.card_filter, Finset.sum_product_right]
        _ = ∑ _T ∈ (Finset.univ : Finset (Fin (r * m))).powersetCard m,
              (Parts.filter (fun π => Set.InjOn π (S : Set (Fin (r * m))))).card :=
            Finset.sum_congr rfl hconst
        _ = (r * m).choose m * (Parts.filter (fun π => Set.InjOn π (S : Set (Fin (r * m))))).card := by
            simp [Finset.card_powersetCard, Fintype.card_fin]
    exact hLHS.symm.trans hRHS
  -- Bad edge sets for each π ∈ Parts
  let badEdgeSets (π : Fin (r * m) → Fin m) : Finset (Finset (Sym2 (ZMod N))) :=
    Uedges.filter (fun E => Set.InjOn π (edgeDistSet E : Set (Fin (r * m))))
  have hsum_bad : (r * m).choose m * (∑ π ∈ Parts, (badEdgeSets π).card) = Uedges.card * (Parts.card * r ^ m) := by
    have hswap : ∑ π ∈ Parts, (badEdgeSets π).card =
        ∑ E ∈ Uedges, (Parts.filter (fun π => Set.InjOn π (edgeDistSet E : Set (Fin (r * m))))).card := by
      simp only [badEdgeSets, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc ∑ E ∈ Uedges, (r * m).choose m * (Parts.filter (fun π => Set.InjOn π (edgeDistSet E : Set (Fin (r * m))))).card
        = ∑ _E ∈ Uedges, Parts.card * r ^ m :=
          Finset.sum_congr rfl fun E hE => hcount_S (edgeDistSet E) (hED_card E hE)
      _ = Uedges.card * (Parts.card * r ^ m) := by simp
  -- D_N invariance: every nonempty badEdgeSets π contains an entire orbit of size 2 * N!
  have hbad_ge : ∀ π : Fin (r * m) → Fin m, (badEdgeSets π).Nonempty → 2 * N ≤ (badEdgeSets π).card := by
    intro π ⟨E₀, hE₀⟩
    rcases mem_filter.mp hE₀ with ⟨hE₀_U, hE₀_inj⟩
    rcases mem_image.mp hE₀_U with ⟨f₀, hf₀, rfl⟩
    have hd₀ := (mem_filter.mp hf₀).2
    let orb : Finset (Finset (Sym2 (ZMod N))) :=
      (Finset.univ : Finset (Bool × ZMod N)).image (fun g => (embedEdges H f₀).image (Sym2.map (dihedralAct N g)))
    have horb_card : orb.card = 2 * N := by
      have hinj : Function.Injective (fun g : Bool × ZMod N => (embedEdges H f₀).image (Sym2.map (dihedralAct N g))) := by
        intro g₁ g₂ hEq
        dsimp only at hEq
        let dihedralInv : Bool × ZMod N → Bool × ZMod N
          | (false, a) => (false, -a)
          | (true, a) => (true, a)
        have hg1i : ∀ x : ZMod N, dihedralAct N (dihedralInv g₁) (dihedralAct N g₁ x) = x := by
          intro x; rcases g₁ with ⟨b, a⟩; cases b <;> (dsimp [dihedralInv, dihedralAct]; ring)
        have hinv2 : ∀ y : ZMod N, dihedralAct N g₁ (dihedralAct N (dihedralInv g₁) y) = y := by
          intro y; rcases g₁ with ⟨b, a⟩; cases b <;> (dsimp [dihedralInv, dihedralAct]; ring)
        have hcomp : ∀ h₁ h₂ : Bool × ZMod N, ∃ h : Bool × ZMod N,
            ∀ x : ZMod N, dihedralAct N h x = dihedralAct N h₁ (dihedralAct N h₂ x) := by
          rintro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
          cases b₁ <;> cases b₂
          · exact ⟨(false, a₂ + a₁), fun x => by dsimp [dihedralAct]; ring⟩
          · exact ⟨(true, a₂ + a₁), fun x => by dsimp [dihedralAct]; ring⟩
          · exact ⟨(true, a₁ - a₂), fun x => by dsimp [dihedralAct]; ring⟩
          · exact ⟨(false, a₁ - a₂), fun x => by dsimp [dihedralAct]; ring⟩
        let g1i := dihedralInv g₁
        rcases hcomp g1i g₂ with ⟨g', hg'⟩
        have hstab_g : (embedEdges H f₀).image (Sym2.map (dihedralAct N g')) = embedEdges H f₀ := by
          have h1 : ((embedEdges H f₀).image (Sym2.map (dihedralAct N g₁))).image (Sym2.map (dihedralAct N g1i)) =
              embedEdges H f₀ := by
            rw [Finset.image_image]
            calc (embedEdges H f₀).image (Sym2.map (dihedralAct N g1i) ∘ Sym2.map (dihedralAct N g₁))
                = (embedEdges H f₀).image id := Finset.image_congr fun e _ => by
                    induction e using Sym2.ind with | _ x y => simp [g1i, hg1i]
              _ = embedEdges H f₀ := Finset.image_id
          have h2 : ((embedEdges H f₀).image (Sym2.map (dihedralAct N g₂))).image (Sym2.map (dihedralAct N g1i)) =
              (embedEdges H f₀).image (Sym2.map (dihedralAct N g')) := by
            rw [Finset.image_image]
            refine Finset.image_congr fun e _ => ?_
            induction e using Sym2.ind with | _ x y => simp [hg']
          rw [hEq] at h1
          exact h2.symm.trans h1
        have hg_id := dihedral_stabilizer_trivial_of_distinct_dist hm H hΔ f₀ hcard_E hd₀ g' hstab_g
        have hfun : ∀ x : ZMod N, dihedralAct N g₁ x = dihedralAct N g₂ x := fun x => by
          have hstep : dihedralAct N g1i (dihedralAct N g₂ x) = x := by
            rw [← hg' x, hg_id]; simp [dihedralAct]
          have := congrArg (dihedralAct N g₁) hstep
          rw [hinv2] at this
          exact this.symm
        have h0 := hfun 0; have h1 := hfun 1
        cases g₁ with | mk b₁ a₁ =>
        cases g₂ with | mk b₂ a₂ =>
        cases b₁ <;> cases b₂
        · dsimp [dihedralAct] at h0; exact Prod.ext rfl (by simpa using h0)
        · exfalso; dsimp [dihedralAct] at h0 h1
          have h2 : (2 : ZMod N) = 0 := by linear_combination h1 - h0
          have h2val := congrArg ZMod.val h2
          rw [ZMod.val_zero, show (2 : ZMod N).val = 2 from ZMod.val_natCast_of_lt (by dsimp [N]; have := Nat.mul_pos hr hm; rw [mul_assoc]; omega)] at h2val
          omega
        · exfalso; dsimp [dihedralAct] at h0 h1
          have h2 : (2 : ZMod N) = 0 := by linear_combination h0 - h1
          have h2val := congrArg ZMod.val h2
          rw [ZMod.val_zero, show (2 : ZMod N).val = 2 from ZMod.val_natCast_of_lt (by dsimp [N]; have := Nat.mul_pos hr hm; rw [mul_assoc]; omega)] at h2val
          omega
        · dsimp [dihedralAct] at h0; exact Prod.ext rfl (by simpa using h0)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod, ZMod.card]; simp
    have horb_sub : orb ⊆ badEdgeSets π := by
      intro E hE
      rcases mem_image.mp hE with ⟨g, _, rfl⟩
      let fg : Fin k → ZMod N := dihedralAct N g ∘ f₀
      have hfg_dist : isDistDist H fg := ⟨(dihedralAct_injective N g).comp hd₀.1,
        fun u₁ v₁ u₂ v₂ h1 h2 hdeq => hd₀.2 u₁ v₁ u₂ v₂ h1 h2 (by
          change absDist r m (dihedralAct N g (f₀ u₁)) (dihedralAct N g (f₀ v₁)) =
                 absDist r m (dihedralAct N g (f₀ u₂)) (dihedralAct N g (f₀ v₂)) at hdeq
          rwa [absDist_dihedralAct, absDist_dihedralAct] at hdeq)⟩
      have hfg_E : embedEdges H fg = (embedEdges H f₀).image (Sym2.map (dihedralAct N g)) := by
        simp only [embedEdges, Finset.image_image]
        refine Finset.image_congr fun e _ => ?_
        induction e using Sym2.ind with | _ u v => rfl
      have hdist_eq : edgeDistSet (embedEdges H fg) = edgeDistSet (embedEdges H f₀) := by
        ext d; simp only [edgeDistSet, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨e, he, hde⟩
          rw [hfg_E] at he; rcases mem_image.mp he with ⟨e', he', rfl⟩
          refine ⟨e', he', ?_⟩
          have ho : s((Sym2.map (dihedralAct N g) e').out.1, (Sym2.map (dihedralAct N g) e').out.2) =
              Sym2.map (dihedralAct N g) e' := Quot.out_eq _
          induction e' using Sym2.ind with | _ x y =>
            have h1 : absDist r m (Sym2.map (dihedralAct N g) s(x, y)).out.1
                (Sym2.map (dihedralAct N g) s(x, y)).out.2 = absDist r m x y := by
              rcases Sym2.eq_iff.mp ho with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · rw [ha, hb, absDist_dihedralAct]
              · rw [ha, hb, absDist_symm, absDist_dihedralAct]
            have h2 : absDist r m s(x, y).out.1 s(x, y).out.2 = absDist r m x y := by
              have ho2 : s(s(x, y).out.1, s(x, y).out.2) = s(x, y) := Quot.out_eq _
              rcases Sym2.eq_iff.mp ho2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · rw [ha, hb]
              · rw [ha, hb, absDist_symm]
            rw [h2, ← h1]; exact hde
        · rintro ⟨e', he', hde⟩
          refine ⟨Sym2.map (dihedralAct N g) e', by rw [hfg_E]; exact mem_image.mpr ⟨e', he', rfl⟩, ?_⟩
          have ho : s((Sym2.map (dihedralAct N g) e').out.1, (Sym2.map (dihedralAct N g) e').out.2) =
              Sym2.map (dihedralAct N g) e' := Quot.out_eq _
          induction e' using Sym2.ind with | _ x y =>
            have h1 : absDist r m (Sym2.map (dihedralAct N g) s(x, y)).out.1
                (Sym2.map (dihedralAct N g) s(x, y)).out.2 = absDist r m x y := by
              rcases Sym2.eq_iff.mp ho with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · rw [ha, hb, absDist_dihedralAct]
              · rw [ha, hb, absDist_symm, absDist_dihedralAct]
            have h2 : absDist r m s(x, y).out.1 s(x, y).out.2 = absDist r m x y := by
              have ho2 : s(s(x, y).out.1, s(x, y).out.2) = s(x, y) := Quot.out_eq _
              rcases Sym2.eq_iff.mp ho2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · rw [ha, hb]
              · rw [ha, hb, absDist_symm]
            rw [h1, ← h2]; exact hde
      rw [← hfg_E]
      exact mem_filter.mpr ⟨mem_image.mpr ⟨fg, mem_filter.mpr ⟨mem_univ _, hfg_dist⟩, rfl⟩,
        by rwa [hdist_eq]⟩
    exact horb_card ▸ Finset.card_le_card horb_sub
  -- Pigeonhole conclusion!
  have hex_good : ∃ π ∈ Parts, badEdgeSets π = ∅ := by
    by_contra hall; push Not at hall
    have hsum_lb : 2 * N * Parts.card ≤ ∑ π ∈ Parts, (badEdgeSets π).card := by
      calc 2 * N * Parts.card = ∑ _π ∈ Parts, 2 * N := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun π hπ => hbad_ge π (hall π hπ)
    have hmul1 : (r * m).choose m * (2 * N * Parts.card) ≤ Uedges.card * (Parts.card * r ^ m) :=
      le_trans (Nat.mul_le_mul_left _ hsum_lb) (le_of_eq hsum_bad)
    have hmul2 : AutSet.card * (r * m).choose m * (2 * N * Parts.card) ≤
        AutSet.card * Uedges.card * (Parts.card * r ^ m) := by
      have := Nat.mul_le_mul_left AutSet.card hmul1; linarith
    have hmul3 : AutSet.card * Uedges.card ≤ N * (Idist0 (r := r) (m := m) H v₀).card := by
      rw [mul_comm, ← hIdistAll_card]; exact hU_mul_Aut
    have hcomb : (N * Parts.card) * (2 * AutSet.card * (r * m).choose m) ≤
        (N * Parts.card) * ((Idist0 (r := r) (m := m) H v₀).card * r ^ m) := by
      calc (N * Parts.card) * (2 * AutSet.card * (r * m).choose m)
          = AutSet.card * (r * m).choose m * (2 * N * Parts.card) := by ring
        _ ≤ AutSet.card * Uedges.card * (Parts.card * r ^ m) := hmul2
        _ ≤ (N * (Idist0 (r := r) (m := m) H v₀).card) * (Parts.card * r ^ m) :=
            Nat.mul_le_mul_right _ hmul3
        _ = (N * Parts.card) * ((Idist0 (r := r) (m := m) H v₀).card * r ^ m) := by ring
    have hle := Nat.le_of_mul_le_mul_left hcomb (Nat.mul_pos (by omega : 0 < N) hParts_pos)
    omega
  rcases hex_good with ⟨π, hπ, hempty⟩
  refine ⟨cyclicColoring hm π (mem_filter.mp hπ).2, ?_⟩
  rintro ⟨f, hrain⟩
  let fZ : Fin k → ZMod N := fun i => ((f i).val : ZMod N)
  have hfZ_dist : isDistDist H fZ := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      apply f.injective; apply Fin.ext
      have := congrArg ZMod.val hij
      rwa [ZMod.val_natCast_of_lt (f i).isLt, ZMod.val_natCast_of_lt (f j).isLt] at this
    · intro u₁ v₁ u₂ v₂ h1 h2 hdeq
      apply hrain h1 h2
      have hne1 : fZ u₁ ≠ fZ v₁ := fun h => H.ne_of_adj h1 (f.injective (Fin.ext (by
        have := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt (f u₁).isLt, ZMod.val_natCast_of_lt (f v₁).isLt] at this)))
      have hne2 : fZ u₂ ≠ fZ v₂ := fun h => H.ne_of_adj h2 (f.injective (Fin.ext (by
        have := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt (f u₂).isLt, ZMod.val_natCast_of_lt (f v₂).isLt] at this)))
      have hc1 : 0 < absDist r m (fZ u₁) (fZ v₁) ∧ absDist r m (fZ u₁) (fZ v₁) ≤ r * m :=
        ⟨Nat.pos_of_ne_zero fun h => hne1 ((absDist_eq_zero_iff _ _).mp h), absDist_le_rm _ _⟩
      have hc2 : 0 < absDist r m (fZ u₂) (fZ v₂) ∧ absDist r m (fZ u₂) (fZ v₂) ≤ r * m :=
        ⟨Nat.pos_of_ne_zero fun h => hne2 ((absDist_eq_zero_iff _ _).mp h), absDist_le_rm _ _⟩
      change (if h : _ then π ⟨absDist r m (fZ u₁) (fZ v₁) - 1, _⟩ else _) =
             (if h : _ then π ⟨absDist r m (fZ u₂) (fZ v₂) - 1, _⟩ else _)
      rw [dif_pos hc1, dif_pos hc2, show (⟨absDist r m (fZ u₁) (fZ v₁) - 1, by omega⟩ : Fin (r * m)) =
        ⟨absDist r m (fZ u₂) (fZ v₂) - 1, by omega⟩ from Fin.ext (by dsimp; rw [hdeq])]
  have hmem_bad : embedEdges H fZ ∈ badEdgeSets π := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨fZ, mem_filter.mpr ⟨mem_univ _, hfZ_dist⟩, rfl⟩, ?_⟩
    intro d₁ hd₁ d₂ hd₂ hπeq
    rcases (mem_filter.mp hd₁).2 with ⟨e₁, he₁, hde₁⟩
    rcases (mem_filter.mp hd₂).2 with ⟨e₂, he₂, hde₂⟩
    rcases mem_image.mp he₁ with ⟨a1, ha1, ha1_eq⟩
    rcases mem_image.mp he₂ with ⟨a2, ha2, ha2_eq⟩
    induction a1 using Sym2.ind with | _ u1 v1 =>
    induction a2 using Sym2.ind with | _ u2 v2 =>
      have h1a := SimpleGraph.mem_edgeFinset.mp ha1
      have h2a := SimpleGraph.mem_edgeFinset.mp ha2
      have hd1' : absDist r m (fZ u1) (fZ v1) = d₁.val + 1 := by
        have ho : s(e₁.out.1, e₁.out.2) = s(fZ u1, fZ v1) := (Quot.out_eq e₁).trans ha1_eq.symm
        rcases Sym2.eq_iff.mp ho with ⟨x, y⟩ | ⟨x, y⟩
        · rw [x, y] at hde₁; exact hde₁
        · rw [x, y, absDist_symm] at hde₁; exact hde₁
      have hd2' : absDist r m (fZ u2) (fZ v2) = d₂.val + 1 := by
        have ho : s(e₂.out.1, e₂.out.2) = s(fZ u2, fZ v2) := (Quot.out_eq e₂).trans ha2_eq.symm
        rcases Sym2.eq_iff.mp ho with ⟨x, y⟩ | ⟨x, y⟩
        · rw [x, y] at hde₂; exact hde₂
        · rw [x, y, absDist_symm] at hde₂; exact hde₂
      have hc1 : 0 < absDist r m (fZ u1) (fZ v1) ∧ absDist r m (fZ u1) (fZ v1) ≤ r * m :=
        ⟨by omega, by have := d₁.isLt; omega⟩
      have hc2 : 0 < absDist r m (fZ u2) (fZ v2) ∧ absDist r m (fZ u2) (fZ v2) ≤ r * m :=
        ⟨by omega, by have := d₂.isLt; omega⟩
      have hcol : (cyclicColoring hm π (mem_filter.mp hπ).2).color (f u1) (f v1) =
          (cyclicColoring hm π (mem_filter.mp hπ).2).color (f u2) (f v2) := by
        change (if h : _ then _ else _) = (if h : _ then _ else _)
        rw [dif_pos hc1, dif_pos hc2]
        have e1' : (⟨absDist r m (fZ u1) (fZ v1) - 1, by omega⟩ : Fin (r * m)) = d₁ := Fin.ext (by dsimp; omega)
        have e2' : (⟨absDist r m (fZ u2) (fZ v2) - 1, by omega⟩ : Fin (r * m)) = d₂ := Fin.ext (by dsimp; omega)
        rw [e1', e2']; exact hπeq
      have hsym := hrain h1a h2a hcol
      have : absDist r m (fZ u1) (fZ v1) = absDist r m (fZ u2) (fZ v2) := by
        dsimp only at hsym
        rcases Sym2.eq_iff.mp hsym with ⟨x, y⟩ | ⟨x, y⟩
        · rw [x, y]
        · rw [x, y, absDist_symm]
      exact Fin.ext (by omega)
  rw [hempty] at hmem_bad
  exact absurd hmem_bad (Finset.notMem_empty _)

/-! ### Section 2: General Bonferroni Lemma, Pair `N_2`, and Recursive Triple `N_3` Bounds -/

/-- General pairwise Bonferroni lower bound on `|⋃_{i ∈ s} T i|`:
`|⋃_{i ∈ s} T i| + ∑_{i < j} |T i ∩ T j| ≥ ∑_i |T i|`. -/
theorem finset_bonferroni_le {α : Type*} [DecidableEq α] (p : ℕ) (T : Fin p → Finset α) :
    ∑ i : Fin p, (T i).card ≤
      (Finset.univ.biUnion T).card +
      ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (fun j : Fin p => i < j), (T i ∩ T j).card := by
  induction p with
  | zero => simp
  | succ p ih =>
    let T' : Fin p → Finset α := fun i => T i.castSucc
    let last := T (Fin.last p)
    have hih := ih T'
    have hun : Finset.univ.biUnion T = Finset.univ.biUnion T' ∪ last := by
      ext x; simp only [mem_biUnion, mem_univ, true_and, mem_union, T', last]
      constructor
      · rintro ⟨i, hi⟩
        cases i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast j => exact Or.inl ⟨j, hi⟩
      · rintro (⟨j, hj⟩ | hl)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last p, hl⟩
    have hsumT : ∑ i : Fin (p + 1), (T i).card = ∑ i : Fin p, (T' i).card + last.card :=
      Fin.sum_univ_castSucc _
    have hinter_last : (Finset.univ.biUnion T' ∩ last).card ≤ ∑ i : Fin p, (T' i ∩ last).card := by
      rw [Finset.biUnion_inter]
      exact Finset.card_biUnion_le
    have hpair_split :
        ∑ i : Fin (p + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (p + 1) => i < j), (T i ∩ T j).card =
        (∑ i : Fin p, ∑ j ∈ Finset.univ.filter (fun j : Fin p => i < j), (T' i ∩ T' j).card) +
        ∑ i : Fin p, (T' i ∩ last).card := by
      rw [Fin.sum_univ_castSucc]
      have hlast0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (p + 1) => Fin.last p < j), (T (Fin.last p) ∩ T j).card = 0 := by
        have : Finset.univ.filter (fun j : Fin (p + 1) => Fin.last p < j) = ∅ := by
          ext j; simp [not_lt.mpr (Fin.le_last j)]
        rw [this, Finset.sum_empty]
      rw [hlast0, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfilt : Finset.univ.filter (fun j : Fin (p + 1) => i.castSucc < j) =
          insert (Fin.last p) ((Finset.univ.filter (fun j : Fin p => i < j)).image Fin.castSucc) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
        cases j using Fin.lastCases with
        | last => simp [Fin.castSucc_lt_last]
        | cast k =>
          simp only [Fin.castSucc_ne_last, false_or, Fin.castSucc_lt_castSucc_iff]
          constructor
          · intro h; exact ⟨k, h, rfl⟩
          · rintro ⟨k', h, heq⟩; exact (Fin.castSucc_injective _ heq) ▸ h
      rw [hfilt, Finset.sum_insert (by simp [Fin.castSucc_ne_last]),
          Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h), add_comm]
    have hcard_un := Finset.card_union_add_card_inter (Finset.univ.biUnion T') last
    rw [← hun] at hcard_un
    rw [hsumT, hpair_split]
    omega

/-- Corollary: `|univ \ ⋃_i T i| ≤ N - ∑_i |T i| + ∑_{i<j} |T i ∩ T j|` (when `∑_i |T i| ≤ N`). -/
lemma card_compl_biUnion_le {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    (T : Fin p → Finset α) (sum_lb : ℕ) (hsum : sum_lb ≤ ∑ i : Fin p, (T i).card)
    (hle : sum_lb ≤ Fintype.card α) :
    (Finset.univ \ Finset.univ.biUnion T).card ≤
      Fintype.card α - sum_lb +
      ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (fun j : Fin p => i < j), (T i ∩ T j).card := by
  have hbon := finset_bonferroni_le p T
  have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.biUnion T))
  rw [Finset.card_univ] at hsd
  omega

/-- Closed-form Pair `(y, z)` upper bound (for `¬ 2 ∣ N ∧ ¬ 3 ∣ N`). -/
def N2Bound (N f0 d : ℕ) : ℕ :=
  (N - f0) * (N - 2 * f0 - 2 * d) + (f0 * f0 - 3 * f0 + 2) + 2 * d * (f0 - 1) + d * d

/-- Closed-form recursive Triple `(y, z, x)` upper bound (for `¬ 2 ∣ N ∧ ¬ 3 ∣ N`).
Uses the 100% unconditional marginal bound `M := N - f0` (each of `y` and `z` avoids `c1 + F0`,
resp. `a1 + F0`). Still yields `K_{6,6,6}` ratio `= 0.992874 < 1` at `N = 649`! -/
def N3Bound (N f0 d : ℕ) : ℕ :=
  let M := N - f0
  let P := N2Bound N f0 d
  P * (N - 3 * f0 - 4 * d - 4)
  + M * (f0 * f0 - 3 * f0 + 2)
  + M * (f0 * f0 - f0)
  + M * (f0 * f0 - 3 * f0 + 2)
  + 2 * M * d * (f0 - 1)
  + 2 * M * d * f0
  + 4 * M * d * f0
  + 2 * M * d * d
  + 4 * M * d * d
  + 7 * M * f0
  + 11 * M * d
  + 2 * M

/-- Helper: unique solution to `c * x = b` in `ZMod N` when `Nat.Coprime c N`. -/
lemma unique_sol_mul_zmod {N c : ℕ} (hcop : Nat.Coprime c N) (b : ZMod N) :
    ∀ x y : ZMod N, (c : ZMod N) * x = b → (c : ZMod N) * y = b → x = y := by
  have hu : IsUnit ((c : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime c N).mpr hcop
  intro x y hx hy
  have : (c : ZMod N) * (x - y) = 0 := by linear_combination hx - hy
  exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp this)

lemma coprime_two_of_odd {N : ℕ} (h2 : ¬ 2 ∣ N) : Nat.Coprime 2 N :=
  (Nat.prime_two.coprime_iff_not_dvd).mpr h2

lemma coprime_three_of_not_dvd {N : ℕ} (h3 : ¬ 3 ∣ N) : Nat.Coprime 3 N :=
  (Nat.prime_three.coprime_iff_not_dvd).mpr h3

/-- **Block 0 Exact Upper Bound**: For `N = 2*r*m + 1` with `¬ 3 ∣ N`, the number of pairs
`(B0, C0)` forming a distinct-distance triangle `(0, B0, C0)` is `≤ (N - 1) * (N - 5)`. -/
theorem card_block0_le {r m : ℕ} (h3 : ¬ 3 ∣ (2 * r * m + 1)) :
    (Finset.univ.filter (fun p : ZMod (2 * r * m + 1) × ZMod (2 * r * m + 1) =>
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1 ∧
      absDist r m 0 p.1 ≠ absDist r m 0 p.2 ∧
      absDist r m 0 p.1 ≠ absDist r m p.1 p.2 ∧
      absDist r m 0 p.2 ≠ absDist r m p.1 p.2)).card ≤
    (2 * r * m + 1 - 1) * (2 * r * m + 1 - 5) := by
  let N := 2 * r * m + 1
  have : NeZero N := ⟨by omega⟩
  have h2 : ¬ 2 ∣ N := by intro ⟨q, hq⟩; dsimp [N] at hq; rw [mul_assoc] at hq; omega
  have hcop2 := coprime_two_of_odd h2
  have hcop3 := coprime_three_of_not_dvd h3
  by_cases hN_ge5 : 5 ≤ N
  swap
  · have hN_eq1 : N = 1 := by
      have : N = 1 ∨ N = 3 := by dsimp [N] at hN_ge5 ⊢; omega
      rcases this with h | h
      · exact h
      · exfalso; have : 2 * r * m + 1 = 3 := h; rw [this] at h3; exact h3 (by decide)
    have hempty : Finset.univ.filter (fun p : ZMod N × ZMod N =>
        p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1 ∧
        absDist r m 0 p.1 ≠ absDist r m 0 p.2 ∧
        absDist r m 0 p.1 ≠ absDist r m p.1 p.2 ∧
        absDist r m 0 p.2 ≠ absDist r m p.1 p.2) = ∅ := by
      ext p; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h1, _⟩; apply h1
      have : Subsingleton (ZMod N) := by rw [hN_eq1]; infer_instance
      exact Subsingleton.elim p.1 0
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  let S := Finset.univ.filter (fun p : ZMod N × ZMod N =>
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1 ∧
    absDist r m 0 p.1 ≠ absDist r m 0 p.2 ∧
    absDist r m 0 p.1 ≠ absDist r m p.1 p.2 ∧
    absDist r m 0 p.2 ≠ absDist r m p.1 p.2)
  have hsplit : S.card = ∑ B ∈ Finset.univ.erase (0 : ZMod N),
      (Finset.univ.filter (fun C : ZMod N =>
        C ≠ 0 ∧ C ≠ B ∧
        absDist r m 0 B ≠ absDist r m 0 C ∧
        absDist r m 0 B ≠ absDist r m B C ∧
        absDist r m 0 C ≠ absDist r m B C)).card := by
    have h1 : S = (Finset.univ.erase (0 : ZMod N)).biUnion (fun B =>
        (Finset.univ.filter (fun C : ZMod N =>
          C ≠ 0 ∧ C ≠ B ∧
          absDist r m 0 B ≠ absDist r m 0 C ∧
          absDist r m 0 B ≠ absDist r m B C ∧
          absDist r m 0 C ≠ absDist r m B C)).image (fun C => (B, C))) := by
      ext ⟨B, C⟩; simp only [S, mem_filter, mem_univ, true_and, mem_biUnion, mem_erase, ne_eq,
        and_true, mem_image, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨B, h.1, C, h.2, rfl, rfl⟩
      · rintro ⟨B', hB', C', hC', rfl, rfl⟩; exact ⟨hB', hC'⟩
    rw [h1, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun B _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro B1 _ B2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
      rcases mem_image.mp h1 with ⟨_, _, e1⟩
      rcases mem_image.mp h2 with ⟨_, _, e2⟩
      exact hne ((Prod.mk.inj (e1.trans e2.symm)).1)
  have hfix : ∀ B ∈ Finset.univ.erase (0 : ZMod N),
      (Finset.univ.filter (fun C : ZMod N =>
        C ≠ 0 ∧ C ≠ B ∧
        absDist r m 0 B ≠ absDist r m 0 C ∧
        absDist r m 0 B ≠ absDist r m B C ∧
        absDist r m 0 C ≠ absDist r m B C)).card ≤ N - 5 := by
    intro B hB
    have hB0 : B ≠ 0 := (mem_erase.mp hB).1
    -- C must avoid 5 distinct elements: 0, B, -B, 2*B, and B/2 (the unique x with 2*x = B)
    let halfB : ZMod N := ((2 : ZMod N)⁻¹) * B
    have h2half : (2 : ZMod N) * halfB = B := by
      have hu : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).mpr hcop2
      dsimp [halfB]; rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
    let Forb : Finset (ZMod N) := {0, B, -B, 2 * B, halfB}
    have hF_card : Forb.card = 5 := by
      have hne_0B : (0 : ZMod N) ≠ B := hB0.symm
      have hne_0nB : (0 : ZMod N) ≠ -B := fun h => hB0 (neg_eq_zero.mp h.symm)
      have hne_02B : (0 : ZMod N) ≠ 2 * B := fun h =>
        hB0 (unique_sol_mul_zmod hcop2 0 B 0 (by simpa using h.symm) (by simp))
      have hne_0h : (0 : ZMod N) ≠ halfB := fun h => hB0 (by rw [← h2half, ← h, mul_zero])
      have hne_BnB : B ≠ -B := fun h =>
        hB0 (unique_sol_mul_zmod hcop2 0 B 0 (by linear_combination h) (by simp))
      have hne_B2B : B ≠ 2 * B := fun h => hB0 (by linear_combination -h)
      have hne_Bh : B ≠ halfB := fun h =>
        hB0 (by have := congrArg (2 * ·) h; rw [h2half] at this; linear_combination this)
      have hne_nB2B : -B ≠ 2 * B := fun h =>
        hB0 (unique_sol_mul_zmod hcop3 0 B 0 (by linear_combination -h) (by simp))
      have hne_nBh : -B ≠ halfB := fun h =>
        hB0 (unique_sol_mul_zmod hcop3 0 B 0 (by have := congrArg (2 * ·) h; rw [h2half] at this; linear_combination -this) (by simp))
      have hne_2Bh : 2 * B ≠ halfB := fun h =>
        hB0 (unique_sol_mul_zmod hcop3 0 B 0 (by have := congrArg (2 * ·) h; rw [h2half] at this; linear_combination this) (by simp))
      have hcard5 : ∀ (a b c d e : ZMod N),
          a ≠ b → a ≠ c → a ≠ d → a ≠ e →
          b ≠ c → b ≠ d → b ≠ e →
          c ≠ d → c ≠ e → d ≠ e →
          ({a, b, c, d, e} : Finset (ZMod N)).card = 5 := by
        intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde
        rw [Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab, hac, had, hae⟩)]
        rw [Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hbc, hbd, hbe⟩)]
        rw [Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hcd, hce⟩)]
        rw [Finset.card_insert_of_notMem (by simp only [mem_singleton]; exact hde)]
        rw [Finset.card_singleton]
      exact hcard5 0 B (-B) (2 * B) halfB hne_0B hne_0nB hne_02B hne_0h hne_BnB hne_B2B hne_Bh hne_nB2B hne_nBh hne_2Bh
    have hsub : Finset.univ.filter (fun C : ZMod N =>
        C ≠ 0 ∧ C ≠ B ∧
        absDist r m 0 B ≠ absDist r m 0 C ∧
        absDist r m 0 B ≠ absDist r m B C ∧
        absDist r m 0 C ≠ absDist r m B C) ⊆ Finset.univ \ Forb := by
      intro C hC
      rcases (mem_filter.mp hC).2 with ⟨hC0, hCB, hd1, hd2, hd3⟩
      refine mem_sdiff.mpr ⟨mem_univ C, ?_⟩
      simp only [Forb, mem_insert, mem_singleton, not_or]
      refine ⟨hC0, hCB, ?_, ?_, ?_⟩
      · intro h; apply hd1; rw [absDist_eq_iff]; right; rw [h]; ring
      · intro h; apply hd2; rw [absDist_eq_iff]; left; rw [h]; ring
      · intro h; apply hd3; rw [absDist_eq_iff]; right; rw [h]; linear_combination -h2half
    calc _ ≤ (Finset.univ \ Forb).card := Finset.card_le_card hsub
      _ = N - 5 := by rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, ZMod.card, hF_card]
  rw [hsplit]
  calc ∑ B ∈ Finset.univ.erase (0 : ZMod N), _
      ≤ ∑ _B ∈ Finset.univ.erase (0 : ZMod N), (N - 5) := Finset.sum_le_sum hfix
    _ = (N - 1) * (N - 5) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card, smul_eq_mul]

/-- **Pair `(y, z)` Inclusion–Exclusion Upper Bound (`N2Bound`)**. -/
theorem card_valid_pair_le {r m : ℕ} (h3 : ¬ 3 ∣ (2 * r * m + 1))
    (F₀ : Finset (ZMod (2 * r * m + 1))) (h0F : (0 : ZMod (2 * r * m + 1)) ∈ F₀)
    (hFsym : ∀ u ∈ F₀, -u ∈ F₀)
    (B : Finset (ZMod (2 * r * m + 1))) (c₁ : ZMod (2 * r * m + 1)) (hc₁ : c₁ ∈ B)
    (hN_ge : 2 * F₀.card + 2 * B.card ≤ 2 * r * m + 1) :
    let N := 2 * r * m + 1
    (Finset.univ.filter (fun p : ZMod N × ZMod N =>
      (∀ b ∈ B, p.1 - b ∉ F₀) ∧
      (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → absDist r m p.1 b ≠ absDist r m p.1 b') ∧
      (p.2 - c₁ ∉ F₀) ∧ (p.2 - p.1 ∉ F₀) ∧
      (∀ b ∈ B, p.2 ≠ c₁ + b - p.1) ∧ (∀ b ∈ B, p.2 ≠ 2 * p.1 - b))).card ≤
    N2Bound (2 * r * m + 1) F₀.card B.card := by
  classical
  classical
  intro N
  have : NeZero N := ⟨by omega⟩
  have hcop2 := coprime_two_of_odd (by intro ⟨q, hq⟩; dsimp [N] at hq; rw [mul_assoc] at hq; omega : ¬ 2 ∣ N)
  have hcop3 := coprime_three_of_not_dvd h3
  set f0 := F₀.card
  set d := B.card
  have hf0_pos : 1 ≤ f0 := Finset.card_pos.mpr ⟨0, h0F⟩
  let Y : Finset (ZMod N) := Finset.univ.filter (fun y =>
    (∀ b ∈ B, y - b ∉ F₀) ∧
    (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → absDist r m y b ≠ absDist r m y b'))
  have hY_le : Y.card ≤ N - f0 := by
    have hsub : Y ⊆ Finset.univ \ F₀.image (fun u => c₁ + u) := fun y hy => by
      refine mem_sdiff.mpr ⟨mem_univ y, ?_⟩
      rintro hm; rcases mem_image.mp hm with ⟨u, hu, rfl⟩
      exact (mem_filter.mp hy).2.1 c₁ hc₁ (by simpa using hu)
    calc Y.card ≤ (Finset.univ \ F₀.image (fun u => c₁ + u)).card := Finset.card_le_card hsub
      _ = N - f0 := by
          rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, ZMod.card,
              Finset.card_image_of_injective _ (add_right_injective c₁)]
  let S1 : Finset (ZMod N) := F₀.image (fun u => c₁ + u)
  let S2 (y : ZMod N) : Finset (ZMod N) := F₀.image (fun u => y + u)
  let S3 (y : ZMod N) : Finset (ZMod N) := B.image (fun b => c₁ + b - y)
  let S4 (y : ZMod N) : Finset (ZMod N) := B.image (fun b => 2 * y - b)
  have hcard_S1 : S1.card = f0 := Finset.card_image_of_injective _ (add_right_injective c₁)
  have hcard_S2 : ∀ y, (S2 y).card = f0 := fun y => Finset.card_image_of_injective _ (add_right_injective y)
  have hcard_S3 : ∀ y, (S3 y).card = d := fun y => Finset.card_image_of_injective _ fun b₁ b₂ h => by
    linear_combination h
  have hcard_S4 : ∀ y, (S4 y).card = d := fun y => Finset.card_image_of_injective _ fun b₁ b₂ h => by
    linear_combination -h
  -- Count valid z per y using 4-set Bonferroni
  have hper_y : ∀ y ∈ Y,
      (Finset.univ.filter (fun z : ZMod N =>
        z - c₁ ∉ F₀ ∧ z - y ∉ F₀ ∧ (∀ b ∈ B, z ≠ c₁ + b - y) ∧ (∀ b ∈ B, z ≠ 2 * y - b))).card ≤
      (N - 2 * f0 - 2 * d) + (S1 ∩ S2 y).card + (S1 ∩ S4 y).card + (S2 y ∩ S3 y).card + (S3 y ∩ S4 y).card := by
    intro y hy
    have hynF := (mem_filter.mp hy).2.1
    let T : Fin 4 → Finset (ZMod N)
      | ⟨0, _⟩ => S1
      | ⟨1, _⟩ => S2 y
      | ⟨2, _⟩ => S3 y
      | ⟨3, _⟩ => S4 y
    have hsumT : ∑ i : Fin 4, (T i).card = 2 * f0 + 2 * d := by
      simp [Fin.sum_univ_four, T, hcard_S1, hcard_S2 y, hcard_S3 y, hcard_S4 y]; ring
    have h13 : S1 ∩ S3 y = ∅ := by
      ext z; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro h1 h3
      rcases mem_image.mp h1 with ⟨u, hu, rfl⟩
      rcases mem_image.mp h3 with ⟨b, hb, heq⟩
      exact hynF b hb (by have h := hFsym u hu; rwa [show y - b = -u by linear_combination -heq])
    have h24 : S2 y ∩ S4 y = ∅ := by
      ext z; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro h2 h4
      rcases mem_image.mp h2 with ⟨u, hu, rfl⟩
      rcases mem_image.mp h4 with ⟨b, hb, heq⟩
      exact hynF b hb (by rwa [show y - b = u by linear_combination heq])
    have hpairs : ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j), (T i ∩ T j).card =
        (S1 ∩ S2 y).card + (S1 ∩ S4 y).card + (S2 y ∩ S3 y).card + (S3 y ∩ S4 y).card := by
      rw [Fin.sum_univ_four]
      have f0' : Finset.univ.filter (fun j : Fin 4 => (0 : Fin 4) < j) = {1, 2, 3} := by decide
      have f1' : Finset.univ.filter (fun j : Fin 4 => (1 : Fin 4) < j) = {2, 3} := by decide
      have f2' : Finset.univ.filter (fun j : Fin 4 => (2 : Fin 4) < j) = {3} := by decide
      have f3' : Finset.univ.filter (fun j : Fin 4 => (3 : Fin 4) < j) = ∅ := by decide
      rw [f0', f1', f2', f3']
      simp [T, h13, h24]
    have hsub : Finset.univ.filter (fun z : ZMod N =>
        z - c₁ ∉ F₀ ∧ z - y ∉ F₀ ∧ (∀ b ∈ B, z ≠ c₁ + b - y) ∧ (∀ b ∈ B, z ≠ 2 * y - b)) ⊆
        Finset.univ \ Finset.univ.biUnion T := by
      intro z hz
      rcases (mem_filter.mp hz).2 with ⟨h1, h2, h3, h4⟩
      refine mem_sdiff.mpr ⟨mem_univ z, ?_⟩
      simp only [mem_biUnion, mem_univ, true_and, not_exists]
      intro i; fin_cases i
      · rintro hm; rcases mem_image.mp hm with ⟨u, hu, rfl⟩; exact h1 (by simpa using hu)
      · rintro hm; rcases mem_image.mp hm with ⟨u, hu, rfl⟩; exact h2 (by simpa using hu)
      · rintro hm; rcases mem_image.mp hm with ⟨b, hb, rfl⟩; exact h3 b hb rfl
      · rintro hm; rcases mem_image.mp hm with ⟨b, hb, rfl⟩; exact h4 b hb rfl
    have hcompl := card_compl_biUnion_le T (2 * f0 + 2 * d) (le_of_eq hsumT.symm)
      (by rwa [ZMod.card])
    rw [ZMod.card, hpairs] at hcompl
    have hres := (Finset.card_le_card hsub).trans hcompl
    omega
  -- Sum pairwise intersections over y ∈ Y
  have hsum_12 : ∑ y ∈ Y, (S1 ∩ S2 y).card ≤ f0 * f0 - 3 * f0 + 2 := by
    let Pairs := ((F₀.erase 0) ×ˢ (F₀.erase 0)).filter (fun p => p.1 ≠ p.2)
    have hP_card : Pairs.card ≤ f0 * f0 - 3 * f0 + 2 := by
      have h1 : Pairs.card = (F₀.erase 0).card * ((F₀.erase 0).card - 1) := by
        have hsp : Pairs.card = ∑ u ∈ F₀.erase 0, ((F₀.erase 0).erase u).card := by
          have heq : Pairs = (F₀.erase 0).biUnion (fun u => ((F₀.erase 0).erase u).image (fun v => (u, v))) := by
            ext ⟨u, v⟩; simp only [Pairs, mem_filter, mem_product, mem_biUnion, mem_image, mem_erase, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨hu, hv⟩, hne⟩; exact ⟨u, hu, v, ⟨hne.symm, hv⟩, rfl, rfl⟩
            · rintro ⟨u', hu', v', ⟨hne, hv'⟩, rfl, rfl⟩; exact ⟨⟨hu', hv'⟩, hne.symm⟩
          rw [heq, Finset.card_biUnion]
          · exact Finset.sum_congr rfl fun u _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
          · intro u1 _ u2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
            rcases mem_image.mp h1 with ⟨_, _, e1⟩; rcases mem_image.mp h2 with ⟨_, _, e2⟩
            exact hne (Prod.mk.inj (e1.trans e2.symm)).1
        rw [hsp]
        have : ∀ u ∈ F₀.erase 0, ((F₀.erase 0).erase u).card = (F₀.erase 0).card - 1 :=
          fun u hu => Finset.card_erase_of_mem hu
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
      rw [h1, Finset.card_erase_of_mem h0F]
      have h_alg : ∀ n : ℕ, 1 ≤ n → (n - 1) * (n - 1 - 1) ≤ n * n - 3 * n + 2 := by
        intro n hn
        match n with
        | 0 => exact absurd hn (by decide)
        | 1 => decide
        | 2 => decide
        | n + 3 =>
          apply le_of_eq
          simp only [show n + 3 - 1 = n + 2 by omega, show n + 2 - 1 = n + 1 by omega]
          zify [(show 3 * (n + 3) ≤ (n + 3) * (n + 3) by nlinarith)]
          ring
      exact h_alg f0 hf0_pos
    have hsum_eq : ∑ y ∈ Y, (S1 ∩ S2 y).card =
        ((Y ×ˢ Finset.univ).filter (fun p : ZMod N × ZMod N => p.2 ∈ S1 ∧ p.2 ∈ S2 p.1)).card := by
      simp only [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun y _ => by
        rw [← Finset.card_filter]; congr 1; ext z; simp [mem_inter]
    refine le_trans ?_ hP_card
    rw [hsum_eq]
    refine Finset.card_le_card_of_injOn (fun p => (p.2 - c₁, p.2 - p.1)) ?_ ?_
    · intro ⟨y, z⟩ hp
      rcases mem_filter.mp hp with ⟨hprod, h1, h2⟩
      have hy := (mem_product.mp hprod).1
      have hynF := (mem_filter.mp hy).2.1 c₁ hc₁
      have hu1 : z - c₁ ∈ F₀ := by rcases mem_image.mp h1 with ⟨u, hu, heq⟩; rw [show z - c₁ = u by linear_combination -heq]; exact hu
      have hu2 : z - y ∈ F₀ := by rcases mem_image.mp h2 with ⟨u, hu, heq⟩; rw [show z - y = u by linear_combination -heq]; exact hu
      have hne1 : z - c₁ ≠ 0 := fun h => hynF (by
        have : y - c₁ = -(z - y) := by linear_combination h
        rw [this]; exact hFsym _ hu2)
      have hne2 : z - y ≠ 0 := fun h => hynF (by
        have : y - c₁ = z - c₁ := by linear_combination -h
        rw [this]; exact hu1)
      have hne12 : z - c₁ ≠ z - y := fun h => hynF (by
        have : y - c₁ = 0 := by linear_combination h
        rw [this]; exact h0F)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨hne1, hu1⟩, mem_erase.mpr ⟨hne2, hu2⟩⟩, hne12⟩
    · intro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨e1, e2⟩
      have hz : z₁ = z₂ := by linear_combination e1
      have hy : y₁ = y₂ := by linear_combination e1 - e2
      exact Prod.ext hy hz
  have hsum_14 : ∑ y ∈ Y, (S1 ∩ S4 y).card ≤ d * (f0 - 1) := by
    have hsum_eq : ∑ y ∈ Y, (S1 ∩ S4 y).card =
        ((Y ×ˢ Finset.univ).filter (fun p : ZMod N × ZMod N => p.2 ∈ S1 ∧ p.2 ∈ S4 p.1)).card := by
      simp only [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun y _ => by
        rw [← Finset.card_filter]; congr 1; ext z; simp [mem_inter]
    rw [hsum_eq]
    have hbd : (B ×ˢ F₀.erase 0).card = d * (f0 - 1) := by
      rw [Finset.card_product, Finset.card_erase_of_mem h0F]
    rw [← hbd]
    -- Map (y, z) to (b, u) where z = 2*y - b = c₁ + u
    have hcard_map : ((Y ×ˢ Finset.univ).filter (fun p : ZMod N × ZMod N => p.2 ∈ S1 ∧ p.2 ∈ S4 p.1)).card ≤
        (B ×ˢ F₀.erase 0).card := by
      let f : ZMod N × ZMod N → ZMod N × ZMod N := fun p => (2 * p.1 - p.2, p.2 - c₁)
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro ⟨y, z⟩ hp
        rcases mem_filter.mp hp with ⟨hprod, h1, h4⟩
        have hy := (mem_product.mp hprod).1
        have hynF := (mem_filter.mp hy).2.1
        have hdist := (mem_filter.mp hy).2.2
        have hu : z - c₁ ∈ F₀ := by rcases mem_image.mp h1 with ⟨u, hu, heq⟩; rw [show z - c₁ = u by linear_combination -heq]; exact hu
        have hb : 2 * y - z ∈ B := by rcases mem_image.mp h4 with ⟨b, hb, heq⟩; rw [show 2 * y - z = b by linear_combination heq]; exact hb
        have hu0 : z - c₁ ≠ 0 := fun h => by
          have hz : z = c₁ := sub_eq_zero.mp h
          by_cases hbc : 2 * y - z = c₁
          · have : y = c₁ := unique_sol_mul_zmod hcop2 (2 * c₁) y c₁ (by linear_combination hbc + hz) (by ring)
            exact hynF c₁ hc₁ (by rw [this, sub_self]; exact h0F)
          · apply hdist c₁ hc₁ (2 * y - z) hb (Ne.symm hbc)
            rw [absDist_eq_iff]; right; linear_combination hz
        exact mem_product.mpr ⟨hb, mem_erase.mpr ⟨hu0, hu⟩⟩
      · intro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ heq
        rcases Prod.mk.inj heq with ⟨eb, eu⟩
        have hz : z₁ = z₂ := by linear_combination eu
        have hy : y₁ = y₂ := unique_sol_mul_zmod hcop2 (2 * y₂) y₁ y₂ (by linear_combination eb + hz) (by ring)
        exact Prod.ext hy hz
    exact hcard_map
  have hsum_23 : ∑ y ∈ Y, (S2 y ∩ S3 y).card ≤ d * (f0 - 1) := by
    have hsum_eq : ∑ y ∈ Y, (S2 y ∩ S3 y).card =
        ((Y ×ˢ Finset.univ).filter (fun p : ZMod N × ZMod N => p.2 ∈ S2 p.1 ∧ p.2 ∈ S3 p.1)).card := by
      simp only [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun y _ => by
        rw [← Finset.card_filter]; congr 1; ext z; simp [mem_inter]
    rw [hsum_eq]
    have hbd : (B ×ˢ F₀.erase 0).card = d * (f0 - 1) := by
      rw [Finset.card_product, Finset.card_erase_of_mem h0F]
    rw [← hbd]
    let f : ZMod N × ZMod N → ZMod N × ZMod N := fun p => (p.2 + p.1 - c₁, p.2 - p.1)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro ⟨y, z⟩ hp
      rcases mem_filter.mp hp with ⟨hprod, h2, h3⟩
      have hy := (mem_product.mp hprod).1
      have hynF := (mem_filter.mp hy).2.1
      have hdist := (mem_filter.mp hy).2.2
      have hu : z - y ∈ F₀ := by rcases mem_image.mp h2 with ⟨u, hu, heq⟩; rw [show z - y = u by linear_combination -heq]; exact hu
      have hb : z + y - c₁ ∈ B := by rcases mem_image.mp h3 with ⟨b, hb, heq⟩; rw [show z + y - c₁ = b by linear_combination -heq]; exact hb
      have hu0 : z - y ≠ 0 := fun h => by
        have hz : z = y := sub_eq_zero.mp h
        by_cases hbc : z + y - c₁ = c₁
        · have : y = c₁ := unique_sol_mul_zmod hcop2 (2 * c₁) y c₁ (by linear_combination hbc - hz) (by ring)
          exact hynF c₁ hc₁ (by rw [this, sub_self]; exact h0F)
        · apply hdist c₁ hc₁ (z + y - c₁) hb (Ne.symm hbc)
          rw [absDist_eq_iff]; right; linear_combination -hz
      exact mem_product.mpr ⟨hb, mem_erase.mpr ⟨hu0, hu⟩⟩
    · intro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨eb, eu⟩
      have hy : y₁ = y₂ := unique_sol_mul_zmod hcop2 (2 * y₂) y₁ y₂ (by linear_combination eb - eu) (by ring)
      have hz : z₁ = z₂ := by linear_combination eu + hy
      exact Prod.ext hy hz
  have hsum_34 : ∑ y ∈ Y, (S3 y ∩ S4 y).card ≤ d * d := by
    have hsum_eq : ∑ y ∈ Y, (S3 y ∩ S4 y).card =
        ((Y ×ˢ Finset.univ).filter (fun p : ZMod N × ZMod N => p.2 ∈ S3 p.1 ∧ p.2 ∈ S4 p.1)).card := by
      simp only [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun y _ => by
        rw [← Finset.card_filter]; congr 1; ext z; simp [mem_inter]
    rw [hsum_eq, show d * d = (B ×ˢ B).card by rw [Finset.card_product]]
    let f : ZMod N × ZMod N → ZMod N × ZMod N := fun p => (p.2 + p.1 - c₁, 2 * p.1 - p.2)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro ⟨y, z⟩ hp
      rcases mem_filter.mp hp with ⟨_, h3, h4⟩
      have hb1 : z + y - c₁ ∈ B := by rcases mem_image.mp h3 with ⟨b, hb, heq⟩; rw [show z + y - c₁ = b by linear_combination -heq]; exact hb
      have hb2 : 2 * y - z ∈ B := by rcases mem_image.mp h4 with ⟨b, hb, heq⟩; rw [show 2 * y - z = b by linear_combination heq]; exact hb
      exact mem_product.mpr ⟨hb1, hb2⟩
    · intro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨e1, e2⟩
      have hy : y₁ = y₂ := unique_sol_mul_zmod hcop3 (3 * y₂) y₁ y₂ (by linear_combination e1 + e2) (by ring)
      have hz : z₁ = z₂ := by linear_combination e1 - hy
      exact Prod.ext hy hz
  -- Combine everything!
  have hsplit : (Finset.univ.filter (fun p : ZMod N × ZMod N =>
      (∀ b ∈ B, p.1 - b ∉ F₀) ∧
      (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → absDist r m p.1 b ≠ absDist r m p.1 b') ∧
      (p.2 - c₁ ∉ F₀) ∧ (p.2 - p.1 ∉ F₀) ∧
      (∀ b ∈ B, p.2 ≠ c₁ + b - p.1) ∧ (∀ b ∈ B, p.2 ≠ 2 * p.1 - b))).card =
      ∑ y ∈ Y, (Finset.univ.filter (fun z : ZMod N =>
        z - c₁ ∉ F₀ ∧ z - y ∉ F₀ ∧ (∀ b ∈ B, z ≠ c₁ + b - y) ∧ (∀ b ∈ B, z ≠ 2 * y - b))).card := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    simp only [Finset.card_filter]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : (∀ b ∈ B, y - b ∉ F₀) ∧ (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → absDist r m y b ≠ absDist r m y b')
    · rw [if_pos hy]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hiff : ((∀ b ∈ B, y - b ∉ F₀) ∧
          (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → absDist r m y b ≠ absDist r m y b') ∧
          z - c₁ ∉ F₀ ∧ z - y ∉ F₀ ∧ (∀ b ∈ B, z ≠ c₁ + b - y) ∧ (∀ b ∈ B, z ≠ 2 * y - b)) ↔
          (z - c₁ ∉ F₀ ∧ z - y ∉ F₀ ∧ (∀ b ∈ B, z ≠ c₁ + b - y) ∧ (∀ b ∈ B, z ≠ 2 * y - b)) :=
        ⟨fun ⟨_, _, r⟩ => r, fun r => ⟨hy.1, hy.2, r⟩⟩
      simp only [hiff]
    · rw [if_neg hy]
      refine Finset.sum_eq_zero fun z _ => if_neg fun h => hy ⟨h.1, h.2.1⟩
  rw [hsplit]
  calc ∑ y ∈ Y, _
      ≤ ∑ y ∈ Y, ((N - 2 * f0 - 2 * d) + (S1 ∩ S2 y).card + (S1 ∩ S4 y).card +
          (S2 y ∩ S3 y).card + (S3 y ∩ S4 y).card) := Finset.sum_le_sum hper_y
    _ = Y.card * (N - 2 * f0 - 2 * d) + ∑ y ∈ Y, (S1 ∩ S2 y).card + ∑ y ∈ Y, (S1 ∩ S4 y).card +
          ∑ y ∈ Y, (S2 y ∩ S3 y).card + ∑ y ∈ Y, (S3 y ∩ S4 y).card := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    _ ≤ (N - f0) * (N - 2 * f0 - 2 * d) + (f0 * f0 - 3 * f0 + 2) + d * (f0 - 1) +
          d * (f0 - 1) + d * d := by
        gcongr
    _ = N2Bound N f0 d := by unfold N2Bound; ring

/-- Hoisted helper predicate for `card_valid_triple_le` (keeps each declaration well under 200k heartbeats). -/
private def tripleValidPair {r m : ℕ} (F₀ By Bz : Finset (ZMod (2 * r * m + 1)))
    (c₁ a₁ y z : ZMod (2 * r * m + 1)) : Prop :=
  (∀ b ∈ By, y - b ∉ F₀) ∧
  (∀ b ∈ By, ∀ b' ∈ By, b ≠ b' → absDist r m y b ≠ absDist r m y b') ∧
  (z ≠ a₁) ∧ (z ∉ By) ∧ (y ∉ Bz) ∧
  (∀ b ∈ Bz, z - b ∉ F₀) ∧
  (z - y ∉ F₀) ∧
  (∀ b ∈ By, z ≠ c₁ + b - y) ∧ (∀ b ∈ By, z ≠ 2 * y - b)

private noncomputable def tripleP {r m : ℕ} (F₀ By Bz : Finset (ZMod (2 * r * m + 1)))
    (c₁ a₁ : ZMod (2 * r * m + 1)) : Finset (ZMod (2 * r * m + 1) × ZMod (2 * r * m + 1)) := by
  classical
  exact Finset.univ.filter (fun p => tripleValidPair F₀ By Bz c₁ a₁ p.1 p.2)

private lemma mem_tripleP {r m : ℕ} {F₀ By Bz : Finset (ZMod (2 * r * m + 1))}
    {c₁ a₁ : ZMod (2 * r * m + 1)} {p : ZMod (2 * r * m + 1) × ZMod (2 * r * m + 1)} :
    p ∈ tripleP F₀ By Bz c₁ a₁ ↔ tripleValidPair F₀ By Bz c₁ a₁ p.1 p.2 := by
  classical simp [tripleP]

private def tripleTset {r m : ℕ} (F₀ By Bz : Finset (ZMod (2 * r * m + 1)))
    (a₁ : ZMod (2 * r * m + 1)) (p : ZMod (2 * r * m + 1) × ZMod (2 * r * m + 1)) :
    Fin 11 → Finset (ZMod (2 * r * m + 1))
  | ⟨0, _⟩ => F₀.image (fun u => a₁ + u)
  | ⟨1, _⟩ => F₀.image (fun u => p.1 + u)
  | ⟨2, _⟩ => F₀.image (fun u => p.2 + u)
  | ⟨3, _⟩ => By.image (fun b => a₁ + b - p.1)
  | ⟨4, _⟩ => Bz.image (fun b => a₁ + b - p.2)
  | ⟨5, _⟩ => By.image (fun b => 2 * p.1 - b)
  | ⟨6, _⟩ => Bz.image (fun b => 2 * p.2 - b)
  | ⟨7, _⟩ => {a₁ + p.1 - p.2}
  | ⟨8, _⟩ => {a₁ + p.2 - p.1}
  | ⟨9, _⟩ => {2 * p.1 - p.2}
  | ⟨10, _⟩ => {2 * p.2 - p.1}

private noncomputable def triplePairSum {r m : ℕ} (F₀ By Bz : Finset (ZMod (2 * r * m + 1)))
    (c₁ a₁ : ZMod (2 * r * m + 1)) (i j : Fin 11) : ℕ :=
  ∑ p ∈ tripleP F₀ By Bz c₁ a₁, (tripleTset F₀ By Bz a₁ p i ∩ tripleTset F₀ By Bz a₁ p j).card

private lemma triplePairSum_eq_card {r m : ℕ} (F₀ By Bz : Finset (ZMod (2 * r * m + 1)))
    (c₁ a₁ : ZMod (2 * r * m + 1)) (i j : Fin 11) :
    triplePairSum F₀ By Bz c₁ a₁ i j =
    ((tripleP F₀ By Bz c₁ a₁ ×ˢ Finset.univ).filter (fun px : (ZMod (2 * r * m + 1) × ZMod (2 * r * m + 1)) × ZMod (2 * r * m + 1) =>
      px.2 ∈ tripleTset F₀ By Bz a₁ px.1 i ∧ px.2 ∈ tripleTset F₀ By Bz a₁ px.1 j)).card := by
  classical
  unfold triplePairSum
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.card_filter]; congr 1; ext x; simp [mem_inter]

private lemma triple_marginals {r m : ℕ}
    (F₀ By Bz : Finset (ZMod (2 * r * m + 1))) (c₁ a₁ : ZMod (2 * r * m + 1))
    (ha₁y : a₁ ∈ By) (hc₁z : c₁ ∈ Bz) :
    let P := tripleP F₀ By Bz c₁ a₁
    (P.image Prod.fst).card ≤ (2 * r * m + 1) - F₀.card ∧
    (P.image Prod.snd).card ≤ (2 * r * m + 1) - F₀.card := by
  classical
  intro P
  let N := 2 * r * m + 1
  have : NeZero N := ⟨by omega⟩
  constructor
  · have hsub : P.image Prod.fst ⊆ Finset.univ \ F₀.image (fun u => a₁ + u) := fun y hy => by
      rcases mem_image.mp hy with ⟨⟨y', z'⟩, hmem, rfl⟩
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      rintro hm; rcases mem_image.mp hm with ⟨u, hu, heq⟩
      exact (mem_tripleP.mp hmem).1 a₁ ha₁y (by dsimp only; rw [show y' - a₁ = u by linear_combination -heq]; exact hu)
    calc (P.image Prod.fst).card ≤ (Finset.univ \ F₀.image (fun u => a₁ + u)).card := Finset.card_le_card hsub
      _ = N - F₀.card := by
          rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, ZMod.card,
              Finset.card_image_of_injective _ (add_right_injective a₁)]
  · have hsub : P.image Prod.snd ⊆ Finset.univ \ F₀.image (fun u => c₁ + u) := fun z hz => by
      rcases mem_image.mp hz with ⟨⟨y', z'⟩, hmem, rfl⟩
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      rintro hm; rcases mem_image.mp hm with ⟨u, hu, heq⟩
      rcases mem_tripleP.mp hmem with ⟨_, _, _, _, _, h6, _, _, _⟩
      exact h6 c₁ hc₁z (by dsimp only; rw [show z' - c₁ = u by linear_combination -heq]; exact hu)
    calc (P.image Prod.snd).card ≤ (Finset.univ \ F₀.image (fun u => c₁ + u)).card := Finset.card_le_card hsub
      _ = N - F₀.card := by
          rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, ZMod.card,
              Finset.card_image_of_injective _ (add_right_injective c₁)]

private lemma triple_zeros_sum {r m : ℕ} (h3 : ¬ 3 ∣ (2 * r * m + 1))
    (F₀ By Bz : Finset (ZMod (2 * r * m + 1))) (h0F : (0 : ZMod (2 * r * m + 1)) ∈ F₀)
    (hFsym : ∀ u ∈ F₀, -u ∈ F₀) (c₁ a₁ : ZMod (2 * r * m + 1)) (ha₁y : a₁ ∈ By) :
    let ps := triplePairSum F₀ By Bz c₁ a₁
    ps 0 3 = 0 ∧ ps 0 4 = 0 ∧ ps 1 5 = 0 ∧ ps 2 6 = 0 ∧
    ps 0 7 = 0 ∧ ps 0 8 = 0 ∧ ps 1 9 = 0 ∧ ps 2 8 = 0 ∧ ps 2 10 = 0 ∧
    ps 3 7 = 0 ∧ ps 3 8 = 0 ∧ ps 4 7 = 0 ∧ ps 5 9 = 0 ∧ ps 6 10 = 0 ∧
    ps 7 8 = 0 ∧ ps 7 9 = 0 ∧ ps 8 10 = 0 ∧ ps 9 10 = 0 := by
  classical
  intro ps
  let N := 2 * r * m + 1
  have hcop2 := coprime_two_of_odd (by intro ⟨q, hq⟩; dsimp [N] at hq; rw [mul_assoc] at hq; omega : ¬ 2 ∣ N)
  have hcop3 := coprime_three_of_not_dvd h3
  have hzero_pair : ∀ (i j : Fin 11),
      (∀ p ∈ tripleP F₀ By Bz c₁ a₁, tripleTset F₀ By Bz a₁ p i ∩ tripleTset F₀ By Bz a₁ p j = ∅) →
      ps i j = 0 :=
    fun i j h => Finset.sum_eq_zero fun p hp => by rw [h p hp, Finset.card_empty]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hzero_pair 0 3 fun ⟨y, z⟩ hp => by
      ext x; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, tripleTset]; intro h0 h3
      rcases mem_image.mp h0 with ⟨u, hu, rfl⟩; rcases mem_image.mp h3 with ⟨b, hb, he⟩
      rcases mem_tripleP.mp hp with ⟨h1, _, _, _, _, _, _, _, _⟩
      exact h1 b hb (by have := hFsym u hu; rwa [show y - b = -u by linear_combination -he])
  · exact hzero_pair 0 4 fun ⟨y, z⟩ hp => by
      ext x; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, tripleTset]; intro h0 h4
      rcases mem_image.mp h0 with ⟨u, hu, rfl⟩; rcases mem_image.mp h4 with ⟨b, hb, he⟩
      rcases mem_tripleP.mp hp with ⟨_, _, _, _, _, h6, _, _, _⟩
      exact h6 b hb (by have := hFsym u hu; rwa [show z - b = -u by linear_combination -he])
  · exact hzero_pair 1 5 fun ⟨y, z⟩ hp => by
      ext x; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, tripleTset]; intro h1 h5
      rcases mem_image.mp h1 with ⟨u, hu, rfl⟩; rcases mem_image.mp h5 with ⟨b, hb, he⟩
      rcases mem_tripleP.mp hp with ⟨h1', _, _, _, _, _, _, _, _⟩
      exact h1' b hb (by rwa [show y - b = u by linear_combination he])
  · exact hzero_pair 2 6 fun ⟨y, z⟩ hp => by
      ext x; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, tripleTset]; intro h2 h6
      rcases mem_image.mp h2 with ⟨u, hu, rfl⟩; rcases mem_image.mp h6 with ⟨b, hb, he⟩
      rcases mem_tripleP.mp hp with ⟨_, _, _, _, _, h6', _, _, _⟩
      exact h6' b hb (by rwa [show z - b = u by linear_combination he])
  · exact hzero_pair 0 7 fun ⟨y, z⟩ hp => by
      ext x; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, tripleTset, mem_singleton]; intro h0 rfl
      rcases mem_image.mp h0 with ⟨u, hu, he⟩
      rcases mem_tripleP.mp hp with ⟨_, _, _, _, _, _, h7, _, _⟩
      exact h7 (by have := hFsym u hu; rwa [show z - y = -u by linear_combination he])
  · exact hzero_pair 0 8 fun ⟨y, z⟩ hp => by
      ext x; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, tripleTset, mem_singleton]; intro h0 rfl
      rcases mem_image.mp h0 with ⟨u, hu, he⟩
      rcases mem_tripleP.mp hp with ⟨_, _, _, _, _, _, h7, _, _⟩
      exact h7 (by rwa [show z - y = u by linear_combination -he])
  · exact hzero_pair 1 9 fun ⟨y, z⟩ hp => by
      ext x; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, tripleTset, mem_singleton]; intro h1 rfl
      rcases mem_image.mp h1 with ⟨u, hu, he⟩
      rcases mem_tripleP.mp hp with ⟨_, _, _, _, _, _, h7, _, _⟩
      exact h7 (by have := hFsym u hu; rwa [show z - y = -u by linear_combination he])
  · exact hzero_pair 2 8 fun ⟨y, z⟩ hp => by
      ext x; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, tripleTset, mem_singleton]; intro h2 rfl
      rcases mem_image.mp h2 with ⟨u, hu, he⟩
      rcases mem_tripleP.mp hp with ⟨h1', _, _, _, _, _, _, _, _⟩
      exact h1' a₁ ha₁y (by have := hFsym u hu; rwa [show y - a₁ = -u by linear_combination he])
  · exact hzero_pair 2 10 fun ⟨y, z⟩ hp => by
      ext x; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, tripleTset, mem_singleton]; intro h2 rfl
      rcases mem_image.mp h2 with ⟨u, hu, he⟩
      rcases mem_tripleP.mp hp with ⟨_, _, _, _, _, _, h7, _, _⟩
      exact h7 (by rwa [show z - y = u by linear_combination -he])
  · exact hzero_pair 3 7 fun ⟨y, z⟩ hp => by
      ext x; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, tripleTset, mem_singleton]; intro h3 rfl
      rcases mem_image.mp h3 with ⟨b, hb, he⟩
      rcases mem_tripleP.mp hp with ⟨_, _, _, _, _, _, _, _, h9⟩
      exact h9 b hb (by linear_combination he)
  · exact hzero_pair 3 8 fun ⟨y, z⟩ hp => by
      ext x; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, tripleTset, mem_singleton]; intro h3 rfl
      rcases mem_image.mp h3 with ⟨b, hb, he⟩
      rcases mem_tripleP.mp hp with ⟨_, _, _, h4', _, _, _, _, _⟩
      exact h4' (by rwa [show z = b by linear_combination -he])
  · exact hzero_pair 4 7 fun ⟨y, z⟩ hp => by
      ext x; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, tripleTset, mem_singleton]; intro h4 rfl
      rcases mem_image.mp h4 with ⟨b, hb, he⟩
      rcases mem_tripleP.mp hp with ⟨_, _, _, _, h5', _, _, _, _⟩
      exact h5' (by rwa [show y = b by linear_combination -he])
  · exact hzero_pair 5 9 fun ⟨y, z⟩ hp => by
      ext x; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, tripleTset, mem_singleton]; intro h5 rfl
      rcases mem_image.mp h5 with ⟨b, hb, he⟩
      rcases mem_tripleP.mp hp with ⟨_, _, _, h4', _, _, _, _, _⟩
      exact h4' (by rwa [show z = b by linear_combination he])
  · exact hzero_pair 6 10 fun ⟨y, z⟩ hp => by
      ext x; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, tripleTset, mem_singleton]; intro h6 rfl
      rcases mem_image.mp h6 with ⟨b, hb, he⟩
      rcases mem_tripleP.mp hp with ⟨_, _, _, _, h5', _, _, _, _⟩
      exact h5' (by rwa [show y = b by linear_combination he])
  · exact hzero_pair 7 8 fun ⟨y, z⟩ hp => by
      ext x; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, tripleTset, mem_singleton]; intro h7 h8
      have hyz : y = z := unique_sol_mul_zmod hcop2 (2 * z) y z (by linear_combination h7.symm.trans h8) (by ring)
      rcases mem_tripleP.mp hp with ⟨_, _, _, _, _, _, h7', _, _⟩
      exact h7' (by rw [hyz, sub_self]; exact h0F)
  · exact hzero_pair 7 9 fun ⟨y, z⟩ hp => by
      ext x; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, tripleTset, mem_singleton]; intro h7 h9
      rcases mem_tripleP.mp hp with ⟨h1', _, _, _, _, _, _, _, _⟩
      exact h1' a₁ ha₁y (by rw [show y = a₁ by linear_combination -h7.symm.trans h9, sub_self]; exact h0F)
  · exact hzero_pair 8 10 fun ⟨y, z⟩ hp => by
      ext x; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, tripleTset, mem_singleton]; intro h8 h10
      rcases mem_tripleP.mp hp with ⟨_, _, h3', _, _, _, _, _, _⟩
      exact h3' (by linear_combination -(h8.symm.trans h10))
  · exact hzero_pair 9 10 fun ⟨y, z⟩ hp => by
      ext x; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, tripleTset, mem_singleton]; intro h9 h10
      have hyz : y = z := unique_sol_mul_zmod hcop3 (3 * z) y z (by linear_combination h9.symm.trans h10) (by ring)
      rcases mem_tripleP.mp hp with ⟨_, _, _, _, _, _, h7', _, _⟩
      exact h7' (by rw [hyz, sub_self]; exact h0F)

private lemma triple_DF_y {r m : ℕ}
    (F₀ By Bz : Finset (ZMod (2 * r * m + 1))) (c₁ a₁ : ZMod (2 * r * m + 1))
    (ha₁y : a₁ ∈ By) (hc₁z : c₁ ∈ Bz)
    (i j : Fin 11) (S B' : Finset (ZMod (2 * r * m + 1)))
    (fb fu : (ZMod (2 * r * m + 1) × ZMod (2 * r * m + 1)) → ZMod (2 * r * m + 1) → ZMod (2 * r * m + 1))
    (hmem : ∀ p ∈ tripleP F₀ By Bz c₁ a₁, ∀ x,
      x ∈ tripleTset F₀ By Bz a₁ p i → x ∈ tripleTset F₀ By Bz a₁ p j → fb p x ∈ B' ∧ fu p x ∈ S)
    (hinj : ∀ y z1 z2 x1 x2, fb (y, z1) x1 = fb (y, z2) x2 → fu (y, z1) x1 = fu (y, z2) x2 → z1 = z2 ∧ x1 = x2) :
    triplePairSum F₀ By Bz c₁ a₁ i j ≤ ((2 * r * m + 1) - F₀.card) * (B'.card * S.card) := by
  classical
  have hY_le := (triple_marginals F₀ By Bz c₁ a₁ ha₁y hc₁z).1
  rw [triplePairSum_eq_card]
  calc _ ≤ ((tripleP F₀ By Bz c₁ a₁).image Prod.fst ×ˢ (B' ×ˢ S)).card := by
          refine Finset.card_le_card_of_injOn (fun px => (px.1.1, (fb px.1 px.2, fu px.1 px.2))) ?_ ?_
          · rintro ⟨⟨y, z⟩, x⟩ h
            rcases mem_filter.mp h with ⟨hprod, hi, hj⟩
            have hpP := (mem_product.mp hprod).1
            have ⟨hb, hu⟩ := hmem (y, z) hpP x hi hj
            exact mem_product.mpr ⟨mem_image.mpr ⟨(y, z), hpP, rfl⟩, mem_product.mpr ⟨hb, hu⟩⟩
          · rintro ⟨⟨y1, z1⟩, x1⟩ _ ⟨⟨y2, z2⟩, x2⟩ _ heq
            rcases Prod.mk.inj heq with ⟨hy, hq⟩; subst hy
            rcases Prod.mk.inj hq with ⟨eb, eu⟩
            have ⟨hz, hx⟩ := hinj y1 z1 z2 x1 x2 eb eu
            exact Prod.ext (Prod.ext rfl hz) hx
    _ = ((tripleP F₀ By Bz c₁ a₁).image Prod.fst).card * (B'.card * S.card) := by
          rw [Finset.card_product, Finset.card_product]
    _ ≤ ((2 * r * m + 1) - F₀.card) * (B'.card * S.card) := Nat.mul_le_mul_right _ hY_le

private lemma triple_DF_z {r m : ℕ}
    (F₀ By Bz : Finset (ZMod (2 * r * m + 1))) (c₁ a₁ : ZMod (2 * r * m + 1))
    (ha₁y : a₁ ∈ By) (hc₁z : c₁ ∈ Bz)
    (i j : Fin 11) (S B' : Finset (ZMod (2 * r * m + 1)))
    (fb fu : (ZMod (2 * r * m + 1) × ZMod (2 * r * m + 1)) → ZMod (2 * r * m + 1) → ZMod (2 * r * m + 1))
    (hmem : ∀ p ∈ tripleP F₀ By Bz c₁ a₁, ∀ x,
      x ∈ tripleTset F₀ By Bz a₁ p i → x ∈ tripleTset F₀ By Bz a₁ p j → fb p x ∈ B' ∧ fu p x ∈ S)
    (hinj : ∀ y1 y2 z x1 x2, fb (y1, z) x1 = fb (y2, z) x2 → fu (y1, z) x1 = fu (y2, z) x2 → y1 = y2 ∧ x1 = x2) :
    triplePairSum F₀ By Bz c₁ a₁ i j ≤ ((2 * r * m + 1) - F₀.card) * (B'.card * S.card) := by
  classical
  have hZ_le := (triple_marginals F₀ By Bz c₁ a₁ ha₁y hc₁z).2
  rw [triplePairSum_eq_card]
  calc _ ≤ ((tripleP F₀ By Bz c₁ a₁).image Prod.snd ×ˢ (B' ×ˢ S)).card := by
          refine Finset.card_le_card_of_injOn (fun px => (px.1.2, (fb px.1 px.2, fu px.1 px.2))) ?_ ?_
          · rintro ⟨⟨y, z⟩, x⟩ h
            rcases mem_filter.mp h with ⟨hprod, hi, hj⟩
            have hpP := (mem_product.mp hprod).1
            have ⟨hb, hu⟩ := hmem (y, z) hpP x hi hj
            exact mem_product.mpr ⟨mem_image.mpr ⟨(y, z), hpP, rfl⟩, mem_product.mpr ⟨hb, hu⟩⟩
          · rintro ⟨⟨y1, z1⟩, x1⟩ _ ⟨⟨y2, z2⟩, x2⟩ _ heq
            rcases Prod.mk.inj heq with ⟨hz, hq⟩; subst hz
            rcases Prod.mk.inj hq with ⟨eb, eu⟩
            have ⟨hy, hx⟩ := hinj y1 y2 z1 x1 x2 eb eu
            exact Prod.ext (Prod.ext hy rfl) hx
    _ = ((tripleP F₀ By Bz c₁ a₁).image Prod.snd).card * (B'.card * S.card) := by
          rw [Finset.card_product, Finset.card_product]
    _ ≤ ((2 * r * m + 1) - F₀.card) * (B'.card * S.card) := Nat.mul_le_mul_right _ hZ_le

private lemma triple_S_y {r m : ℕ}
    (F₀ By Bz : Finset (ZMod (2 * r * m + 1))) (c₁ a₁ : ZMod (2 * r * m + 1))
    (ha₁y : a₁ ∈ By) (hc₁z : c₁ ∈ Bz)
    (i j : Fin 11) (S : Finset (ZMod (2 * r * m + 1)))
    (g : (ZMod (2 * r * m + 1) × ZMod (2 * r * m + 1)) → ZMod (2 * r * m + 1) → ZMod (2 * r * m + 1))
    (hm : ∀ p ∈ tripleP F₀ By Bz c₁ a₁, ∀ x,
      x ∈ tripleTset F₀ By Bz a₁ p i → x ∈ tripleTset F₀ By Bz a₁ p j → g p x ∈ S)
    (hi : ∀ y z1 z2 x1 x2,
      x1 ∈ tripleTset F₀ By Bz a₁ (y, z1) i → x1 ∈ tripleTset F₀ By Bz a₁ (y, z1) j →
      x2 ∈ tripleTset F₀ By Bz a₁ (y, z2) i → x2 ∈ tripleTset F₀ By Bz a₁ (y, z2) j →
      g (y, z1) x1 = g (y, z2) x2 → z1 = z2 ∧ x1 = x2) :
    triplePairSum F₀ By Bz c₁ a₁ i j ≤ ((2 * r * m + 1) - F₀.card) * S.card := by
  classical
  have hY_le := (triple_marginals F₀ By Bz c₁ a₁ ha₁y hc₁z).1
  rw [triplePairSum_eq_card]
  calc _ ≤ ((tripleP F₀ By Bz c₁ a₁).image Prod.fst ×ˢ S).card := by
          refine Finset.card_le_card_of_injOn (fun px => (px.1.1, g px.1 px.2)) ?_ ?_
          · rintro ⟨⟨y, z⟩, x⟩ h
            rcases mem_filter.mp h with ⟨hprod, h1, h2⟩
            have hpP := (mem_product.mp hprod).1
            exact mem_product.mpr ⟨mem_image.mpr ⟨(y, z), hpP, rfl⟩, hm (y, z) hpP x h1 h2⟩
          · rintro ⟨⟨y1, z1⟩, x1⟩ h1 ⟨⟨y2, z2⟩, x2⟩ h2 heq
            rcases Prod.mk.inj heq with ⟨hy, hg⟩; subst hy
            have m1 := (mem_filter.mp h1).2; have m2 := (mem_filter.mp h2).2
            have ⟨hz, hx⟩ := hi y1 z1 z2 x1 x2 m1.1 m1.2 m2.1 m2.2 hg
            exact Prod.ext (Prod.ext rfl hz) hx
    _ = ((tripleP F₀ By Bz c₁ a₁).image Prod.fst).card * S.card := Finset.card_product _ _
    _ ≤ ((2 * r * m + 1) - F₀.card) * S.card := Nat.mul_le_mul_right _ hY_le

private lemma triple_S_z {r m : ℕ}
    (F₀ By Bz : Finset (ZMod (2 * r * m + 1))) (c₁ a₁ : ZMod (2 * r * m + 1))
    (ha₁y : a₁ ∈ By) (hc₁z : c₁ ∈ Bz)
    (i j : Fin 11) (S : Finset (ZMod (2 * r * m + 1)))
    (g : (ZMod (2 * r * m + 1) × ZMod (2 * r * m + 1)) → ZMod (2 * r * m + 1) → ZMod (2 * r * m + 1))
    (hm : ∀ p ∈ tripleP F₀ By Bz c₁ a₁, ∀ x,
      x ∈ tripleTset F₀ By Bz a₁ p i → x ∈ tripleTset F₀ By Bz a₁ p j → g p x ∈ S)
    (hi : ∀ y1 y2 z x1 x2,
      x1 ∈ tripleTset F₀ By Bz a₁ (y1, z) i → x1 ∈ tripleTset F₀ By Bz a₁ (y1, z) j →
      x2 ∈ tripleTset F₀ By Bz a₁ (y2, z) i → x2 ∈ tripleTset F₀ By Bz a₁ (y2, z) j →
      g (y1, z) x1 = g (y2, z) x2 → y1 = y2 ∧ x1 = x2) :
    triplePairSum F₀ By Bz c₁ a₁ i j ≤ ((2 * r * m + 1) - F₀.card) * S.card := by
  classical
  have hZ_le := (triple_marginals F₀ By Bz c₁ a₁ ha₁y hc₁z).2
  rw [triplePairSum_eq_card]
  calc _ ≤ ((tripleP F₀ By Bz c₁ a₁).image Prod.snd ×ˢ S).card := by
          refine Finset.card_le_card_of_injOn (fun px => (px.1.2, g px.1 px.2)) ?_ ?_
          · rintro ⟨⟨y, z⟩, x⟩ h
            rcases mem_filter.mp h with ⟨hprod, h1, h2⟩
            have hpP := (mem_product.mp hprod).1
            exact mem_product.mpr ⟨mem_image.mpr ⟨(y, z), hpP, rfl⟩, hm (y, z) hpP x h1 h2⟩
          · rintro ⟨⟨y1, z1⟩, x1⟩ h1 ⟨⟨y2, z2⟩, x2⟩ h2 heq
            rcases Prod.mk.inj heq with ⟨hz, hg⟩; subst hz
            have m1 := (mem_filter.mp h1).2; have m2 := (mem_filter.mp h2).2
            have ⟨hy, hx⟩ := hi y1 y2 z1 x1 x2 m1.1 m1.2 m2.1 m2.2 hg
            exact Prod.ext (Prod.ext hy rfl) hx
    _ = ((tripleP F₀ By Bz c₁ a₁).image Prod.snd).card * S.card := Finset.card_product _ _
    _ ≤ ((2 * r * m + 1) - F₀.card) * S.card := Nat.mul_le_mul_right _ hZ_le

private lemma triple_groupAB_bounds {r m : ℕ}
    (F₀ By Bz : Finset (ZMod (2 * r * m + 1))) (h0F : (0 : ZMod (2 * r * m + 1)) ∈ F₀)
    (hFsym : ∀ u ∈ F₀, -u ∈ F₀) (c₁ a₁ : ZMod (2 * r * m + 1))
    (ha₁y : a₁ ∈ By) (hc₁z : c₁ ∈ Bz) (hcard_eq : By.card = Bz.card) :
    let M := (2 * r * m + 1) - F₀.card
    let f0 := F₀.card
    let d := By.card
    let ps := triplePairSum F₀ By Bz c₁ a₁
    ps 0 1 ≤ M * (f0 * f0 - 3 * f0 + 2) ∧
    ps 0 2 ≤ M * (f0 * f0 - f0) ∧
    ps 1 2 ≤ M * (f0 * f0 - 3 * f0 + 2) ∧
    ps 0 5 ≤ M * (d * (f0 - 1)) ∧
    ps 1 3 ≤ M * (d * (f0 - 1)) ∧
    ps 0 6 ≤ M * (d * f0) ∧
    ps 1 4 ≤ M * (d * f0) ∧
    ps 1 6 ≤ M * (d * f0) ∧
    ps 2 3 ≤ M * (d * f0) ∧
    ps 2 4 ≤ M * (d * f0) ∧
    ps 2 5 ≤ M * (d * f0) := by
  classical
  intro M f0 d ps
  let N := 2 * r * m + 1
  have hcop2 := coprime_two_of_odd (by intro ⟨q, hq⟩; dsimp [N] at hq; rw [mul_assoc] at hq; omega : ¬ 2 ∣ N)
  have hf0_pos : 1 ≤ f0 := Finset.card_pos.mpr ⟨0, h0F⟩
  have hBy_card : By.card = d := rfl
  have hBz_card : Bz.card = d := hcard_eq.symm
  have hY_le : ((tripleP F₀ By Bz c₁ a₁).image Prod.fst).card ≤ M := (triple_marginals F₀ By Bz c₁ a₁ ha₁y hc₁z).1
  have hZ_le : ((tripleP F₀ By Bz c₁ a₁).image Prod.snd).card ≤ M := (triple_marginals F₀ By Bz c₁ a₁ ha₁y hc₁z).2
  have h_alg3 : ∀ n : ℕ, 1 ≤ n → (n - 1) * (n - 1 - 1) ≤ n * n - 3 * n + 2 := by
    intro n hn
    match n with
    | 0 => exact absurd hn (by decide)
    | 1 => decide
    | 2 => decide
    | n + 3 =>
      apply le_of_eq
      simp only [show n + 3 - 1 = n + 2 by omega, show n + 2 - 1 = n + 1 by omega]
      zify [(show 3 * (n + 3) ≤ (n + 3) * (n + 3) by nlinarith)]; ring
  have hFdiff3_card : (((F₀.erase 0) ×ˢ (F₀.erase 0)).filter (fun q => q.1 ≠ q.2)).card ≤ f0 * f0 - 3 * f0 + 2 := by
    let Fdiff := ((F₀.erase 0) ×ˢ (F₀.erase 0)).filter (fun q => q.1 ≠ q.2)
    have hsp : Fdiff.card = ∑ u ∈ F₀.erase 0, ((F₀.erase 0).erase u).card := by
      have heq : Fdiff = (F₀.erase 0).biUnion (fun u => ((F₀.erase 0).erase u).image (fun v => (u, v))) := by
        ext ⟨u, v⟩; simp only [Fdiff, mem_filter, mem_product, mem_biUnion, mem_image, mem_erase, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hu, hv⟩, hne⟩ => ⟨u, hu, v, ⟨hne.symm, hv⟩, rfl, rfl⟩,
               fun ⟨u', hu', v', ⟨hne, hv'⟩, e1, e2⟩ => by subst e1 e2; exact ⟨⟨hu', hv'⟩, hne.symm⟩⟩
      rw [heq, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun u _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro u1 _ u2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
        rcases mem_image.mp h1 with ⟨_, _, e1⟩; rcases mem_image.mp h2 with ⟨_, _, e2⟩
        exact hne (Prod.mk.inj (e1.trans e2.symm)).1
    rw [hsp, Finset.sum_congr rfl fun u hu => Finset.card_erase_of_mem hu,
        Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0F]
    exact h_alg3 f0 hf0_pos
  have hFdiff2_card : ((F₀ ×ˢ F₀).filter (fun q => q.1 ≠ q.2)).card = f0 * f0 - f0 := by
    let Fdiff := (F₀ ×ˢ F₀).filter (fun q => q.1 ≠ q.2)
    have hsp : Fdiff.card = ∑ u ∈ F₀, (F₀.erase u).card := by
      have heq : Fdiff = F₀.biUnion (fun u => (F₀.erase u).image (fun v => (u, v))) := by
        ext ⟨u, v⟩; simp only [Fdiff, mem_filter, mem_product, mem_biUnion, mem_image, mem_erase, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hu, hv⟩, hne⟩ => ⟨u, hu, v, ⟨hne.symm, hv⟩, rfl, rfl⟩,
               fun ⟨u', hu', v', ⟨hne, hv'⟩, e1, e2⟩ => by subst e1 e2; exact ⟨⟨hu', hv'⟩, hne.symm⟩⟩
      rw [heq, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun u _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro u1 _ u2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
        rcases mem_image.mp h1 with ⟨_, _, e1⟩; rcases mem_image.mp h2 with ⟨_, _, e2⟩
        exact hne (Prod.mk.inj (e1.trans e2.symm)).1
    rw [hsp, Finset.sum_congr rfl fun u hu => Finset.card_erase_of_mem hu,
        Finset.sum_const, smul_eq_mul]
    have hcard_eq_f0 : F₀.card = f0 := rfl
    rw [hcard_eq_f0]
    zify [hf0_pos, Nat.le_mul_self f0]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let Fdiff := ((F₀.erase 0) ×ˢ (F₀.erase 0)).filter (fun q => q.1 ≠ q.2)
    calc ps 0 1 = _ := triplePairSum_eq_card F₀ By Bz c₁ a₁ 0 1
      _ ≤ ((tripleP F₀ By Bz c₁ a₁).image Prod.snd ×ˢ Fdiff).card := by
            refine Finset.card_le_card_of_injOn (fun px => (px.1.2, (px.2 - a₁, px.2 - px.1.1))) ?_ ?_
            · rintro ⟨⟨y, z⟩, x⟩ h
              rcases mem_filter.mp h with ⟨hprod, h0, h1⟩
              have hpP := (mem_product.mp hprod).1
              have hynF := (mem_tripleP.mp hpP).1 a₁ ha₁y
              have hu1 : x - a₁ ∈ F₀ := by rcases mem_image.mp h0 with ⟨u, hu, he⟩; rw [show x - a₁ = u by linear_combination -he]; exact hu
              have hu2 : x - y ∈ F₀ := by rcases mem_image.mp h1 with ⟨u, hu, he⟩; rw [show x - y = u by linear_combination -he]; exact hu
              have hn1 : x - a₁ ≠ 0 := fun e => hynF (by
                have : y - a₁ = -(x - y) := by linear_combination e
                rw [this]; exact hFsym _ hu2)
              have hn2 : x - y ≠ 0 := fun e => hynF (by rwa [show y - a₁ = x - a₁ by linear_combination -e])
              have hn12 : x - a₁ ≠ x - y := fun e => hynF (by rwa [show y - a₁ = 0 by linear_combination e])
              exact mem_product.mpr ⟨mem_image.mpr ⟨(y, z), hpP, rfl⟩,
                mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨hn1, hu1⟩, mem_erase.mpr ⟨hn2, hu2⟩⟩, hn12⟩⟩
            · rintro ⟨⟨y1, z1⟩, x1⟩ _ ⟨⟨y2, z2⟩, x2⟩ _ heq
              rcases Prod.mk.inj heq with ⟨hz, hq⟩; rcases Prod.mk.inj hq with ⟨e1, e2⟩
              exact Prod.ext (Prod.ext (by linear_combination e1 - e2) hz) (by linear_combination e1)
      _ = ((tripleP F₀ By Bz c₁ a₁).image Prod.snd).card * Fdiff.card := Finset.card_product _ _
      _ ≤ M * (f0 * f0 - 3 * f0 + 2) := Nat.mul_le_mul hZ_le hFdiff3_card
  · let Fdiff := (F₀ ×ˢ F₀).filter (fun q => q.1 ≠ q.2)
    calc ps 0 2 = _ := triplePairSum_eq_card F₀ By Bz c₁ a₁ 0 2
      _ ≤ ((tripleP F₀ By Bz c₁ a₁).image Prod.fst ×ˢ Fdiff).card := by
            refine Finset.card_le_card_of_injOn (fun px => (px.1.1, (px.2 - a₁, px.2 - px.1.2))) ?_ ?_
            · rintro ⟨⟨y, z⟩, x⟩ h
              rcases mem_filter.mp h with ⟨hprod, h0, h2⟩
              have hpP := (mem_product.mp hprod).1
              rcases mem_tripleP.mp hpP with ⟨_, _, hza, _, _, _, _, _, _⟩
              have hu1 : x - a₁ ∈ F₀ := by rcases mem_image.mp h0 with ⟨u, hu, he⟩; rw [show x - a₁ = u by linear_combination -he]; exact hu
              have hu2 : x - z ∈ F₀ := by rcases mem_image.mp h2 with ⟨u, hu, he⟩; rw [show x - z = u by linear_combination -he]; exact hu
              have hne : x - a₁ ≠ x - z := fun e => hza (by linear_combination e)
              exact mem_product.mpr ⟨mem_image.mpr ⟨(y, z), hpP, rfl⟩, mem_filter.mpr ⟨mem_product.mpr ⟨hu1, hu2⟩, hne⟩⟩
            · rintro ⟨⟨y1, z1⟩, x1⟩ _ ⟨⟨y2, z2⟩, x2⟩ _ heq
              rcases Prod.mk.inj heq with ⟨hy, hq⟩; rcases Prod.mk.inj hq with ⟨e1, e2⟩
              exact Prod.ext (Prod.ext hy (by linear_combination e1 - e2)) (by linear_combination e1)
      _ = ((tripleP F₀ By Bz c₁ a₁).image Prod.fst).card * Fdiff.card := Finset.card_product _ _
      _ ≤ M * (f0 * f0 - f0) := by rw [hFdiff2_card]; exact Nat.mul_le_mul_right _ hY_le
  · let Fdiff := ((F₀.erase 0) ×ˢ (F₀.erase 0)).filter (fun q => q.1 ≠ q.2)
    calc ps 1 2 = _ := triplePairSum_eq_card F₀ By Bz c₁ a₁ 1 2
      _ ≤ ((tripleP F₀ By Bz c₁ a₁).image Prod.fst ×ˢ Fdiff).card := by
            refine Finset.card_le_card_of_injOn (fun px => (px.1.1, (px.2 - px.1.1, px.2 - px.1.2))) ?_ ?_
            · rintro ⟨⟨y, z⟩, x⟩ h
              rcases mem_filter.mp h with ⟨hprod, h1, h2⟩
              have hpP := (mem_product.mp hprod).1
              rcases mem_tripleP.mp hpP with ⟨_, _, _, _, _, _, hzy, _, _⟩
              have hu1 : x - y ∈ F₀ := by rcases mem_image.mp h1 with ⟨u, hu, he⟩; rw [show x - y = u by linear_combination -he]; exact hu
              have hu2 : x - z ∈ F₀ := by rcases mem_image.mp h2 with ⟨u, hu, he⟩; rw [show x - z = u by linear_combination -he]; exact hu
              have hn1 : x - y ≠ 0 := fun e => hzy (by
                have : z - y = -(x - z) := by linear_combination e
                rw [this]; exact hFsym _ hu2)
              have hn2 : x - z ≠ 0 := fun e => hzy (by rwa [show z - y = x - y by linear_combination -e])
              have hn12 : x - y ≠ x - z := fun e => hzy (by rwa [show z - y = 0 by linear_combination e])
              exact mem_product.mpr ⟨mem_image.mpr ⟨(y, z), hpP, rfl⟩,
                mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨hn1, hu1⟩, mem_erase.mpr ⟨hn2, hu2⟩⟩, hn12⟩⟩
            · rintro ⟨⟨y1, z1⟩, x1⟩ _ ⟨⟨y2, z2⟩, x2⟩ _ heq
              rcases Prod.mk.inj heq with ⟨hy, hq⟩; rcases Prod.mk.inj hq with ⟨e1, e2⟩
              have hx : x1 = x2 := by linear_combination e1 + hy
              exact Prod.ext (Prod.ext hy (by linear_combination hx - e2)) hx
      _ = ((tripleP F₀ By Bz c₁ a₁).image Prod.fst).card * Fdiff.card := Finset.card_product _ _
      _ ≤ M * (f0 * f0 - 3 * f0 + 2) := Nat.mul_le_mul hY_le hFdiff3_card
  · calc ps 0 5 = _ := triplePairSum_eq_card F₀ By Bz c₁ a₁ 0 5
      _ ≤ ((tripleP F₀ By Bz c₁ a₁).image Prod.snd ×ˢ (By ×ˢ F₀.erase 0)).card := by
            refine Finset.card_le_card_of_injOn (fun px => (px.1.2, (2 * px.1.1 - px.2, px.2 - a₁))) ?_ ?_
            · rintro ⟨⟨y, z⟩, x⟩ h
              rcases mem_filter.mp h with ⟨hprod, h0, h5⟩
              have hpP := (mem_product.mp hprod).1
              have hynF := (mem_tripleP.mp hpP).1
              have hdist := (mem_tripleP.mp hpP).2.1
              have hu : x - a₁ ∈ F₀ := by rcases mem_image.mp h0 with ⟨u, hu, he⟩; rw [show x - a₁ = u by linear_combination -he]; exact hu
              have hb : 2 * y - x ∈ By := by rcases mem_image.mp h5 with ⟨b, hb, he⟩; rw [show 2 * y - x = b by linear_combination he]; exact hb
              have hu0 : x - a₁ ≠ 0 := fun e => by
                have hx : x = a₁ := sub_eq_zero.mp e
                by_cases hba : 2 * y - x = a₁
                · have := unique_sol_mul_zmod hcop2 (2 * a₁) y a₁ (by linear_combination hba + hx) (by ring)
                  exact hynF a₁ ha₁y (by rw [this, sub_self]; exact h0F)
                · exact hdist a₁ ha₁y (2 * y - x) hb (Ne.symm hba) (by rw [absDist_eq_iff]; right; linear_combination hx)
              exact mem_product.mpr ⟨mem_image.mpr ⟨(y, z), hpP, rfl⟩, mem_product.mpr ⟨hb, mem_erase.mpr ⟨hu0, hu⟩⟩⟩
            · rintro ⟨⟨y1, z1⟩, x1⟩ _ ⟨⟨y2, z2⟩, x2⟩ _ heq
              rcases Prod.mk.inj heq with ⟨hz, hq⟩; rcases Prod.mk.inj hq with ⟨eb, eu⟩
              have hx : x1 = x2 := by linear_combination eu
              exact Prod.ext (Prod.ext (unique_sol_mul_zmod hcop2 (2 * y2) y1 y2 (by linear_combination eb + hx) (by ring)) hz) hx
      _ = ((tripleP F₀ By Bz c₁ a₁).image Prod.snd).card * (d * (f0 - 1)) := by
            rw [Finset.card_product, Finset.card_product, Finset.card_erase_of_mem h0F]
      _ ≤ M * (d * (f0 - 1)) := Nat.mul_le_mul_right _ hZ_le
  · calc ps 1 3 = _ := triplePairSum_eq_card F₀ By Bz c₁ a₁ 1 3
      _ ≤ ((tripleP F₀ By Bz c₁ a₁).image Prod.snd ×ˢ (By ×ˢ F₀.erase 0)).card := by
            refine Finset.card_le_card_of_injOn (fun px => (px.1.2, (px.2 + px.1.1 - a₁, px.2 - px.1.1))) ?_ ?_
            · rintro ⟨⟨y, z⟩, x⟩ h
              rcases mem_filter.mp h with ⟨hprod, h1, h3⟩
              have hpP := (mem_product.mp hprod).1
              have hynF := (mem_tripleP.mp hpP).1
              have hdist := (mem_tripleP.mp hpP).2.1
              have hu : x - y ∈ F₀ := by rcases mem_image.mp h1 with ⟨u, hu, he⟩; rw [show x - y = u by linear_combination -he]; exact hu
              have hb : x + y - a₁ ∈ By := by rcases mem_image.mp h3 with ⟨b, hb, he⟩; rw [show x + y - a₁ = b by linear_combination -he]; exact hb
              have hu0 : x - y ≠ 0 := fun e => by
                have hx : x = y := sub_eq_zero.mp e
                by_cases hba : x + y - a₁ = a₁
                · have := unique_sol_mul_zmod hcop2 (2 * a₁) y a₁ (by linear_combination hba - hx) (by ring)
                  exact hynF a₁ ha₁y (by rw [this, sub_self]; exact h0F)
                · exact hdist a₁ ha₁y (x + y - a₁) hb (Ne.symm hba) (by rw [absDist_eq_iff]; right; linear_combination -hx)
              exact mem_product.mpr ⟨mem_image.mpr ⟨(y, z), hpP, rfl⟩, mem_product.mpr ⟨hb, mem_erase.mpr ⟨hu0, hu⟩⟩⟩
            · rintro ⟨⟨y1, z1⟩, x1⟩ _ ⟨⟨y2, z2⟩, x2⟩ _ heq
              rcases Prod.mk.inj heq with ⟨hz, hq⟩; rcases Prod.mk.inj hq with ⟨eb, eu⟩
              have hy : y1 = y2 := unique_sol_mul_zmod hcop2 (2 * y2) y1 y2 (by linear_combination eb - eu) (by ring)
              exact Prod.ext (Prod.ext hy hz) (by linear_combination eu + hy)
      _ = ((tripleP F₀ By Bz c₁ a₁).image Prod.snd).card * (d * (f0 - 1)) := by
            rw [Finset.card_product, Finset.card_product, Finset.card_erase_of_mem h0F]
      _ ≤ M * (d * (f0 - 1)) := Nat.mul_le_mul_right _ hZ_le
  · rw [← hBz_card]; exact triple_DF_y F₀ By Bz c₁ a₁ ha₁y hc₁z 0 6 F₀ Bz (fun p x => 2 * p.2 - x) (fun _ x => x - a₁)
      (fun _ _ x h0 h6 => ⟨by rcases mem_image.mp h6 with ⟨b, hb, he⟩; rw [show 2 * _ - x = b by linear_combination he]; exact hb,
                            by rcases mem_image.mp h0 with ⟨u, hu, he⟩; rw [show x - a₁ = u by linear_combination -he]; exact hu⟩)
      (fun _ z1 z2 x1 x2 eb eu =>
        let hx : x1 = x2 := by linear_combination eu
        ⟨unique_sol_mul_zmod hcop2 (2 * z2) z1 z2 (by linear_combination eb + hx) (by ring), hx⟩)
  · rw [← hBz_card]; exact triple_DF_y F₀ By Bz c₁ a₁ ha₁y hc₁z 1 4 F₀ Bz (fun p x => x + p.2 - a₁) (fun p x => x - p.1)
      (fun _ _ x h1 h4 => ⟨by rcases mem_image.mp h4 with ⟨b, hb, he⟩; rw [show x + _ - a₁ = b by linear_combination -he]; exact hb,
                            by rcases mem_image.mp h1 with ⟨u, hu, he⟩; rw [show x - _ = u by linear_combination -he]; exact hu⟩)
      (fun _ _ _ _ _ eb eu => ⟨by linear_combination eb - eu, by linear_combination eu⟩)
  · rw [← hBz_card]; exact triple_DF_y F₀ By Bz c₁ a₁ ha₁y hc₁z 1 6 F₀ Bz (fun p x => 2 * p.2 - x) (fun p x => x - p.1)
      (fun _ _ x h1 h6 => ⟨by rcases mem_image.mp h6 with ⟨b, hb, he⟩; rw [show 2 * _ - x = b by linear_combination he]; exact hb,
                            by rcases mem_image.mp h1 with ⟨u, hu, he⟩; rw [show x - _ = u by linear_combination -he]; exact hu⟩)
      (fun _ z1 z2 _ _ eb eu =>
        let hx : _ = _ := by linear_combination eu
        ⟨unique_sol_mul_zmod hcop2 (2 * z2) z1 z2 (by linear_combination eb + hx) (by ring), hx⟩)
  · rw [← hBy_card]; exact triple_DF_y F₀ By Bz c₁ a₁ ha₁y hc₁z 2 3 F₀ By (fun p x => x + p.1 - a₁) (fun p x => x - p.2)
      (fun _ _ x h2 h3 => ⟨by rcases mem_image.mp h3 with ⟨b, hb, he⟩; rw [show x + _ - a₁ = b by linear_combination -he]; exact hb,
                            by rcases mem_image.mp h2 with ⟨u, hu, he⟩; rw [show x - _ = u by linear_combination -he]; exact hu⟩)
      (fun _ _ _ _ _ eb eu => ⟨by linear_combination eb - eu, by linear_combination eb⟩)
  · rw [← hBz_card]; exact triple_DF_y F₀ By Bz c₁ a₁ ha₁y hc₁z 2 4 F₀ Bz (fun p x => x + p.2 - a₁) (fun p x => x - p.2)
      (fun _ _ x h2 h4 => ⟨by rcases mem_image.mp h4 with ⟨b, hb, he⟩; rw [show x + _ - a₁ = b by linear_combination -he]; exact hb,
                            by rcases mem_image.mp h2 with ⟨u, hu, he⟩; rw [show x - _ = u by linear_combination -he]; exact hu⟩)
      (fun _ z1 z2 _ _ eb eu =>
        let hz := unique_sol_mul_zmod hcop2 (2 * z2) z1 z2 (by linear_combination eb - eu) (by ring)
        ⟨hz, by linear_combination eu + hz⟩)
  · rw [← hBy_card]; exact triple_DF_y F₀ By Bz c₁ a₁ ha₁y hc₁z 2 5 F₀ By (fun p x => 2 * p.1 - x) (fun p x => x - p.2)
      (fun _ _ x h2 h5 => ⟨by rcases mem_image.mp h5 with ⟨b, hb, he⟩; rw [show 2 * _ - x = b by linear_combination he]; exact hb,
                            by rcases mem_image.mp h2 with ⟨u, hu, he⟩; rw [show x - _ = u by linear_combination -he]; exact hu⟩)
      (fun _ _ _ _ _ eb eu => ⟨by linear_combination -eb - eu, by linear_combination -eb⟩)

private lemma triple_groupCDEF_bounds {r m : ℕ} (h3 : ¬ 3 ∣ (2 * r * m + 1))
    (F₀ By Bz : Finset (ZMod (2 * r * m + 1))) (c₁ a₁ : ZMod (2 * r * m + 1))
    (ha₁y : a₁ ∈ By) (hc₁z : c₁ ∈ Bz) (hcard_eq : By.card = Bz.card) :
    let M := (2 * r * m + 1) - F₀.card
    let f0 := F₀.card
    let d := By.card
    let ps := triplePairSum F₀ By Bz c₁ a₁
    ps 3 4 ≤ M * (d * d) ∧ ps 3 5 ≤ M * (d * d) ∧ ps 3 6 ≤ M * (d * d) ∧
    ps 4 5 ≤ M * (d * d) ∧ ps 4 6 ≤ M * (d * d) ∧ ps 5 6 ≤ M * (d * d) ∧
    ps 0 9 ≤ M * f0 ∧ ps 0 10 ≤ M * f0 ∧ ps 1 7 ≤ M * f0 ∧ ps 1 8 ≤ M * f0 ∧
    ps 1 10 ≤ M * f0 ∧ ps 2 7 ≤ M * f0 ∧ ps 2 9 ≤ M * f0 ∧
    ps 3 9 ≤ M * d ∧ ps 3 10 ≤ M * d ∧ ps 4 8 ≤ M * d ∧ ps 4 9 ≤ M * d ∧
    ps 4 10 ≤ M * d ∧ ps 5 7 ≤ M * d ∧ ps 5 8 ≤ M * d ∧ ps 5 10 ≤ M * d ∧
    ps 6 7 ≤ M * d ∧ ps 6 8 ≤ M * d ∧ ps 6 9 ≤ M * d ∧
    ps 7 10 ≤ M ∧ ps 8 9 ≤ M := by
  classical
  intro M f0 d ps
  let N := 2 * r * m + 1
  have hcop2 := coprime_two_of_odd (by intro ⟨q, hq⟩; dsimp [N] at hq; rw [mul_assoc] at hq; omega : ¬ 2 ∣ N)
  have hcop3 := coprime_three_of_not_dvd h3
  have hBy_card : By.card = d := rfl
  have hBz_card : Bz.card = d := hcard_eq.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc ps 3 4 ≤ M * (By.card * Bz.card) :=
          triple_DF_y F₀ By Bz c₁ a₁ ha₁y hc₁z 3 4 Bz By (fun p x => x + p.1 - a₁) (fun p x => x + p.2 - a₁)
            (fun _ _ x h3 h4 => ⟨by rcases mem_image.mp h3 with ⟨b, hb, he⟩; rw [show x + _ - a₁ = b by linear_combination -he]; exact hb,
                                  by rcases mem_image.mp h4 with ⟨b, hb, he⟩; rw [show x + _ - a₁ = b by linear_combination -he]; exact hb⟩)
            (fun _ _ _ _ _ eb eu => ⟨by linear_combination eu - eb, by linear_combination eb⟩)
      _ = M * (d * d) := by rw [hBy_card, hBz_card]
  · calc ps 3 5 ≤ M * (By.card * By.card) :=
          triple_DF_z F₀ By Bz c₁ a₁ ha₁y hc₁z 3 5 By By (fun p x => x + p.1 - a₁) (fun p x => 2 * p.1 - x)
            (fun _ _ x h3 h5 => ⟨by rcases mem_image.mp h3 with ⟨b, hb, he⟩; rw [show x + _ - a₁ = b by linear_combination -he]; exact hb,
                                  by rcases mem_image.mp h5 with ⟨b, hb, he⟩; rw [show 2 * _ - x = b by linear_combination he]; exact hb⟩)
            (fun y1 y2 _ _ _ eb eu =>
              let hy := unique_sol_mul_zmod hcop3 (3 * y2) y1 y2 (by linear_combination eb + eu) (by ring)
              ⟨hy, by linear_combination eb - hy⟩)
      _ = M * (d * d) := by rw [hBy_card]
  · calc ps 3 6 ≤ M * (By.card * Bz.card) :=
          triple_DF_y F₀ By Bz c₁ a₁ ha₁y hc₁z 3 6 Bz By (fun p x => x + p.1 - a₁) (fun p x => 2 * p.2 - x)
            (fun _ _ x h3 h6 => ⟨by rcases mem_image.mp h3 with ⟨b, hb, he⟩; rw [show x + _ - a₁ = b by linear_combination -he]; exact hb,
                                  by rcases mem_image.mp h6 with ⟨b, hb, he⟩; rw [show 2 * _ - x = b by linear_combination he]; exact hb⟩)
            (fun _ z1 z2 _ _ eb eu =>
              let hx : _ = _ := by linear_combination eb
              ⟨unique_sol_mul_zmod hcop2 (2 * z2) z1 z2 (by linear_combination eu + hx) (by ring), hx⟩)
      _ = M * (d * d) := by rw [hBy_card, hBz_card]
  · calc ps 4 5 ≤ M * (Bz.card * By.card) :=
          triple_DF_y F₀ By Bz c₁ a₁ ha₁y hc₁z 4 5 By Bz (fun p x => x + p.2 - a₁) (fun p x => 2 * p.1 - x)
            (fun _ _ x h4 h5 => ⟨by rcases mem_image.mp h4 with ⟨b, hb, he⟩; rw [show x + _ - a₁ = b by linear_combination -he]; exact hb,
                                  by rcases mem_image.mp h5 with ⟨b, hb, he⟩; rw [show 2 * _ - x = b by linear_combination he]; exact hb⟩)
            (fun _ _ _ _ _ eb eu => ⟨by linear_combination eb + eu, by linear_combination -eu⟩)
      _ = M * (d * d) := by rw [hBy_card, hBz_card]
  · calc ps 4 6 ≤ M * (Bz.card * Bz.card) :=
          triple_DF_y F₀ By Bz c₁ a₁ ha₁y hc₁z 4 6 Bz Bz (fun p x => x + p.2 - a₁) (fun p x => 2 * p.2 - x)
            (fun _ _ x h4 h6 => ⟨by rcases mem_image.mp h4 with ⟨b, hb, he⟩; rw [show x + _ - a₁ = b by linear_combination -he]; exact hb,
                                  by rcases mem_image.mp h6 with ⟨b, hb, he⟩; rw [show 2 * _ - x = b by linear_combination he]; exact hb⟩)
            (fun _ z1 z2 _ _ eb eu =>
              let hz := unique_sol_mul_zmod hcop3 (3 * z2) z1 z2 (by linear_combination eb + eu) (by ring)
              ⟨hz, by linear_combination eb - hz⟩)
      _ = M * (d * d) := by rw [hBz_card]
  · calc ps 5 6 ≤ M * (By.card * Bz.card) :=
          triple_DF_y F₀ By Bz c₁ a₁ ha₁y hc₁z 5 6 Bz By (fun p x => 2 * p.1 - x) (fun p x => 2 * p.2 - x)
            (fun p _ x h5 h6 => ⟨by rcases mem_image.mp h5 with ⟨b, hb, he⟩; rw [show 2 * p.1 - x = b by linear_combination he]; exact hb,
                                  by rcases mem_image.mp h6 with ⟨b, hb, he⟩; rw [show 2 * p.2 - x = b by linear_combination he]; exact hb⟩)
            (fun _ z1 z2 x1 x2 eb eu =>
              have hx : x1 = x2 := by linear_combination -eb
              ⟨unique_sol_mul_zmod hcop2 (2 * z2) z1 z2 (by linear_combination eu + hx) (by ring), hx⟩)
      _ = M * (d * d) := by rw [hBy_card, hBz_card]
  · exact triple_S_y F₀ By Bz c₁ a₁ ha₁y hc₁z 0 9 F₀ (fun _ x => x - a₁)
      (fun _ _ x h0 _ => by rcases mem_image.mp h0 with ⟨u, hu, he⟩; rw [show x - a₁ = u by linear_combination -he]; exact hu)
      (fun _ _ _ x1 x2 _ hj1 _ hj2 hg => by
        simp only [tripleTset, mem_singleton] at hj1 hj2
        have hx : x1 = x2 := by linear_combination hg
        exact ⟨by linear_combination hj1 - hj2 - hx, hx⟩)
  · exact triple_S_y F₀ By Bz c₁ a₁ ha₁y hc₁z 0 10 F₀ (fun _ x => x - a₁)
      (fun _ _ x h0 _ => by rcases mem_image.mp h0 with ⟨u, hu, he⟩; rw [show x - a₁ = u by linear_combination -he]; exact hu)
      (fun _ z1 z2 x1 x2 _ hj1 _ hj2 hg => by
        simp only [tripleTset, mem_singleton] at hj1 hj2
        have hx : x1 = x2 := by linear_combination hg
        exact ⟨unique_sol_mul_zmod hcop2 (2 * z2) z1 z2 (by linear_combination -hj1 + hj2 + hx) (by ring), hx⟩)
  · exact triple_S_y F₀ By Bz c₁ a₁ ha₁y hc₁z 1 7 F₀ (fun p x => x - p.1)
      (fun p _ x h1 _ => by rcases mem_image.mp h1 with ⟨u, hu, he⟩; rw [show x - p.1 = u by linear_combination -he]; exact hu)
      (fun _ _ _ x1 x2 _ hj1 _ hj2 hg => by
        simp only [tripleTset, mem_singleton] at hj1 hj2
        have hx : x1 = x2 := by linear_combination hg
        exact ⟨by linear_combination hj1 - hj2 - hx, hx⟩)
  · exact triple_S_y F₀ By Bz c₁ a₁ ha₁y hc₁z 1 8 F₀ (fun p x => x - p.1)
      (fun p _ x h1 _ => by rcases mem_image.mp h1 with ⟨u, hu, he⟩; rw [show x - p.1 = u by linear_combination -he]; exact hu)
      (fun _ _ _ x1 x2 _ hj1 _ hj2 hg => by
        simp only [tripleTset, mem_singleton] at hj1 hj2
        have hx : x1 = x2 := by linear_combination hg
        exact ⟨by linear_combination -hj1 + hj2 + hx, hx⟩)
  · exact triple_S_y F₀ By Bz c₁ a₁ ha₁y hc₁z 1 10 F₀ (fun p x => x - p.1)
      (fun p _ x h1 _ => by rcases mem_image.mp h1 with ⟨u, hu, he⟩; rw [show x - p.1 = u by linear_combination -he]; exact hu)
      (fun _ z1 z2 x1 x2 _ hj1 _ hj2 hg => by
        simp only [tripleTset, mem_singleton] at hj1 hj2
        have hx : x1 = x2 := by linear_combination hg
        exact ⟨unique_sol_mul_zmod hcop2 (2 * z2) z1 z2 (by linear_combination -hj1 + hj2 + hx) (by ring), hx⟩)
  · exact triple_S_y F₀ By Bz c₁ a₁ ha₁y hc₁z 2 7 F₀ (fun p x => x - p.2)
      (fun p _ x h2 _ => by rcases mem_image.mp h2 with ⟨u, hu, he⟩; rw [show x - p.2 = u by linear_combination -he]; exact hu)
      (fun _ z1 z2 _ _ _ hj1 _ hj2 hg => by
        simp only [tripleTset, mem_singleton] at hj1 hj2
        have hz := unique_sol_mul_zmod hcop2 (2 * z2) z1 z2 (by linear_combination hj1 - hj2 - hg) (by ring)
        exact ⟨hz, by linear_combination hg + hz⟩)
  · exact triple_S_y F₀ By Bz c₁ a₁ ha₁y hc₁z 2 9 F₀ (fun p x => x - p.2)
      (fun p _ x h2 _ => by rcases mem_image.mp h2 with ⟨u, hu, he⟩; rw [show x - p.2 = u by linear_combination -he]; exact hu)
      (fun _ z1 z2 _ _ _ hj1 _ hj2 hg => by
        simp only [tripleTset, mem_singleton] at hj1 hj2
        have hz := unique_sol_mul_zmod hcop2 (2 * z2) z1 z2 (by linear_combination hj1 - hj2 - hg) (by ring)
        exact ⟨hz, by linear_combination hg + hz⟩)
  · exact triple_S_y F₀ By Bz c₁ a₁ ha₁y hc₁z 3 9 By (fun p x => x + p.1 - a₁)
      (fun p _ x h3 _ => by rcases mem_image.mp h3 with ⟨b, hb, he⟩; rw [show x + p.1 - a₁ = b by linear_combination -he]; exact hb)
      (fun _ _ _ x1 x2 _ hj1 _ hj2 hg => by
        simp only [tripleTset, mem_singleton] at hj1 hj2
        have hx : x1 = x2 := by linear_combination hg
        exact ⟨by linear_combination hj1 - hj2 - hx, hx⟩)
  · exact triple_S_y F₀ By Bz c₁ a₁ ha₁y hc₁z 3 10 By (fun p x => x + p.1 - a₁)
      (fun p _ x h3 _ => by rcases mem_image.mp h3 with ⟨b, hb, he⟩; rw [show x + p.1 - a₁ = b by linear_combination -he]; exact hb)
      (fun _ z1 z2 x1 x2 _ hj1 _ hj2 hg => by
        simp only [tripleTset, mem_singleton] at hj1 hj2
        have hx : x1 = x2 := by linear_combination hg
        exact ⟨unique_sol_mul_zmod hcop2 (2 * z2) z1 z2 (by linear_combination -hj1 + hj2 + hx) (by ring), hx⟩)
  · rw [← hBz_card]; exact triple_S_y F₀ By Bz c₁ a₁ ha₁y hc₁z 4 8 Bz (fun p x => x + p.2 - a₁)
      (fun p _ x h4 _ => by rcases mem_image.mp h4 with ⟨b, hb, he⟩; rw [show x + p.2 - a₁ = b by linear_combination -he]; exact hb)
      (fun _ z1 z2 _ _ _ hj1 _ hj2 hg => by
        simp only [tripleTset, mem_singleton] at hj1 hj2
        have hz := unique_sol_mul_zmod hcop2 (2 * z2) z1 z2 (by linear_combination hg - hj1 + hj2) (by ring)
        exact ⟨hz, by linear_combination hg - hz⟩)
  · rw [← hBz_card]; exact triple_S_z F₀ By Bz c₁ a₁ ha₁y hc₁z 4 9 Bz (fun p x => x + p.2 - a₁)
      (fun p _ x h4 _ => by rcases mem_image.mp h4 with ⟨b, hb, he⟩; rw [show x + p.2 - a₁ = b by linear_combination -he]; exact hb)
      (fun y1 y2 _ x1 x2 _ hj1 _ hj2 hg => by
        simp only [tripleTset, mem_singleton] at hj1 hj2
        have hx : x1 = x2 := by linear_combination hg
        exact ⟨unique_sol_mul_zmod hcop2 (2 * y2) y1 y2 (by linear_combination -hj1 + hj2 + hx) (by ring), hx⟩)
  · rw [← hBz_card]; exact triple_S_y F₀ By Bz c₁ a₁ ha₁y hc₁z 4 10 Bz (fun p x => x + p.2 - a₁)
      (fun p _ x h4 _ => by rcases mem_image.mp h4 with ⟨b, hb, he⟩; rw [show x + p.2 - a₁ = b by linear_combination -he]; exact hb)
      (fun _ z1 z2 _ _ _ hj1 _ hj2 hg => by
        simp only [tripleTset, mem_singleton] at hj1 hj2
        have hz := unique_sol_mul_zmod hcop3 (3 * z2) z1 z2 (by linear_combination hg - hj1 + hj2) (by ring)
        exact ⟨hz, by linear_combination hg - hz⟩)
  · exact triple_S_y F₀ By Bz c₁ a₁ ha₁y hc₁z 5 7 By (fun p x => 2 * p.1 - x)
      (fun p _ x h5 _ => by rcases mem_image.mp h5 with ⟨b, hb, he⟩; rw [show 2 * p.1 - x = b by linear_combination he]; exact hb)
      (fun _ _ _ x1 x2 _ hj1 _ hj2 hg => by
        simp only [tripleTset, mem_singleton] at hj1 hj2
        have hx : x1 = x2 := by linear_combination -hg
        exact ⟨by linear_combination hj1 - hj2 - hx, hx⟩)
  · exact triple_S_y F₀ By Bz c₁ a₁ ha₁y hc₁z 5 8 By (fun p x => 2 * p.1 - x)
      (fun p _ x h5 _ => by rcases mem_image.mp h5 with ⟨b, hb, he⟩; rw [show 2 * p.1 - x = b by linear_combination he]; exact hb)
      (fun _ _ _ x1 x2 _ hj1 _ hj2 hg => by
        simp only [tripleTset, mem_singleton] at hj1 hj2
        have hx : x1 = x2 := by linear_combination -hg
        exact ⟨by linear_combination -hj1 + hj2 + hx, hx⟩)
  · exact triple_S_y F₀ By Bz c₁ a₁ ha₁y hc₁z 5 10 By (fun p x => 2 * p.1 - x)
      (fun p _ x h5 _ => by rcases mem_image.mp h5 with ⟨b, hb, he⟩; rw [show 2 * p.1 - x = b by linear_combination he]; exact hb)
      (fun _ z1 z2 x1 x2 _ hj1 _ hj2 hg => by
        simp only [tripleTset, mem_singleton] at hj1 hj2
        have hx : x1 = x2 := by linear_combination -hg
        exact ⟨unique_sol_mul_zmod hcop2 (2 * z2) z1 z2 (by linear_combination -hj1 + hj2 + hx) (by ring), hx⟩)
  · rw [← hBz_card]; exact triple_S_y F₀ By Bz c₁ a₁ ha₁y hc₁z 6 7 Bz (fun p x => 2 * p.2 - x)
      (fun p _ x h6 _ => by rcases mem_image.mp h6 with ⟨b, hb, he⟩; rw [show 2 * p.2 - x = b by linear_combination he]; exact hb)
      (fun _ z1 z2 _ _ _ hj1 _ hj2 hg => by
        simp only [tripleTset, mem_singleton] at hj1 hj2
        have hz := unique_sol_mul_zmod hcop3 (3 * z2) z1 z2 (by linear_combination hg + hj1 - hj2) (by ring)
        exact ⟨hz, by linear_combination 2 * hz - hg⟩)
  · rw [← hBz_card]; exact triple_S_y F₀ By Bz c₁ a₁ ha₁y hc₁z 6 8 Bz (fun p x => 2 * p.2 - x)
      (fun p _ x h6 _ => by rcases mem_image.mp h6 with ⟨b, hb, he⟩; rw [show 2 * p.2 - x = b by linear_combination he]; exact hb)
      (fun _ z1 z2 _ _ _ hj1 _ hj2 hg => by
        simp only [tripleTset, mem_singleton] at hj1 hj2
        have hz : z1 = z2 := by linear_combination hg + hj1 - hj2
        exact ⟨hz, by linear_combination 2 * hz - hg⟩)
  · rw [← hBz_card]; exact triple_S_y F₀ By Bz c₁ a₁ ha₁y hc₁z 6 9 Bz (fun p x => 2 * p.2 - x)
      (fun p _ x h6 _ => by rcases mem_image.mp h6 with ⟨b, hb, he⟩; rw [show 2 * p.2 - x = b by linear_combination he]; exact hb)
      (fun _ z1 z2 _ _ _ hj1 _ hj2 hg => by
        simp only [tripleTset, mem_singleton] at hj1 hj2
        have hz := unique_sol_mul_zmod hcop3 (3 * z2) z1 z2 (by linear_combination hg + hj1 - hj2) (by ring)
        exact ⟨hz, by linear_combination 2 * hz - hg⟩)
  · simpa using triple_S_y F₀ By Bz c₁ a₁ ha₁y hc₁z 7 10 ({0} : Finset (ZMod N)) (fun _ _ => 0)
      (fun _ _ _ _ _ => by simp)
      (fun _ z1 z2 _ _ hi1 hj1 hi2 hj2 _ => by
        simp only [tripleTset, mem_singleton] at hi1 hj1 hi2 hj2
        have e1 := hi1.symm.trans hj1
        have e2 := hi2.symm.trans hj2
        have hz := unique_sol_mul_zmod hcop3 (3 * z2) z1 z2 (by linear_combination e2 - e1) (by ring)
        exact ⟨hz, by linear_combination hi1 - hi2 - hz⟩)
  · simpa using triple_S_z F₀ By Bz c₁ a₁ ha₁y hc₁z 8 9 ({0} : Finset (ZMod N)) (fun _ _ => 0)
      (fun _ _ _ _ _ => by simp)
      (fun y1 y2 _ _ _ hi1 hj1 hi2 hj2 _ => by
        simp only [tripleTset, mem_singleton] at hi1 hj1 hi2 hj2
        have e1 := hi1.symm.trans hj1
        have e2 := hi2.symm.trans hj2
        have hy := unique_sol_mul_zmod hcop3 (3 * y2) y1 y2 (by linear_combination e2 - e1) (by ring)
        exact ⟨hy, by linear_combination hi1 - hi2 - hy⟩)

open Classical in
/-- **Recursive Triple `(y, z, x)` Inclusion–Exclusion Upper Bound (`N3Bound`)**.
Proved cleanly using the 11-set Bonferroni lemma `card_compl_biUnion_le` + `card_valid_pair_le`
(valid for odd `N` with `¬ 3 ∣ N`). -/
theorem card_valid_triple_le {r m : ℕ} (h3 : ¬ 3 ∣ (2 * r * m + 1))
    (F₀ : Finset (ZMod (2 * r * m + 1))) (h0F : (0 : ZMod (2 * r * m + 1)) ∈ F₀)
    (hFsym : ∀ u ∈ F₀, -u ∈ F₀)
    (By Bz : Finset (ZMod (2 * r * m + 1))) (c₁ a₁ : ZMod (2 * r * m + 1))
    (hc₁y : c₁ ∈ By) (ha₁y : a₁ ∈ By) (hc₁z : c₁ ∈ Bz)
    (hcard_eq : By.card = Bz.card)
    (hN_ge : 3 * F₀.card + 4 * By.card + 4 ≤ 2 * r * m + 1) :
    let N := 2 * r * m + 1
    (Finset.univ.filter (fun p : ZMod N × ZMod N × ZMod N =>
      (∀ b ∈ By, p.1 - b ∉ F₀) ∧
      (∀ b ∈ By, ∀ b' ∈ By, b ≠ b' → absDist r m p.1 b ≠ absDist r m p.1 b') ∧
      (p.2.1 ≠ a₁) ∧ (p.2.1 ∉ By) ∧ (p.1 ∉ Bz) ∧
      (∀ b ∈ Bz, p.2.1 - b ∉ F₀) ∧
      (p.2.1 - p.1 ∉ F₀) ∧
      (∀ b ∈ By, p.2.1 ≠ c₁ + b - p.1) ∧ (∀ b ∈ By, p.2.1 ≠ 2 * p.1 - b) ∧
      (p.2.2 - a₁ ∉ F₀) ∧ (p.2.2 - p.1 ∉ F₀) ∧ (p.2.2 - p.2.1 ∉ F₀) ∧
      (∀ b ∈ By, p.2.2 ≠ a₁ + b - p.1) ∧ (∀ b ∈ Bz, p.2.2 ≠ a₁ + b - p.2.1) ∧
      (∀ b ∈ By, p.2.2 ≠ 2 * p.1 - b) ∧ (∀ b ∈ Bz, p.2.2 ≠ 2 * p.2.1 - b) ∧
      (p.2.2 ≠ a₁ + p.1 - p.2.1) ∧ (p.2.2 ≠ a₁ + p.2.1 - p.1) ∧
      (p.2.2 ≠ 2 * p.1 - p.2.1) ∧ (p.2.2 ≠ 2 * p.2.1 - p.1))).card ≤
    N3Bound (2 * r * m + 1) F₀.card By.card := by
  intro N
  have : NeZero N := ⟨by omega⟩
  set f0 := F₀.card
  set d := By.card
  set P := tripleP F₀ By Bz c₁ a₁
  set Tset := tripleTset F₀ By Bz a₁
  set ps := triplePairSum F₀ By Bz c₁ a₁
  have hP_le : P.card ≤ N2Bound N f0 d := by
    refine le_trans (Finset.card_le_card fun ⟨y, z⟩ hp => ?_)
      (card_valid_pair_le h3 F₀ h0F hFsym By c₁ hc₁y (by omega))
    rcases mem_tripleP.mp hp with ⟨h1, h2, _, _, _, h6, h7, h8, h9⟩
    exact mem_filter.mpr ⟨mem_univ _, h1, h2, h6 c₁ hc₁z, h7, h8, h9⟩
  have hsumT : ∀ p : ZMod N × ZMod N, ∑ i : Fin 11, (Tset p i).card = 3 * f0 + 4 * d + 4 := by
    intro p
    rw [show (∑ i : Fin 11, (Tset p i).card) =
        (Tset p 0).card + (Tset p 1).card + (Tset p 2).card + (Tset p 3).card +
        (Tset p 4).card + (Tset p 5).card + (Tset p 6).card + (Tset p 7).card +
        (Tset p 8).card + (Tset p 9).card + (Tset p 10).card by
      simp [Fin.sum_univ_succ]; ring]
    have c0 : (Tset p 0).card = f0 := Finset.card_image_of_injective _ (add_right_injective _)
    have c1 : (Tset p 1).card = f0 := Finset.card_image_of_injective _ (add_right_injective _)
    have c2 : (Tset p 2).card = f0 := Finset.card_image_of_injective _ (add_right_injective _)
    have c3 : (Tset p 3).card = d := Finset.card_image_of_injective _ fun _ _ h => by linear_combination h
    have c4 : (Tset p 4).card = d := by
      rw [show (Tset p 4) = Bz.image (fun b => a₁ + b - p.2) from rfl,
          Finset.card_image_of_injective _ fun _ _ h => by linear_combination h, hcard_eq.symm]
    have c5 : (Tset p 5).card = d := Finset.card_image_of_injective _ fun _ _ h => by linear_combination -h
    have c6 : (Tset p 6).card = d := by
      rw [show (Tset p 6) = Bz.image (fun b => 2 * p.2 - b) from rfl,
          Finset.card_image_of_injective _ fun _ _ h => by linear_combination -h, hcard_eq.symm]
    have c7 : (Tset p 7).card = 1 := Finset.card_singleton _
    have c8 : (Tset p 8).card = 1 := Finset.card_singleton _
    have c9 : (Tset p 9).card = 1 := Finset.card_singleton _
    have c10 : (Tset p 10).card = 1 := Finset.card_singleton _
    rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]; ring
  have hsplit : (Finset.univ.filter (fun p : ZMod N × ZMod N × ZMod N =>
      (∀ b ∈ By, p.1 - b ∉ F₀) ∧
      (∀ b ∈ By, ∀ b' ∈ By, b ≠ b' → absDist r m p.1 b ≠ absDist r m p.1 b') ∧
      (p.2.1 ≠ a₁) ∧ (p.2.1 ∉ By) ∧ (p.1 ∉ Bz) ∧
      (∀ b ∈ Bz, p.2.1 - b ∉ F₀) ∧
      (p.2.1 - p.1 ∉ F₀) ∧
      (∀ b ∈ By, p.2.1 ≠ c₁ + b - p.1) ∧ (∀ b ∈ By, p.2.1 ≠ 2 * p.1 - b) ∧
      (p.2.2 - a₁ ∉ F₀) ∧ (p.2.2 - p.1 ∉ F₀) ∧ (p.2.2 - p.2.1 ∉ F₀) ∧
      (∀ b ∈ By, p.2.2 ≠ a₁ + b - p.1) ∧ (∀ b ∈ Bz, p.2.2 ≠ a₁ + b - p.2.1) ∧
      (∀ b ∈ By, p.2.2 ≠ 2 * p.1 - b) ∧ (∀ b ∈ Bz, p.2.2 ≠ 2 * p.2.1 - b) ∧
      (p.2.2 ≠ a₁ + p.1 - p.2.1) ∧ (p.2.2 ≠ a₁ + p.2.1 - p.1) ∧
      (p.2.2 ≠ 2 * p.1 - p.2.1) ∧ (p.2.2 ≠ 2 * p.2.1 - p.1))).card ≤
      ∑ p ∈ P, (Finset.univ \ Finset.univ.biUnion (Tset p)).card := by
    have heq : (Finset.univ.filter (fun p : ZMod N × ZMod N × ZMod N =>
      (∀ b ∈ By, p.1 - b ∉ F₀) ∧
      (∀ b ∈ By, ∀ b' ∈ By, b ≠ b' → absDist r m p.1 b ≠ absDist r m p.1 b') ∧
      (p.2.1 ≠ a₁) ∧ (p.2.1 ∉ By) ∧ (p.1 ∉ Bz) ∧
      (∀ b ∈ Bz, p.2.1 - b ∉ F₀) ∧
      (p.2.1 - p.1 ∉ F₀) ∧
      (∀ b ∈ By, p.2.1 ≠ c₁ + b - p.1) ∧ (∀ b ∈ By, p.2.1 ≠ 2 * p.1 - b) ∧
      (p.2.2 - a₁ ∉ F₀) ∧ (p.2.2 - p.1 ∉ F₀) ∧ (p.2.2 - p.2.1 ∉ F₀) ∧
      (∀ b ∈ By, p.2.2 ≠ a₁ + b - p.1) ∧ (∀ b ∈ Bz, p.2.2 ≠ a₁ + b - p.2.1) ∧
      (∀ b ∈ By, p.2.2 ≠ 2 * p.1 - b) ∧ (∀ b ∈ Bz, p.2.2 ≠ 2 * p.2.1 - b) ∧
      (p.2.2 ≠ a₁ + p.1 - p.2.1) ∧ (p.2.2 ≠ a₁ + p.2.1 - p.1) ∧
      (p.2.2 ≠ 2 * p.1 - p.2.1) ∧ (p.2.2 ≠ 2 * p.2.1 - p.1))).card =
      ∑ p ∈ P, (Finset.univ.filter (fun x : ZMod N =>
        (x - a₁ ∉ F₀) ∧ (x - p.1 ∉ F₀) ∧ (x - p.2 ∉ F₀) ∧
        (∀ b ∈ By, x ≠ a₁ + b - p.1) ∧ (∀ b ∈ Bz, x ≠ a₁ + b - p.2) ∧
        (∀ b ∈ By, x ≠ 2 * p.1 - b) ∧ (∀ b ∈ Bz, x ≠ 2 * p.2 - b) ∧
        (x ≠ a₁ + p.1 - p.2) ∧ (x ≠ a₁ + p.2 - p.1) ∧
        (x ≠ 2 * p.1 - p.2) ∧ (x ≠ 2 * p.2 - p.1))).card := by
      rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
      have hR : ∑ p ∈ P, (Finset.univ.filter (fun x : ZMod N =>
          (x - a₁ ∉ F₀) ∧ (x - p.1 ∉ F₀) ∧ (x - p.2 ∉ F₀) ∧
          (∀ b ∈ By, x ≠ a₁ + b - p.1) ∧ (∀ b ∈ Bz, x ≠ a₁ + b - p.2) ∧
          (∀ b ∈ By, x ≠ 2 * p.1 - b) ∧ (∀ b ∈ Bz, x ≠ 2 * p.2 - b) ∧
          (x ≠ a₁ + p.1 - p.2) ∧ (x ≠ a₁ + p.2 - p.1) ∧
          (x ≠ 2 * p.1 - p.2) ∧ (x ≠ 2 * p.2 - p.1))).card =
          ∑ y : ZMod N, ∑ z : ZMod N, if tripleValidPair F₀ By Bz c₁ a₁ y z then
            (Finset.univ.filter (fun x : ZMod N =>
              (x - a₁ ∉ F₀) ∧ (x - y ∉ F₀) ∧ (x - z ∉ F₀) ∧
              (∀ b ∈ By, x ≠ a₁ + b - y) ∧ (∀ b ∈ Bz, x ≠ a₁ + b - z) ∧
              (∀ b ∈ By, x ≠ 2 * y - b) ∧ (∀ b ∈ Bz, x ≠ 2 * z - b) ∧
              (x ≠ a₁ + y - z) ∧ (x ≠ a₁ + z - y) ∧
              (x ≠ 2 * y - z) ∧ (x ≠ 2 * z - y))).card
          else 0 := by
        simp only [P, tripleP, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
        rfl
      rw [hR]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.card_filter]
      by_cases hyz : tripleValidPair F₀ By Bz c₁ a₁ y z
      · rw [if_pos hyz]
        refine Finset.sum_congr rfl fun x _ => ?_
        rcases hyz with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        have hiff : ((∀ b ∈ By, y - b ∉ F₀) ∧
          (∀ b ∈ By, ∀ b' ∈ By, b ≠ b' → absDist r m y b ≠ absDist r m y b') ∧
          (z ≠ a₁) ∧ (z ∉ By) ∧ (y ∉ Bz) ∧
          (∀ b ∈ Bz, z - b ∉ F₀) ∧ (z - y ∉ F₀) ∧
          (∀ b ∈ By, z ≠ c₁ + b - y) ∧ (∀ b ∈ By, z ≠ 2 * y - b) ∧
          (x - a₁ ∉ F₀) ∧ (x - y ∉ F₀) ∧ (x - z ∉ F₀) ∧
          (∀ b ∈ By, x ≠ a₁ + b - y) ∧ (∀ b ∈ Bz, x ≠ a₁ + b - z) ∧
          (∀ b ∈ By, x ≠ 2 * y - b) ∧ (∀ b ∈ Bz, x ≠ 2 * z - b) ∧
          (x ≠ a₁ + y - z) ∧ (x ≠ a₁ + z - y) ∧
          (x ≠ 2 * y - z) ∧ (x ≠ 2 * z - y)) ↔
          ((x - a₁ ∉ F₀) ∧ (x - y ∉ F₀) ∧ (x - z ∉ F₀) ∧
          (∀ b ∈ By, x ≠ a₁ + b - y) ∧ (∀ b ∈ Bz, x ≠ a₁ + b - z) ∧
          (∀ b ∈ By, x ≠ 2 * y - b) ∧ (∀ b ∈ Bz, x ≠ 2 * z - b) ∧
          (x ≠ a₁ + y - z) ∧ (x ≠ a₁ + z - y) ∧
          (x ≠ 2 * y - z) ∧ (x ≠ 2 * z - y)) :=
          ⟨fun ⟨_,_,_,_,_,_,_,_,_,r⟩ => r, fun r => ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,r⟩⟩
        simp only [hiff]
      · rw [if_neg hyz]
        refine Finset.sum_eq_zero fun x _ => if_neg fun h => hyz ?_
        rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    rw [heq]
    refine Finset.sum_le_sum fun p _ => Finset.card_le_card fun x hx => ?_
    rcases (mem_filter.mp hx).2 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine mem_sdiff.mpr ⟨mem_univ x, ?_⟩
    simp only [mem_biUnion, mem_univ, true_and, not_exists]
    intro i; fin_cases i
    · rintro hm; rcases mem_image.mp hm with ⟨u, hu, rfl⟩; exact h0 (by simpa using hu)
    · rintro hm; rcases mem_image.mp hm with ⟨u, hu, rfl⟩; exact h1 (by simpa using hu)
    · rintro hm; rcases mem_image.mp hm with ⟨u, hu, rfl⟩; exact h2 (by simpa using hu)
    · rintro hm; rcases mem_image.mp hm with ⟨b, hb, rfl⟩; exact h3 b hb rfl
    · rintro hm; rcases mem_image.mp hm with ⟨b, hb, rfl⟩; exact h4 b hb rfl
    · rintro hm; rcases mem_image.mp hm with ⟨b, hb, rfl⟩; exact h5 b hb rfl
    · rintro hm; rcases mem_image.mp hm with ⟨b, hb, rfl⟩; exact h6 b hb rfl
    · simp only [Tset, tripleTset, mem_singleton]; exact h7
    · simp only [Tset, tripleTset, mem_singleton]; exact h8
    · simp only [Tset, tripleTset, mem_singleton]; exact h9
    · simp only [Tset, tripleTset, mem_singleton]; exact h10
  have hbon : ∑ p ∈ P, (Finset.univ \ Finset.univ.biUnion (Tset p)).card ≤
      P.card * (N - 3 * f0 - 4 * d - 4) +
      ∑ i : Fin 11, ∑ j ∈ Finset.univ.filter (fun j : Fin 11 => i < j), ps i j := by
    calc _ ≤ ∑ p ∈ P, ((N - 3 * f0 - 4 * d - 4) +
              ∑ i : Fin 11, ∑ j ∈ Finset.univ.filter (fun j : Fin 11 => i < j), (Tset p i ∩ Tset p j).card) :=
          Finset.sum_le_sum fun p _ => by
            have h := card_compl_biUnion_le (Tset p) (3 * f0 + 4 * d + 4)
              (le_of_eq (hsumT p).symm) (by rwa [ZMod.card])
            rw [ZMod.card] at h
            rwa [show N - (3 * f0 + 4 * d + 4) = N - 3 * f0 - 4 * d - 4 by omega] at h
      _ = P.card * (N - 3 * f0 - 4 * d - 4) +
          ∑ i : Fin 11, ∑ j ∈ Finset.univ.filter (fun j : Fin 11 => i < j), ps i j := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; congr 1
          let g (p : ZMod N × ZMod N) (i : Fin 11) : ℕ :=
            ∑ j ∈ Finset.univ.filter (fun j : Fin 11 => i < j), (Tset p i ∩ Tset p j).card
          exact (Finset.sum_comm (f := g)).trans (Finset.sum_congr rfl fun i _ =>
            Finset.sum_comm (f := fun p j => (Tset p i ∩ Tset p j).card))
  have hpair_expand :
      ∑ i : Fin 11, ∑ j ∈ Finset.univ.filter (fun j : Fin 11 => i < j), ps i j =
      ps 0 1 + ps 0 2 + ps 0 3 + ps 0 4 + ps 0 5 + ps 0 6 +
        ps 0 7 + ps 0 8 + ps 0 9 + ps 0 10 +
      ps 1 2 + ps 1 3 + ps 1 4 + ps 1 5 + ps 1 6 +
        ps 1 7 + ps 1 8 + ps 1 9 + ps 1 10 +
      ps 2 3 + ps 2 4 + ps 2 5 + ps 2 6 +
        ps 2 7 + ps 2 8 + ps 2 9 + ps 2 10 +
      ps 3 4 + ps 3 5 + ps 3 6 +
        ps 3 7 + ps 3 8 + ps 3 9 + ps 3 10 +
      ps 4 5 + ps 4 6 + ps 4 7 + ps 4 8 + ps 4 9 + ps 4 10 +
      ps 5 6 + ps 5 7 + ps 5 8 + ps 5 9 + ps 5 10 +
      ps 6 7 + ps 6 8 + ps 6 9 + ps 6 10 +
      ps 7 8 + ps 7 9 + ps 7 10 +
      ps 8 9 + ps 8 10 +
      ps 9 10 := by
    have f0' : Finset.univ.filter (fun j : Fin 11 => (0 : Fin 11) < j) = {1,2,3,4,5,6,7,8,9,10} := by decide
    have f1' : Finset.univ.filter (fun j : Fin 11 => (1 : Fin 11) < j) = {2,3,4,5,6,7,8,9,10} := by decide
    have f2' : Finset.univ.filter (fun j : Fin 11 => (2 : Fin 11) < j) = {3,4,5,6,7,8,9,10} := by decide
    have f3' : Finset.univ.filter (fun j : Fin 11 => (3 : Fin 11) < j) = {4,5,6,7,8,9,10} := by decide
    have f4' : Finset.univ.filter (fun j : Fin 11 => (4 : Fin 11) < j) = {5,6,7,8,9,10} := by decide
    have f5' : Finset.univ.filter (fun j : Fin 11 => (5 : Fin 11) < j) = {6,7,8,9,10} := by decide
    have f6' : Finset.univ.filter (fun j : Fin 11 => (6 : Fin 11) < j) = {7,8,9,10} := by decide
    have f7' : Finset.univ.filter (fun j : Fin 11 => (7 : Fin 11) < j) = {8,9,10} := by decide
    have f8' : Finset.univ.filter (fun j : Fin 11 => (8 : Fin 11) < j) = {9,10} := by decide
    have f9' : Finset.univ.filter (fun j : Fin 11 => (9 : Fin 11) < j) = {10} := by decide
    have f10' : Finset.univ.filter (fun j : Fin 11 => (10 : Fin 11) < j) = ∅ := by decide
    have hexp : ∀ f : Fin 11 → ℕ, ∑ i : Fin 11, f i =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 :=
      fun f => by simp [Fin.sum_univ_succ]; ring
    rw [hexp, f0', f1', f2', f3', f4', f5', f6', f7', f8', f9', f10']
    simp; ring
  rcases triple_zeros_sum h3 F₀ By Bz h0F hFsym c₁ a₁ ha₁y with
    ⟨hz_03, hz_04, hz_15, hz_26, hz_07, hz_08, hz_19, hz_28, hz_210,
     hz_37, hz_38, hz_47, hz_59, hz_610, hz_78, hz_79, hz_810, hz_910⟩
  rcases triple_groupAB_bounds F₀ By Bz h0F hFsym c₁ a₁ ha₁y hc₁z hcard_eq with
    ⟨hbound_01, hbound_02, hbound_12, h05, h13, h06, h14, h16, h23, h24, h25⟩
  rcases triple_groupCDEF_bounds h3 F₀ By Bz c₁ a₁ ha₁y hc₁z hcard_eq with
    ⟨h34, h35, h36, h45, h46, h56, h09, h010, h17, h18, h110, h27, h29,
     h39, h310, h48, h49, h410, h57, h58, h510, h67, h68, h69, h710, h89⟩
  refine le_trans (by convert hsplit.trans hbon) ?_
  change P.card * (N - 3 * f0 - 4 * d - 4) +
    ∑ i : Fin 11, ∑ j ∈ Finset.univ.filter (fun j : Fin 11 => i < j), ps i j ≤ N3Bound N f0 d
  rw [hpair_expand]
  dsimp only [ps]
  rw [hz_03, hz_04, hz_15, hz_26, hz_07, hz_08, hz_19, hz_28, hz_210,
      hz_37, hz_38, hz_47, hz_59, hz_610, hz_78, hz_79, hz_810, hz_910]
  unfold N3Bound
  linarith [Nat.mul_le_mul_right (N - 3 * f0 - 4 * d - 4) hP_le,
    hbound_01, hbound_02, hbound_12, h05, h13,
    h06, h14, h16, h23, h24, h25,
    h34, h35, h36, h45, h46, h56,
    h09, h010, h17, h18, h110, h27, h29,
    h39, h310, h48, h49, h410, h57, h58, h510, h67, h68, h69,
    h710, h89]

/-! ### Section 3: Exact Disproofs of `K_{6,6,6}` (`N = 649`) and `K_{10}` (`N = 271`) -/

/-- Exact integer inequality for `K_{6,6,6}` at `N = 649, r = 3, m = 108` (pure kernel!). -/
theorem arith_K666_N649 :
    ((649 - 1) * (649 - 5)
      * N3Bound 649 7 2
      * N3Bound 649 25 4
      * N3Bound 649 55 6
      * N3Bound 649 97 8
      * N3Bound 649 151 10) * 3 ^ 108 <
    2 * (6 * (Nat.factorial 6) ^ 3) * Nat.choose (3 * 108) 108 := by
  decide +kernel

/-- Exact integer inequality for `K_{10}` at `N = 271, r = 3, m = 45` (pure 1-neighbor bound!). -/
theorem arith_K10_N271 :
    ((271 - 1) * (271 - 3) * (271 - 7) * (271 - 13) * (271 - 21)
      * (271 - 31) * (271 - 43) * (271 - 57) * (271 - 73)) * 3 ^ 45 <
    2 * Nat.factorial 10 * Nat.choose (3 * 45) 45 := by
  decide +kernel

/-- Explicit automorphism set of `graphKaaa 6` of exact cardinality `6 * (6!)^3`. -/
def autKaaa6Map (p : Equiv.Perm (Fin 3) × (Fin 3 → Equiv.Perm (Fin 6))) : Equiv.Perm (Fin 18) where
  toFun i :=
    let blk : Fin 3 := ⟨i.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩
    let pos : Fin 6 := ⟨i.val % 6, Nat.mod_lt i.val (by decide)⟩
    ⟨(p.1 blk).val * 6 + (p.2 blk pos).val, by
      have h1 : (p.1 blk).val < 3 := (p.1 blk).isLt
      have h2 : (p.2 blk pos).val < 6 := (p.2 blk pos).isLt
      omega⟩
  invFun j :=
    let blk' : Fin 3 := ⟨j.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩
    let pos' : Fin 6 := ⟨j.val % 6, Nat.mod_lt j.val (by decide)⟩
    let blk : Fin 3 := p.1.symm blk'
    ⟨blk.val * 6 + ((p.2 blk).symm pos').val, by
      have h1 : blk.val < 3 := blk.isLt
      have h2 : ((p.2 blk).symm pos').val < 6 := ((p.2 blk).symm pos').isLt
      omega⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    have hd : ((p.1 ⟨i.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩).val * 6 +
        (p.2 ⟨i.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨i.val % 6, Nat.mod_lt i.val (by decide)⟩).val) / 6 =
        (p.1 ⟨i.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩).val := by
      have hlt : (p.2 ⟨i.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨i.val % 6, Nat.mod_lt i.val (by decide)⟩).val < 6 :=
        (p.2 _ _).isLt
      omega
    have hm : ((p.1 ⟨i.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩).val * 6 +
        (p.2 ⟨i.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨i.val % 6, Nat.mod_lt i.val (by decide)⟩).val) % 6 =
        (p.2 ⟨i.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨i.val % 6, Nat.mod_lt i.val (by decide)⟩).val := by
      have hlt : (p.2 ⟨i.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨i.val % 6, Nat.mod_lt i.val (by decide)⟩).val < 6 :=
        (p.2 _ _).isLt
      omega
    simp only [Fin.eta, hd, hm, Equiv.symm_apply_apply]
    omega
  right_inv j := by
    apply Fin.ext; dsimp only
    have hd : ((p.1.symm ⟨j.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩).val * 6 +
        ((p.2 (p.1.symm ⟨j.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩)).symm ⟨j.val % 6, Nat.mod_lt j.val (by decide)⟩).val) / 6 =
        (p.1.symm ⟨j.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩).val := by
      have hlt := ((p.2 (p.1.symm ⟨j.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩)).symm ⟨j.val % 6, Nat.mod_lt j.val (by decide)⟩).isLt
      omega
    have hm : ((p.1.symm ⟨j.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩).val * 6 +
        ((p.2 (p.1.symm ⟨j.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩)).symm ⟨j.val % 6, Nat.mod_lt j.val (by decide)⟩).val) % 6 =
        ((p.2 (p.1.symm ⟨j.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩)).symm ⟨j.val % 6, Nat.mod_lt j.val (by decide)⟩).val := by
      have hlt := ((p.2 (p.1.symm ⟨j.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩)).symm ⟨j.val % 6, Nat.mod_lt j.val (by decide)⟩).isLt
      omega
    simp only [Fin.eta, hd, hm, Equiv.apply_symm_apply]
    omega

lemma autKaaa6Map_injective : Function.Injective autKaaa6Map := by
  rintro ⟨π₁, τ₁⟩ ⟨π₂, τ₂⟩ heq
  have hval : ∀ (b : Fin 3) (x : Fin 6),
      (π₁ b).val * 6 + (τ₁ b x).val = (π₂ b).val * 6 + (τ₂ b x).val := fun b x => by
    have hi : b.val * 6 + x.val < 18 := by have := b.isLt; have := x.isLt; omega
    have h := congrArg (fun σ : Equiv.Perm (Fin 18) => (σ ⟨b.val * 6 + x.val, hi⟩).val) heq
    dsimp [autKaaa6Map] at h
    have hb : (⟨(b.val * 6 + x.val) / 6, by omega⟩ : Fin 3) = b := Fin.ext (by dsimp; have := x.isLt; omega)
    have hx : (⟨(b.val * 6 + x.val) % 6, by omega⟩ : Fin 6) = x := Fin.ext (by dsimp; have := x.isLt; omega)
    have hmod : (⟨x.val % 6, by omega⟩ : Fin 6) = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
    simpa [hb, hx, hmod] using h
  have hπ_eq : ∀ b : Fin 3, (π₁ b).val = (π₂ b).val := fun b => by
    have h := hval b ⟨0, by decide⟩
    have hτ1 : (τ₁ b ⟨0, by decide⟩).val < 6 := Fin.isLt _
    have hτ2 : (τ₂ b ⟨0, by decide⟩).val < 6 := Fin.isLt _
    have hdiv := congrArg (· / 6) h
    rw [mul_comm (π₁ b).val 6, mul_comm (π₂ b).val 6,
        Nat.mul_add_div (by decide), Nat.mul_add_div (by decide),
        Nat.div_eq_of_lt hτ1, Nat.div_eq_of_lt hτ2] at hdiv
    simpa using hdiv
  refine Prod.ext (Equiv.ext fun b => Fin.ext (hπ_eq b)) (funext fun b => Equiv.ext fun x => Fin.ext ?_)
  have h := hval b x
  rw [hπ_eq b] at h
  exact Nat.add_left_cancel h

lemma exists_autKaaa6 :
    ∃ AutSet : Finset (Equiv.Perm (Fin 18)),
      AutSet.card = 6 * (Nat.factorial 6) ^ 3 ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin 18, (graphKaaa 6).Adj (σ u) (σ v) ↔ (graphKaaa 6).Adj u v := by
  have h_all : ∀ (s : Finset (Equiv.Perm (Fin 3) × (Fin 3 → Equiv.Perm (Fin 6))))
      (σ : Equiv.Perm (Fin 18)),
      σ ∈ s.map ⟨autKaaa6Map, autKaaa6Map_injective⟩ →
      ∀ u v : Fin 18, (graphKaaa 6).Adj (σ u) (σ v) ↔ (graphKaaa 6).Adj u v := by
    intro s σ hσ u v
    rw [Finset.mem_map] at hσ
    rcases hσ with ⟨⟨π, τ⟩, _, rfl⟩
    change ((autKaaa6Map (π, τ) u).val / 6 ≠ (autKaaa6Map (π, τ) v).val / 6) ↔ (u.val / 6 ≠ v.val / 6)
    have hdiv : ∀ w : Fin 18, (autKaaa6Map (π, τ) w).val / 6 = (π ⟨w.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩).val := fun w => by
      dsimp [autKaaa6Map]
      have hlt := (τ ⟨w.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨w.val % 6, Nat.mod_lt w.val (by decide)⟩).isLt
      omega
    rw [hdiv u, hdiv v]
    constructor
    · intro h heq; exact h (congrArg (fun b : Fin 3 => (π b).val) (Fin.ext heq))
    · intro h heq; exact h (congrArg Fin.val (π.injective (Fin.ext heq)))
  refine ⟨Finset.univ.map ⟨autKaaa6Map, autKaaa6Map_injective⟩, ?_, h_all Finset.univ⟩
  rw [Finset.card_map, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin]
  norm_num [Nat.factorial]

/-- Helper: recursive prefix-embedding bound for `K_{6,6,6}`, parametric in `r, m`
(so Lean never unfolds `ZMod 649` inside `Finset.univ`!). -/
private def isGoodPrefKaaa6 (r m k : ℕ)
    (g : {u : Fin 18 // u.val % 6 < k} → ZMod (2 * r * m + 1)) : Prop :=
  (∀ h0 : (0 : Fin 18).val % 6 < k, g ⟨0, h0⟩ = 0) ∧
  Function.Injective g ∧
  ∀ u v u' v' : {u : Fin 18 // u.val % 6 < k},
    (graphKaaa 6).Adj u.1 v.1 → (graphKaaa 6).Adj u'.1 v'.1 →
    absDist r m (g u) (g v) = absDist r m (g u') (g v') → s(u.1, v.1) = s(u'.1, v'.1)

private noncomputable def goodPrefKaaa6 (r m k : ℕ) :
    Finset ({u : Fin 18 // u.val % 6 < k} → ZMod (2 * r * m + 1)) := by
  classical
  exact Finset.univ.filter (isGoodPrefKaaa6 r m k)

private lemma mem_goodPrefKaaa6 {r m k : ℕ}
    {g : {u : Fin 18 // u.val % 6 < k} → ZMod (2 * r * m + 1)} :
    g ∈ goodPrefKaaa6 r m k ↔ isGoodPrefKaaa6 r m k g := by
  classical simp [goodPrefKaaa6]

private lemma card_goodPrefKaaa6_one {r m : ℕ} (h3 : ¬ 3 ∣ (2 * r * m + 1)) :
    (goodPrefKaaa6 r m 1).card ≤ (2 * r * m + 1 - 1) * (2 * r * m + 1 - 5) := by
  classical
  have h0lt : (0 : Fin 18).val % 6 < 1 := by decide
  have h6lt : (6 : Fin 18).val % 6 < 1 := by decide
  have h12lt : (12 : Fin 18).val % 6 < 1 := by decide
  have hsub := card_block0_le (r := r) (m := m) h3
  refine le_trans ?_ hsub
  refine Finset.card_le_card_of_injOn (fun g => (g ⟨6, h6lt⟩, g ⟨12, h12lt⟩)) ?_ ?_
  · intro g hg
    rcases mem_goodPrefKaaa6.mp hg with ⟨h0, hinj, hdist⟩
    have hg0 : g ⟨0, h0lt⟩ = 0 := h0 h0lt
    have ha06 : (graphKaaa 6).Adj (0 : Fin 18) 6 := by decide
    have ha012 : (graphKaaa 6).Adj (0 : Fin 18) 12 := by decide
    have ha612 : (graphKaaa 6).Adj (6 : Fin 18) 12 := by decide
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact (by decide : (6 : Fin 18) ≠ 0) (congrArg Subtype.val (hinj (h.trans hg0.symm)))
    · intro h; exact (by decide : (12 : Fin 18) ≠ 0) (congrArg Subtype.val (hinj (h.trans hg0.symm)))
    · intro h; exact (by decide : (12 : Fin 18) ≠ 6) (congrArg Subtype.val (hinj h))
    · intro h; have hs := hdist ⟨0, h0lt⟩ ⟨6, h6lt⟩ ⟨0, h0lt⟩ ⟨12, h12lt⟩ ha06 ha012 (by simpa [hg0] using h)
      rcases Sym2.eq_iff.mp hs with ⟨_, e⟩ | ⟨e, _⟩ <;> (have := congrArg Fin.val e; dsimp at this; omega)
    · intro h; have hs := hdist ⟨0, h0lt⟩ ⟨6, h6lt⟩ ⟨6, h6lt⟩ ⟨12, h12lt⟩ ha06 ha612 (by simpa [hg0] using h)
      rcases Sym2.eq_iff.mp hs with ⟨e, _⟩ | ⟨e, _⟩ <;> (have := congrArg Fin.val e; dsimp at this; omega)
    · intro h; have hs := hdist ⟨0, h0lt⟩ ⟨12, h12lt⟩ ⟨6, h6lt⟩ ⟨12, h12lt⟩ ha012 ha612 (by simpa [hg0] using h)
      rcases Sym2.eq_iff.mp hs with ⟨e, _⟩ | ⟨e, _⟩ <;> (have := congrArg Fin.val e; dsimp at this; omega)
  · intro g1 h1 g2 h2 heq
    rcases Prod.mk.inj heq with ⟨e6, e12⟩
    funext ⟨u, hu⟩
    have hcase : u = 0 ∨ u = 6 ∨ u = 12 := by
      have := u.isLt; omega
    rcases hcase with rfl | rfl | rfl
    · exact ((mem_goodPrefKaaa6.mp h1).1 h0lt).trans ((mem_goodPrefKaaa6.mp h2).1 h0lt).symm
    · exact e6
    · exact e12

private lemma card_goodPrefKaaa6_step {r m : ℕ} (h3 : ¬ 3 ∣ (2 * r * m + 1))
    (k : ℕ) (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    (hNge0 : 3 * (6 * k * k + 1) + 4 * (2 * k) + 4 ≤ 2 * r * m + 1) :
    (goodPrefKaaa6 r m (k + 1)).card ≤
    (goodPrefKaaa6 r m k).card * N3Bound (2 * r * m + 1) (6 * k * k + 1) (2 * k) := by
  classical
  let N := 2 * r * m + 1
  have h2odd : ¬ 2 ∣ N := by intro ⟨q, hq⟩; dsimp [N] at hq; rw [mul_assoc] at hq; omega
  let restrict (g : {u : Fin 18 // u.val % 6 < k + 1} → ZMod N) :
      {u : Fin 18 // u.val % 6 < k} → ZMod N :=
    fun ⟨u, hu⟩ => g ⟨u, by omega⟩
  have hrest_mem : ∀ g ∈ goodPrefKaaa6 r m (k + 1), restrict g ∈ goodPrefKaaa6 r m k := by
    intro g hg
    rcases mem_goodPrefKaaa6.mp hg with ⟨h0, hinj, hdist⟩
    exact mem_goodPrefKaaa6.mpr ⟨
      fun h0' => h0 (by omega),
      fun ⟨u1, hu1⟩ ⟨u2, hu2⟩ heq => Subtype.ext (show u1 = u2 from congrArg Subtype.val (hinj (a₁ := ⟨u1, by omega⟩) (a₂ := ⟨u2, by omega⟩) heq)),
      fun ⟨u1, hu1⟩ ⟨v1, hv1⟩ ⟨u2, hu2⟩ ⟨v2, hv2⟩ a1 a2 hd =>
        hdist ⟨u1, by omega⟩ ⟨v1, by omega⟩ ⟨u2, by omega⟩ ⟨v2, by omega⟩ a1 a2 hd⟩
  have hfib : ∀ g ∈ goodPrefKaaa6 r m k,
      ((goodPrefKaaa6 r m (k + 1)).filter (fun g' => restrict g' = g)).card ≤
      N3Bound N (6 * k * k + 1) (2 * k) := by
    intro g hg
    rcases mem_goodPrefKaaa6.mp hg with ⟨h0, hinj, hdist⟩
    let Vk : Finset {u : Fin 18 // u.val % 6 < k} := Finset.univ
    let Eord := (Vk ×ˢ Vk).filter (fun p => (graphKaaa 6).Adj p.1.1 p.2.1)
    let F₀ : Finset (ZMod N) := insert 0 (Eord.image (fun p => g p.1 - g p.2))
    let By : Finset (ZMod N) := (Vk.filter (fun u => u.1.val / 6 ≠ 1)).image g
    let Bz : Finset (ZMod N) := (Vk.filter (fun u => u.1.val / 6 ≠ 0)).image g
    have h0F : (0 : ZMod N) ∈ F₀ := mem_insert_self 0 _
    have hFsym : ∀ u ∈ F₀, -u ∈ F₀ := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hmem
      · simp [h0F]
      · rcases mem_image.mp hmem with ⟨⟨a, b⟩, hab, rfl⟩
        apply mem_insert_of_mem
        refine mem_image.mpr ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, (mem_filter.mp hab).2.symm⟩, ?_⟩
        ring
    have hF_card : F₀.card = 6 * k * k + 1 := by
      have h0n : (0 : ZMod N) ∉ Eord.image (fun p => g p.1 - g p.2) := by
        rintro hm; rcases mem_image.mp hm with ⟨⟨a, b⟩, hab, he⟩
        exact (graphKaaa 6).ne_of_adj (mem_filter.mp hab).2 (congrArg Subtype.val (hinj (sub_eq_zero.mp he)))
      have hinj_d : Set.InjOn (fun p : _ × _ => g p.1 - g p.2) (Eord : Set _) := by
        rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 he
        have ha1 := (mem_filter.mp h1).2; have ha2 := (mem_filter.mp h2).2
        have hsym := hdist a1 b1 a2 b2 ha1 ha2 (by rw [absDist_eq_iff]; left; exact he)
        rcases Sym2.eq_iff.mp hsym with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)
        · exfalso
          have h2z : (2 : ZMod N) * (g a1 - g b1) = 0 := by
            have h1' : g b2 = g a1 := congrArg g (Subtype.ext e1.symm)
            have h2' : g a2 = g b1 := congrArg g (Subtype.ext e2.symm)
            linear_combination he + h2' - h1'
          have hz := ((ZMod.isUnit_iff_coprime 2 N).mpr (coprime_two_of_odd h2odd)).mul_right_eq_zero.mp h2z
          exact (graphKaaa 6).ne_of_adj ha1 (congrArg Subtype.val (hinj (sub_eq_zero.mp hz)))
      have hE_card : Eord.card = 6 * k * k := by
        let S : Finset (Fin 3 × Fin 3 × Fin k × Fin k) := Finset.univ.filter (fun q => q.1 ≠ q.2.1)
        have hbij : Eord.card = S.card := by
          refine Finset.card_bij (fun p _ =>
            (⟨p.1.1.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩,
             ⟨p.2.1.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩,
             ⟨p.1.1.val % 6, p.1.2⟩, ⟨p.2.1.val % 6, p.2.2⟩))
            (fun ⟨a, b⟩ hp => mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp hp).2 (congrArg Fin.val h)⟩)
            (fun ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h => by
              have d1 := congrArg (fun q => q.1.val) h
              have d2 := congrArg (fun q => q.2.1.val) h
              have m1 := congrArg (fun q => q.2.2.1.val) h
              have m2 := congrArg (fun q => q.2.2.2.val) h
              dsimp at d1 d2 m1 m2
              have ha1 := Nat.div_add_mod a1.1.val 6; have hb1 := Nat.div_add_mod b1.1.val 6
              have ha2 := Nat.div_add_mod a2.1.val 6; have hb2 := Nat.div_add_mod b2.1.val 6
              exact Prod.ext
                (Subtype.ext (Fin.ext (by rw [← ha1, ← ha2, d1, m1])))
                (Subtype.ext (Fin.ext (by rw [← hb1, ← hb2, d2, m2]))))
            (fun ⟨b1, b2, i1, i2⟩ hq => by
              have hne : b1 ≠ b2 := (mem_filter.mp hq).2
              let a : {u : Fin 18 // u.val % 6 < k} :=
                ⟨⟨b1.val * 6 + i1.val, by have := b1.isLt; have := i1.isLt; omega⟩, by dsimp; have := i1.isLt; omega⟩
              let b : {u : Fin 18 // u.val % 6 < k} :=
                ⟨⟨b2.val * 6 + i2.val, by have := b2.isLt; have := i2.isLt; omega⟩, by dsimp; have := i2.isLt; omega⟩
              have hd1 : a.1.val / 6 = b1.val := by dsimp [a]; have := i1.isLt; omega
              have hd2 : b.1.val / 6 = b2.val := by dsimp [b]; have := i2.isLt; omega
              have hm1 : a.1.val % 6 = i1.val := by dsimp [a]; have := i1.isLt; omega
              have hm2 : b.1.val % 6 = i2.val := by dsimp [b]; have := i2.isLt; omega
              exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
                fun h => hne (Fin.ext (by change a.1.val / 6 = b.1.val / 6 at h; omega))⟩,
                Prod.ext (Fin.ext hd1) (Prod.ext (Fin.ext hd2) (Prod.ext (Fin.ext hm1) (Fin.ext hm2)))⟩)
        rw [hbij]
        have : S = ((Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 ≠ p.2)) ×ˢ
            ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)))).image
            (fun q => (q.1.1, q.1.2, q.2.1, q.2.2)) := by ext ⟨b1, b2, i1, i2⟩; simp [S]
        rw [this, Finset.card_image_of_injective _ (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ h => by
          simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)]
        rw [Finset.card_product, Finset.card_product,
            show (Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 ≠ p.2)).card = 6 by decide]
        simp; ring
      rw [show F₀ = insert 0 (Eord.image (fun p => g p.1 - g p.2)) from rfl,
          Finset.card_insert_of_notMem h0n, Finset.card_image_of_injOn hinj_d, hE_card]
    have hcard_part : ∀ (p : ℕ), p < 3 → (Vk.filter (fun u => u.1.val / 6 ≠ p)).card = 2 * k := by
      intro p hp
      let Sp := Finset.univ.filter (fun q : Fin 3 × Fin k => q.1.val ≠ p)
      have hbij : (Vk.filter (fun u => u.1.val / 6 ≠ p)).card = Sp.card := by
        refine Finset.card_bij (fun u _ => (⟨u.1.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨u.1.val % 6, u.2⟩))
          (fun u hu => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩)
          (fun u1 _ u2 _ h => Subtype.ext (Fin.ext (by
            have d1 := congrArg (fun q => q.1.val) h; have m1 := congrArg (fun q => q.2.val) h
            dsimp at d1 m1
            have hu1 := Nat.div_add_mod u1.1.val 6; have hu2 := Nat.div_add_mod u2.1.val 6; omega)))
          (fun ⟨b, i⟩ hq => by
            let u : {u : Fin 18 // u.val % 6 < k} :=
              ⟨⟨b.val * 6 + i.val, by have := b.isLt; have := i.isLt; omega⟩, by dsimp; have := i.isLt; omega⟩
            have hne : b.val ≠ p := (mem_filter.mp hq).2
            exact ⟨u, mem_filter.mpr ⟨mem_univ _, by dsimp [u]; have := i.isLt; omega⟩,
              Prod.ext (Fin.ext (by dsimp [u]; have := i.isLt; omega)) (Fin.ext (by dsimp [u]; have := i.isLt; omega))⟩)
      rw [hbij]
      have : Sp = (Finset.univ.filter (fun b : Fin 3 => b.val ≠ p)) ×ˢ (Finset.univ : Finset (Fin k)) := by
        ext ⟨b, i⟩; simp [Sp]
      rw [this, Finset.card_product]
      have h3p : (Finset.univ.filter (fun b : Fin 3 => b.val ≠ p)).card = 2 := by
        have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      rw [h3p]; simp
    have hBy_card : By.card = 2 * k := by
      rw [Finset.card_image_of_injective _ hinj]; exact hcard_part 1 (by omega)
    have hBz_card : Bz.card = 2 * k := by
      rw [Finset.card_image_of_injective _ hinj]; exact hcard_part 0 (by omega)
    have h0lt : (0 : Fin 18).val % 6 < k := by dsimp; omega
    have h12lt : (12 : Fin 18).val % 6 < k := by dsimp; omega
    let a₁ : ZMod N := g ⟨0, h0lt⟩
    let c₁ : ZMod N := g ⟨12, h12lt⟩
    have hc₁y : c₁ ∈ By := mem_image.mpr ⟨⟨12, h12lt⟩, mem_filter.mpr ⟨mem_univ _, by change (12 : Fin 18).val / 6 ≠ 1; decide⟩, rfl⟩
    have ha₁y : a₁ ∈ By := mem_image.mpr ⟨⟨0, h0lt⟩, mem_filter.mpr ⟨mem_univ _, by change (0 : Fin 18).val / 6 ≠ 1; decide⟩, rfl⟩
    have hc₁z : c₁ ∈ Bz := mem_image.mpr ⟨⟨12, h12lt⟩, mem_filter.mpr ⟨mem_univ _, by change (12 : Fin 18).val / 6 ≠ 0; decide⟩, rfl⟩
    have hNge : 3 * F₀.card + 4 * By.card + 4 ≤ N := by
      rw [hF_card, hBy_card]; exact hNge0
    have htrip := card_valid_triple_le h3 F₀ h0F hFsym By Bz c₁ a₁ hc₁y ha₁y hc₁z (hBy_card.trans hBz_card.symm) hNge
    rw [hF_card, hBy_card] at htrip
    have hBk_lt : (⟨6 + k, by omega⟩ : Fin 18).val % 6 < k + 1 := by dsimp; omega
    have hAk_lt : (⟨k, by omega⟩ : Fin 18).val % 6 < k + 1 := by dsimp; omega
    have hCk_lt : (⟨12 + k, by omega⟩ : Fin 18).val % 6 < k + 1 := by dsimp; omega
    let vkB : {u : Fin 18 // u.val % 6 < k + 1} := ⟨⟨6 + k, by omega⟩, hBk_lt⟩
    let vkA : {u : Fin 18 // u.val % 6 < k + 1} := ⟨⟨k, by omega⟩, hAk_lt⟩
    let vkC : {u : Fin 18 // u.val % 6 < k + 1} := ⟨⟨12 + k, by omega⟩, hCk_lt⟩
    refine le_trans ?_ htrip
    refine Finset.card_le_card_of_injOn (fun g' => (g' vkB, g' vkA, g' vkC)) ?_ ?_
    · intro g' hg'
      rcases mem_filter.mp hg' with ⟨hgp, hrest⟩
      rcases mem_goodPrefKaaa6.mp hgp with ⟨_, hinj', hdist'⟩
      have hge : ∀ (u : {u : Fin 18 // u.val % 6 < k}), g' ⟨u.1, by omega⟩ = g u :=
        fun u => congrFun hrest u
      have hne_dist_tri : ∀ (w₁ w₂ : {u : Fin 18 // u.val % 6 < k + 1}) (u₁ u₂ : {u : Fin 18 // u.val % 6 < k + 1}),
          (graphKaaa 6).Adj w₁.1 w₂.1 → (graphKaaa 6).Adj u₁.1 u₂.1 → s(w₁.1, w₂.1) ≠ s(u₁.1, u₂.1) →
          absDist r m (g' w₁) (g' w₂) ≠ absDist r m (g' u₁) (g' u₂) :=
        fun w₁ w₂ u₁ u₂ a1 a2 hne hd => hne (hdist' w₁ w₂ u₁ u₂ a1 a2 hd)
      have haB : ∀ u ∈ Vk.filter (fun u => u.1.val / 6 ≠ 1), (graphKaaa 6).Adj vkB.1 u.1 :=
        fun u hu => by change (6 + k) / 6 ≠ u.1.val / 6; have := (mem_filter.mp hu).2; omega
      have haA : ∀ u ∈ Vk.filter (fun u => u.1.val / 6 ≠ 0), (graphKaaa 6).Adj vkA.1 u.1 :=
        fun u hu => by change k / 6 ≠ u.1.val / 6; have := (mem_filter.mp hu).2; omega
      have hba_notF : ∀ (w : {u : Fin 18 // u.val % 6 < k + 1}), w.1.val % 6 = k →
          ∀ u : {u : Fin 18 // u.val % 6 < k}, (graphKaaa 6).Adj w.1 u.1 → g' w - g u ∉ F₀ := by
        intro w hwk u hadj hm
        rcases mem_insert.mp hm with hz | hmem
        · exact (graphKaaa 6).ne_of_adj hadj (congrArg Subtype.val (hinj' (a₁ := w) (a₂ := ⟨u.1, by omega⟩) (by rw [hge u]; exact sub_eq_zero.mp hz)))
        · rcases mem_image.mp hmem with ⟨⟨a, b⟩, hab, he⟩
          have hdeq : absDist r m (g' w) (g' ⟨u.1, by omega⟩) = absDist r m (g' ⟨a.1, by omega⟩) (g' ⟨b.1, by omega⟩) := by
            rw [hge u, hge a, hge b, absDist_eq_iff]; left; exact he.symm
          have hsym := hdist' w ⟨u.1, by omega⟩ ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hadj (mem_filter.mp hab).2 hdeq
          have ha2 := a.2; have hb2 := b.2
          rcases Sym2.eq_iff.mp hsym with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
            (have := congrArg (fun x : Fin 18 => x.val % 6) e1; dsimp at this; omega)
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro b hb; rcases mem_image.mp hb with ⟨u, hu, rfl⟩
        exact hba_notF vkB (by dsimp [vkB]; omega) u (haB u hu)
      · intro b1 hb1 b2 hb2 hne
        rcases mem_image.mp hb1 with ⟨u1, hu1, rfl⟩; rcases mem_image.mp hb2 with ⟨u2, hu2, rfl⟩
        rw [← hge u1, ← hge u2]
        exact hne_dist_tri vkB ⟨u1.1, by omega⟩ vkB ⟨u2.1, by omega⟩ (haB u1 hu1) (haB u2 hu2)
          (fun hs => by rcases Sym2.eq_iff.mp hs with ⟨_, e⟩ | ⟨e, _⟩
                        · exact hne (congrArg g (Subtype.ext e))
                        · exact (graphKaaa 6).ne_of_adj (haB u2 hu2) e)
      · intro h; rw [show a₁ = g' ⟨0, by omega⟩ from (hge ⟨0, h0lt⟩).symm] at h
        have := congrArg (fun x : Fin 18 => x.val % 6) (congrArg Subtype.val (hinj' h)); dsimp [vkA] at this; omega
      · intro h; rcases mem_image.mp h with ⟨u, _, he⟩; rw [← hge u] at he
        have h1 := congrArg (fun x : Fin 18 => x.val % 6) (congrArg Subtype.val (hinj' he)); have h2 := u.2; dsimp only [vkA] at h1; omega
      · intro h; rcases mem_image.mp h with ⟨u, _, he⟩; rw [← hge u] at he
        have h1 := congrArg (fun x : Fin 18 => x.val % 6) (congrArg Subtype.val (hinj' he)); have h2 := u.2; dsimp only [vkB] at h1; omega
      · intro b hb; rcases mem_image.mp hb with ⟨u, hu, rfl⟩
        exact hba_notF vkA (by dsimp [vkA]; omega) u (haA u hu)
      · exact fun hm => by
          rcases mem_insert.mp hm with hz | hmem
          · have he := congrArg (fun x : Fin 18 => x.val / 6) (congrArg Subtype.val (hinj' (sub_eq_zero.mp hz)))
            dsimp only [vkA, vkB] at he; omega
          · rcases mem_image.mp hmem with ⟨⟨a, b⟩, hab, he⟩
            have hsym := hdist' vkA vkB ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
              (by change k / 6 ≠ (6 + k) / 6; omega) (mem_filter.mp hab).2
              (by rw [hge a, hge b, absDist_eq_iff]; left; exact he.symm)
            have ha2 := a.2; have hb2 := b.2
            rcases Sym2.eq_iff.mp hsym with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
              (have := congrArg (fun x : Fin 18 => x.val % 6) e1; dsimp [vkA] at this; omega)
      · intro b hb he; rcases mem_image.mp hb with ⟨u, hu, rfl⟩
        have hsym := hdist' vkA ⟨12, by omega⟩ vkB ⟨u.1, by omega⟩ (by change k / 6 ≠ 12 / 6; omega) (haB u hu)
          (by rw [hge ⟨12, h12lt⟩, hge u, absDist_eq_iff]; right; dsimp only [c₁] at he; linear_combination he)
        rcases Sym2.eq_iff.mp hsym with ⟨e1, _⟩ | ⟨e1, _⟩
        · have h1 := congrArg (fun x : Fin 18 => x.val / 6) e1; dsimp [vkA, vkB] at h1; omega
        · have h2 := congrArg (fun x : Fin 18 => x.val % 6) e1; have hu2 := u.2; dsimp [vkA] at h2; omega
      · intro b hb he; rcases mem_image.mp hb with ⟨u, hu, rfl⟩
        have hsym := hdist' vkA vkB vkB ⟨u.1, by omega⟩ (by change k / 6 ≠ (6 + k) / 6; omega) (haB u hu)
          (by rw [hge u, absDist_eq_iff]; left; linear_combination he)
        rcases Sym2.eq_iff.mp hsym with ⟨e1, _⟩ | ⟨e1, _⟩
        · have h1 := congrArg (fun x : Fin 18 => x.val / 6) e1; dsimp [vkA, vkB] at h1; omega
        · have h2 := congrArg (fun x : Fin 18 => x.val % 6) e1; have hu2 := u.2; dsimp [vkA] at h2; omega
      · exact hba_notF vkC (by dsimp [vkC]; omega) ⟨0, h0lt⟩ (by change (12 + k) / 6 ≠ 0 / 6; omega)
      · exact fun hm => by
          rcases mem_insert.mp hm with hz | hmem
          · have he := congrArg (fun x : Fin 18 => x.val / 6) (congrArg Subtype.val (hinj' (sub_eq_zero.mp hz)))
            dsimp only [vkC, vkB] at he; omega
          · rcases mem_image.mp hmem with ⟨⟨a, b⟩, hab, he⟩
            have hsym := hdist' vkC vkB ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
              (by change (12 + k) / 6 ≠ (6 + k) / 6; omega) (mem_filter.mp hab).2
              (by rw [hge a, hge b, absDist_eq_iff]; left; exact he.symm)
            have ha2 := a.2; have hb2 := b.2
            rcases Sym2.eq_iff.mp hsym with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
              (have := congrArg (fun x : Fin 18 => x.val % 6) e1; dsimp [vkC] at this; omega)
      · exact fun hm => by
          rcases mem_insert.mp hm with hz | hmem
          · have he := congrArg (fun x : Fin 18 => x.val / 6) (congrArg Subtype.val (hinj' (sub_eq_zero.mp hz)))
            dsimp only [vkC, vkA] at he; omega
          · rcases mem_image.mp hmem with ⟨⟨a, b⟩, hab, he⟩
            have hsym := hdist' vkC vkA ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
              (by change (12 + k) / 6 ≠ k / 6; omega) (mem_filter.mp hab).2
              (by rw [hge a, hge b, absDist_eq_iff]; left; exact he.symm)
            have ha2 := a.2; have hb2 := b.2
            rcases Sym2.eq_iff.mp hsym with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
              (have := congrArg (fun x : Fin 18 => x.val % 6) e1; dsimp [vkC] at this; omega)
      · intro b hb he; rcases mem_image.mp hb with ⟨u, hu, rfl⟩
        have hsym := hdist' vkC ⟨0, by omega⟩ vkB ⟨u.1, by omega⟩ (by change (12 + k) / 6 ≠ 0 / 6; omega) (haB u hu)
          (by rw [hge ⟨0, h0lt⟩, hge u, absDist_eq_iff]; right; dsimp only [a₁] at he; linear_combination he)
        rcases Sym2.eq_iff.mp hsym with ⟨e1, _⟩ | ⟨e1, _⟩
        · have h1 := congrArg (fun x : Fin 18 => x.val / 6) e1; dsimp [vkC, vkB] at h1; omega
        · have h2 := congrArg (fun x : Fin 18 => x.val % 6) e1; have hu2 := u.2; dsimp [vkC] at h2; omega
      · intro b hb he; rcases mem_image.mp hb with ⟨u, hu, rfl⟩
        have hsym := hdist' vkC ⟨0, by omega⟩ vkA ⟨u.1, by omega⟩ (by change (12 + k) / 6 ≠ 0 / 6; omega) (haA u hu)
          (by rw [hge ⟨0, h0lt⟩, hge u, absDist_eq_iff]; right; dsimp only [a₁] at he; linear_combination he)
        rcases Sym2.eq_iff.mp hsym with ⟨e1, _⟩ | ⟨e1, _⟩
        · have h1 := congrArg (fun x : Fin 18 => x.val / 6) e1; dsimp [vkC, vkA] at h1; omega
        · have h2 := congrArg (fun x : Fin 18 => x.val % 6) e1; have hu2 := u.2; dsimp [vkC] at h2; omega
      · intro b hb he; rcases mem_image.mp hb with ⟨u, hu, rfl⟩
        have hsym := hdist' vkC vkB vkB ⟨u.1, by omega⟩ (by change (12 + k) / 6 ≠ (6 + k) / 6; omega) (haB u hu)
          (by rw [hge u, absDist_eq_iff]; left; linear_combination he)
        rcases Sym2.eq_iff.mp hsym with ⟨e1, _⟩ | ⟨e1, _⟩
        · have h1 := congrArg (fun x : Fin 18 => x.val / 6) e1; dsimp [vkC, vkB] at h1; omega
        · have h2 := congrArg (fun x : Fin 18 => x.val % 6) e1; have hu2 := u.2; dsimp [vkC] at h2; omega
      · intro b hb he; rcases mem_image.mp hb with ⟨u, hu, rfl⟩
        have hsym := hdist' vkC vkA vkA ⟨u.1, by omega⟩ (by change (12 + k) / 6 ≠ k / 6; omega) (haA u hu)
          (by rw [hge u, absDist_eq_iff]; left; linear_combination he)
        rcases Sym2.eq_iff.mp hsym with ⟨e1, _⟩ | ⟨e1, _⟩
        · have h1 := congrArg (fun x : Fin 18 => x.val / 6) e1; dsimp [vkC, vkA] at h1; omega
        · have h2 := congrArg (fun x : Fin 18 => x.val % 6) e1; have hu2 := u.2; dsimp [vkC] at h2; omega
      · intro he
        have hsym := hdist' vkC ⟨0, by omega⟩ vkB vkA (by change (12 + k) / 6 ≠ 0 / 6; omega)
          (by change (6 + k) / 6 ≠ k / 6; omega) (by rw [hge ⟨0, h0lt⟩, absDist_eq_iff]; left; linear_combination he)
        rcases Sym2.eq_iff.mp hsym with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
          (have := congrArg (fun x : Fin 18 => x.val / 6) e1; dsimp [vkC, vkB, vkA] at this; omega)
      · intro he
        have hsym := hdist' vkC ⟨0, by omega⟩ vkA vkB (by change (12 + k) / 6 ≠ 0 / 6; omega)
          (by change k / 6 ≠ (6 + k) / 6; omega) (by rw [hge ⟨0, h0lt⟩, absDist_eq_iff]; left; linear_combination he)
        rcases Sym2.eq_iff.mp hsym with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
          (have := congrArg (fun x : Fin 18 => x.val / 6) e1; dsimp [vkC, vkA, vkB] at this; omega)
      · intro he
        have hsym := hdist' vkC vkB vkB vkA (by change (12 + k) / 6 ≠ (6 + k) / 6; omega)
          (by change (6 + k) / 6 ≠ k / 6; omega) (by rw [absDist_eq_iff]; left; linear_combination he)
        rcases Sym2.eq_iff.mp hsym with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
          (have := congrArg (fun x : Fin 18 => x.val / 6) e1; dsimp [vkC, vkB, vkA] at this; omega)
      · intro he
        have hsym := hdist' vkC vkA vkA vkB (by change (12 + k) / 6 ≠ k / 6; omega)
          (by change k / 6 ≠ (6 + k) / 6; omega) (by rw [absDist_eq_iff]; left; linear_combination he)
        rcases Sym2.eq_iff.mp hsym with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
          (have := congrArg (fun x : Fin 18 => x.val / 6) e1; dsimp [vkC, vkA, vkB] at this; omega)
    · intro g1 h1 g2 h2 heq
      rcases Prod.mk.inj heq with ⟨eB, eAC⟩
      rcases Prod.mk.inj eAC with ⟨eA, eC⟩
      have hr : restrict g1 = restrict g2 := (mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm
      funext ⟨u, hu⟩
      by_cases hlt : u.val % 6 < k
      · exact congrFun hr ⟨u, hlt⟩
      · have hek : u.val % 6 = k := by omega
        have hdiv : u.val / 6 = 0 ∨ u.val / 6 = 1 ∨ u.val / 6 = 2 := by have := u.isLt; omega
        rcases hdiv with hd | hd | hd
        · have : (⟨u, hu⟩ : {u : Fin 18 // u.val % 6 < k + 1}) = vkA := Subtype.ext (Fin.ext (by dsimp [vkA]; omega))
          rw [this]; exact eA
        · have : (⟨u, hu⟩ : {u : Fin 18 // u.val % 6 < k + 1}) = vkB := Subtype.ext (Fin.ext (by dsimp [vkB]; omega))
          rw [this]; exact eB
        · have : (⟨u, hu⟩ : {u : Fin 18 // u.val % 6 < k + 1}) = vkC := Subtype.ext (Fin.ext (by dsimp [vkC]; omega))
          rw [this]; exact eC
  have hpart : (goodPrefKaaa6 r m (k + 1)).card =
      ∑ g ∈ goodPrefKaaa6 r m k, ((goodPrefKaaa6 r m (k + 1)).filter (fun g' => restrict g' = g)).card := by
    have hdisj : ((goodPrefKaaa6 r m k) : Set _).PairwiseDisjoint
        (fun g => (goodPrefKaaa6 r m (k + 1)).filter (fun g' => restrict g' = g)) := by
      intro g1 _ g2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro g' h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext g'; simp only [mem_biUnion, mem_filter]
    exact ⟨fun h => ⟨restrict g', hrest_mem g' h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  rw [hpart]
  calc ∑ g ∈ goodPrefKaaa6 r m k, _
      ≤ ∑ _g ∈ goodPrefKaaa6 r m k, N3Bound N (6 * k * k + 1) (2 * k) := Finset.sum_le_sum hfib
    _ = (goodPrefKaaa6 r m k).card * N3Bound N (6 * k * k + 1) (2 * k) := by simp

private lemma card_Idist0_Kaaa6_le {r m : ℕ} (h3 : ¬ 3 ∣ (2 * r * m + 1))
    (hNge : 497 ≤ 2 * r * m + 1) :
    let N := 2 * r * m + 1
    (Idist0 (r := r) (m := m) (graphKaaa 6) 0).card ≤
    (N - 1) * (N - 5)
      * N3Bound N 7 2
      * N3Bound N 25 4
      * N3Bound N 55 6
      * N3Bound N 97 8
      * N3Bound N 151 10 := by
  classical
  intro N
  have h6 : (Idist0 (r := r) (m := m) (graphKaaa 6) 0).card ≤ (goodPrefKaaa6 r m 6).card := by
    refine Finset.card_le_card_of_injOn (fun f => fun u => f u.1)
      (fun f hf => by
        rcases (mem_filter.mp hf).2 with ⟨h0, hinj, hdist⟩
        exact mem_goodPrefKaaa6.mpr ⟨fun _ => h0,
          fun a b h => Subtype.ext (hinj h),
          fun a b c d h1 h2 hd => hdist a.1 b.1 c.1 d.1 h1 h2 hd⟩)
      (fun f1 _ f2 _ heq => funext fun u => congrFun heq ⟨u, by omega⟩)
  have s1 := card_goodPrefKaaa6_one (r := r) (m := m) h3
  have s2 := card_goodPrefKaaa6_step (r := r) (m := m) h3 1 (by decide) (by decide) (by omega)
  have s3 := card_goodPrefKaaa6_step (r := r) (m := m) h3 2 (by decide) (by decide) (by omega)
  have s4 := card_goodPrefKaaa6_step (r := r) (m := m) h3 3 (by decide) (by decide) (by omega)
  have s5 := card_goodPrefKaaa6_step (r := r) (m := m) h3 4 (by decide) (by decide) (by change 327 ≤ 2 * r * m + 1; omega)
  have s6 := card_goodPrefKaaa6_step (r := r) (m := m) h3 5 (by decide) (by decide) (by change 497 ≤ 2 * r * m + 1; omega)
  norm_num at s2 s3 s4 s5 s6
  calc (Idist0 (r := r) (m := m) (graphKaaa 6) 0).card
      ≤ (goodPrefKaaa6 r m 6).card := h6
    _ ≤ (goodPrefKaaa6 r m 5).card * N3Bound N 151 10 := s6
    _ ≤ ((goodPrefKaaa6 r m 4).card * N3Bound N 97 8) * N3Bound N 151 10 := Nat.mul_le_mul_right _ s5
    _ ≤ (((goodPrefKaaa6 r m 3).card * N3Bound N 55 6) * N3Bound N 97 8) * N3Bound N 151 10 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s4)
    _ ≤ ((((goodPrefKaaa6 r m 2).card * N3Bound N 25 4) * N3Bound N 55 6) * N3Bound N 97 8) * N3Bound N 151 10 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s3))
    _ ≤ (((((goodPrefKaaa6 r m 1).card * N3Bound N 7 2) * N3Bound N 25 4) * N3Bound N 55 6) * N3Bound N 97 8) * N3Bound N 151 10 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s2)))
    _ ≤ (N - 1) * (N - 5) * N3Bound N 7 2 * N3Bound N 25 4 * N3Bound N 55 6 * N3Bound N 97 8 * N3Bound N 151 10 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s1))))

/-- **Exact `Idist0` Upper Bound for `K_{6,6,6}` at `N = 649`!** -/
theorem card_Idist0_K666_le :
    (Idist0 (r := 3) (m := 108) (graphKaaa 6) 0).card ≤
    (649 - 1) * (649 - 5)
      * N3Bound 649 7 2
      * N3Bound 649 25 4
      * N3Bound 649 55 6
      * N3Bound 649 97 8
      * N3Bound 649 151 10 :=
  card_Idist0_Kaaa6_le (r := 3) (m := 108) (by decide) (by decide)

/-- **MAIN RESULT 1**: Existence of a balanced 108-coloring of `K_649` with NO rainbow `K_{6,6,6}`! -/
theorem exists_rainbow_free_K666_N649 :
    ∃ c : BalancedColoring 649 108 6, ¬ HasRainbow c (graphKaaa 6) := by
  rcases exists_autKaaa6 with ⟨AutSet, hAutCard, hAutAdj⟩
  have hcardE : (graphKaaa 6).edgeFinset.card = 108 := by decide +kernel
  have hΔ : ∃ v : Fin 18, 2 ≤ ((graphKaaa 6).neighborFinset v).card :=
    ⟨0, by decide +kernel⟩
  have hbound : (Idist0 (r := 3) (m := 108) (graphKaaa 6) 0).card * 3 ^ 108 <
      2 * AutSet.card * Nat.choose (3 * 108) 108 := by
    rw [hAutCard]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ card_Idist0_K666_le) arith_K666_N649
  exact exists_rainbow_free_cyclic_of_bound (r := 3) (m := 108)
    (by decide) (by decide) (graphKaaa 6) 0 hcardE hΔ AutSet hAutAdj hbound

/-- **MAIN RESULT 2 (Open Problem #3 Resolution!)**:
`K_{6,6,6}` does NOT have the balanced rainbow property (`K_{649^k}` via 2-bootstrap percolation)! -/
theorem not_hasBalancedRainbowProperty_K666 :
    ¬ HasBalancedRainbowProperty (graphKaaa 6) := by
  rcases exists_rainbow_free_K666_N649 with ⟨c₀, hno₀⟩
  have hcardE : (graphKaaa 6).edgeFinset.card = 108 := by decide +kernel
  have heq_m : (graphKaaa 6).edgeFinset.card * 6 + 1 = 649 := by rw [hcardE]
  exact not_hasBalancedRainbowProperty_of_base (graphKaaa 6)
    (isTwoPercolating_Kaaa (by decide : 2 ≤ 6))
    (by omega) (by decide : 1 ≤ 6) (by rwa [hcardE]) hno₀

/-- **MAIN RESULT 3**: Google DeepMind `formal-conjectures` (`811.lean`) direct disproof of `K_{6,6,6}`! -/
def FCIsRainbow {α V K : Type*} {H : SimpleGraph α} {G : SimpleGraph V}
    (f : H →g G) (C : G.EdgeLabeling K) : Prop :=
  Function.Injective (EdgeLabeling.pullback C f)

def FCIsBalanced {n m : ℕ} (C : TopEdgeLabeling (Fin n) (Fin m)) : Prop :=
  ∀ (i : Fin m) (v : Fin n), ((C.labelGraph i).neighborSet v).ncard = (n - 1) / m

def FCHasRainbowProperty {α : Type*} [Fintype α] (H : SimpleGraph α) : Prop :=
  ∀ᶠ n in Filter.atTop, n ≡ 1 [MOD H.edgeSet.ncard] →
    ∀ C : TopEdgeLabeling (Fin n) (Fin H.edgeSet.ncard), FCIsBalanced C →
      ∃ f : H.Copy ⊤, FCIsRainbow f.toHom C

theorem not_fcHasRainbowProperty_K666 :
    ¬ FCHasRainbowProperty (graphKaaa 6) := by
  intro hfc
  apply not_hasBalancedRainbowProperty_K666
  have hcardE : (graphKaaa 6).edgeFinset.card = 108 := by decide +kernel
  have heq_m : (graphKaaa 6).edgeSet.ncard = (graphKaaa 6).edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1
  rw [FCHasRainbowProperty, Filter.eventually_atTop] at hfc
  rcases hfc with ⟨N, hN⟩
  refine ⟨N, fun t ht c => ?_⟩
  let n := (graphKaaa 6).edgeFinset.card * t + 1
  have hn_ge : N ≤ n := by dsimp only [n]; rw [hcardE]; omega
  have hmod : n ≡ 1 [MOD (graphKaaa 6).edgeSet.ncard] := by
    rw [heq_m, Nat.ModEq]; simp [n]
  let C : TopEdgeLabeling (Fin n) (Fin (graphKaaa 6).edgeSet.ncard) :=
    fun e => Fin.cast heq_m.symm (EdgeLabeling.mk (fun u v _ => c.color u v) (fun u v _ => c.symm v u) e)
  have hbal : FCIsBalanced C := by
    intro i v
    have hdiv : (n - 1) / (graphKaaa 6).edgeSet.ncard = t := by
      rw [heq_m, hcardE]; change (108 * t + 1 - 1) / 108 = t; omega
    rw [hdiv, Set.ncard_eq_toFinset_card']
    have hset : ((C.labelGraph i).neighborSet v).toFinset =
        Finset.univ.filter (fun w : Fin n => w ≠ v ∧ c.color v w = Fin.cast heq_m i) := by
      ext w; simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj,
        mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hvw, hc⟩
        refine ⟨hvw.symm, ?_⟩
        rw [EdgeLabeling.get_eq] at hc; dsimp only [C] at hc
        have := congrArg (Fin.cast heq_m) hc
        rw [Fin.cast_cast, Fin.cast_eq_self] at this
        have hg : EdgeLabeling.mk (G := (⊤ : SimpleGraph (Fin n))) (fun u v _ => c.color u v) (fun u v _ => c.symm v u) ⟨s(v, w), hvw⟩ = c.color v w :=
          EdgeLabeling.get_mk (G := (⊤ : SimpleGraph (Fin n))) _ _ v w hvw
        exact hg.symm.trans this
      · rintro ⟨hwv, hc⟩
        refine ⟨hwv.symm, ?_⟩
        rw [EdgeLabeling.get_eq]; dsimp only [C]
        have hg : EdgeLabeling.mk (G := (⊤ : SimpleGraph (Fin n))) (fun u v _ => c.color u v) (fun u v _ => c.symm v u) ⟨s(v, w), hwv.symm⟩ = c.color v w :=
          EdgeLabeling.get_mk (G := (⊤ : SimpleGraph (Fin n))) _ _ v w hwv.symm
        rw [hg, hc]; simp
    rw [hset]; exact c.deg_eq v (Fin.cast heq_m i)
  rcases hN n hn_ge hmod C hbal with ⟨cp, hcp⟩
  refine ⟨⟨cp, cp.injective⟩, fun u1 v1 u2 v2 h1 h2 hc => ?_⟩
  have heq : EdgeLabeling.pullback C cp.toHom ⟨s(u1, v1), h1⟩ =
      EdgeLabeling.pullback C cp.toHom ⟨s(u2, v2), h2⟩ := by
    rw [EdgeLabeling.pullback_apply, EdgeLabeling.pullback_apply]; dsimp only [C]
    have hg1 : EdgeLabeling.mk (fun u v _ => c.color u v) (fun u v _ => c.symm v u)
        (cp.toHom.mapEdgeSet ⟨s(u1, v1), h1⟩) = c.color (cp u1) (cp v1) :=
      EdgeLabeling.get_mk _ _ (cp u1) (cp v1) (cp.injective.ne ((graphKaaa 6).ne_of_adj h1))
    have hg2 : EdgeLabeling.mk (fun u v _ => c.color u v) (fun u v _ => c.symm v u)
        (cp.toHom.mapEdgeSet ⟨s(u2, v2), h2⟩) = c.color (cp u2) (cp v2) :=
      EdgeLabeling.get_mk _ _ (cp u2) (cp v2) (cp.injective.ne ((graphKaaa 6).ne_of_adj h2))
    rw [hg1, hg2]; exact congrArg (Fin.cast heq_m.symm) hc
  exact congrArg Subtype.val (hcp heq)

/-- **MAIN RESULT 4 (`K_{10}` Single-Step Cyclic Sharpening!)**:
Existence of a balanced 45-coloring of `K_271` with NO rainbow `K_{10}` (pure 1-neighbor bound,
ratio `= 0.7682 < 1`, improving `erdos811.tex` Thm 1.6(iii) from `K_{11}` to `K_{10}`). -/
private def isGoodPrefKn (r m k : ℕ) (g : Fin k → ZMod (2 * r * m + 1)) : Prop :=
  (∀ h0 : 0 < k, g ⟨0, h0⟩ = 0) ∧
  Function.Injective g ∧
  ∀ u v u' v' : Fin k, u ≠ v → u' ≠ v' →
    absDist r m (g u) (g v) = absDist r m (g u') (g v') → s(u, v) = s(u', v')

private noncomputable def goodPrefKn (r m k : ℕ) :
    Finset (Fin k → ZMod (2 * r * m + 1)) := by
  classical
  exact Finset.univ.filter (isGoodPrefKn r m k)

private lemma mem_goodPrefKn {r m k : ℕ} {g : Fin k → ZMod (2 * r * m + 1)} :
    g ∈ goodPrefKn r m k ↔ isGoodPrefKn r m k g := by
  classical simp [goodPrefKn]

private lemma card_goodPrefKn_step {r m : ℕ} (k : ℕ) (hk1 : 1 ≤ k) :
    (goodPrefKn r m (k + 1)).card ≤
    (goodPrefKn r m k).card * (2 * r * m + 1 - (k * (k - 1) + 1)) := by
  classical
  let N := 2 * r * m + 1
  have h2odd : ¬ 2 ∣ N := by intro ⟨q, hq⟩; dsimp [N] at hq; rw [mul_assoc] at hq; omega
  let restrict (g : Fin (k + 1) → ZMod N) : Fin k → ZMod N := fun i => g i.castSucc
  have hrest_mem : ∀ g ∈ goodPrefKn r m (k + 1), restrict g ∈ goodPrefKn r m k := by
    intro g hg
    rcases mem_goodPrefKn.mp hg with ⟨h0, hinj, hdist⟩
    exact mem_goodPrefKn.mpr ⟨
      fun h0' => h0 (by omega),
      fun a b h => Fin.castSucc_injective _ (hinj h),
      fun a b c d h1 h2 hd => by
        have hs := hdist a.castSucc b.castSucc c.castSucc d.castSucc
          (fun e => h1 (Fin.castSucc_injective _ e)) (fun e => h2 (Fin.castSucc_injective _ e)) hd
        rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.castSucc_injective _ e1, Fin.castSucc_injective _ e2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.castSucc_injective _ e1, Fin.castSucc_injective _ e2⟩)⟩
  have hfib : ∀ g ∈ goodPrefKn r m k,
      ((goodPrefKn r m (k + 1)).filter (fun g' => restrict g' = g)).card ≤ N - (k * (k - 1) + 1) := by
    intro g hg
    rcases mem_goodPrefKn.mp hg with ⟨h0, hinj, hdist⟩
    let Eord := (Finset.univ ×ˢ Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 ≠ p.2)
    let F₀ : Finset (ZMod N) := insert 0 (Eord.image (fun p => g p.1 - g p.2))
    have h0n : (0 : ZMod N) ∉ Eord.image (fun p => g p.1 - g p.2) := by
      rintro hm; rcases mem_image.mp hm with ⟨⟨a, b⟩, hab, he⟩
      exact (mem_filter.mp hab).2 (hinj (sub_eq_zero.mp he))
    have hinj_d : Set.InjOn (fun p : Fin k × Fin k => g p.1 - g p.2) (Eord : Set _) := by
      rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 he
      have ha1 := (mem_filter.mp h1).2; have ha2 := (mem_filter.mp h2).2
      have hsym := hdist a1 b1 a2 b2 ha1 ha2 (by rw [absDist_eq_iff]; left; exact he)
      rcases Sym2.eq_iff.mp hsym with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Prod.ext e1 e2
      · exfalso
        have h2z : (2 : ZMod N) * (g a1 - g b1) = 0 := by linear_combination he + congrArg g e2.symm - congrArg g e1.symm
        have hz := ((ZMod.isUnit_iff_coprime 2 N).mpr (coprime_two_of_odd h2odd)).mul_right_eq_zero.mp h2z
        exact ha1 (hinj (sub_eq_zero.mp hz))
    have hE_card : Eord.card = k * (k - 1) := by
      have heq : Eord = Finset.univ.biUnion (fun a : Fin k => (Finset.univ.erase a).image (fun b => (a, b))) := by
        ext ⟨a, b⟩; simp [Eord, ne_comm]
      rw [heq, Finset.card_biUnion]
      · simp [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_erase_of_mem]
      · intro a1 _ a2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
        rcases mem_image.mp h1 with ⟨_, _, e1⟩; rcases mem_image.mp h2 with ⟨_, _, e2⟩
        exact hne (Prod.mk.inj (e1.trans e2.symm)).1
    have hF_card : F₀.card = k * (k - 1) + 1 := by
      rw [Finset.card_insert_of_notMem h0n, Finset.card_image_of_injOn hinj_d, hE_card]
    calc ((goodPrefKn r m (k + 1)).filter (fun g' => restrict g' = g)).card
        ≤ (Finset.univ \ F₀).card := by
            refine Finset.card_le_card_of_injOn (fun g' => g' (Fin.last k)) ?_ ?_
            · intro g' hg'
              rcases mem_filter.mp hg' with ⟨hgp, hrest⟩
              rcases mem_goodPrefKn.mp hgp with ⟨h0', hinj', hdist'⟩
              have hge : ∀ i : Fin k, g' i.castSucc = g i := fun i => congrFun hrest i
              refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
              intro hm; rcases mem_insert.mp hm with hz | hmem
              · have : g' (Fin.last k) = g' ⟨0, by omega⟩ := by dsimp only at hz; rw [hz, h0' (by omega)]
                exact absurd (congrArg Fin.val (hinj' this)) (by dsimp; omega)
              · rcases mem_image.mp hmem with ⟨⟨a, b⟩, hab, he⟩
                have hdeq : absDist r m (g' (Fin.last k)) (g' ⟨0, by omega⟩) =
                    absDist r m (g' a.castSucc) (g' b.castSucc) := by
                  rw [h0' (by omega), hge a, hge b, absDist_eq_iff]; left; dsimp only at he; rw [sub_zero]; exact he.symm
                have hsym := hdist' (Fin.last k) ⟨0, by omega⟩ a.castSucc b.castSucc
                  (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
                  (fun e => (mem_filter.mp hab).2 (Fin.castSucc_injective _ e)) hdeq
                rcases Sym2.eq_iff.mp hsym with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
                  (have := congrArg Fin.val e1; dsimp at this; omega)
            · intro g1 h1 g2 h2 heq
              have hr : restrict g1 = restrict g2 := (mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm
              funext i
              cases i using Fin.lastCases with
              | last => exact heq
              | cast j => exact congrFun hr j
      _ = N - (k * (k - 1) + 1) := by
            rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, ZMod.card, hF_card]
  have hpart : (goodPrefKn r m (k + 1)).card =
      ∑ g ∈ goodPrefKn r m k, ((goodPrefKn r m (k + 1)).filter (fun g' => restrict g' = g)).card := by
    have hdisj : ((goodPrefKn r m k) : Set _).PairwiseDisjoint
        (fun g => (goodPrefKn r m (k + 1)).filter (fun g' => restrict g' = g)) := by
      intro g1 _ g2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro g' h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext g'; simp only [mem_biUnion, mem_filter]
    exact ⟨fun h => ⟨restrict g', hrest_mem g' h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  rw [hpart]
  calc ∑ g ∈ goodPrefKn r m k, _
      ≤ ∑ _g ∈ goodPrefKn r m k, (N - (k * (k - 1) + 1)) := Finset.sum_le_sum hfib
    _ = (goodPrefKn r m k).card * (N - (k * (k - 1) + 1)) := by simp

private lemma card_Idist0_K10_le {r m : ℕ} :
    let N := 2 * r * m + 1
    (Idist0 (r := r) (m := m) (⊤ : SimpleGraph (Fin 10)) 0).card ≤
      (N - 1) * (N - 3) * (N - 7) * (N - 13) * (N - 21)
      * (N - 31) * (N - 43) * (N - 57) * (N - 73) := by
  classical
  intro N
  have h1 : (goodPrefKn r m 1).card ≤ 1 := by
    calc (goodPrefKn r m 1).card ≤ ({(fun _ : Fin 1 => (0 : ZMod N))} : Finset _).card :=
          Finset.card_le_card fun g hg => mem_singleton.mpr (funext fun i => by
            have h0 : g ⟨0, by decide⟩ = 0 := (mem_goodPrefKn.mp hg).1 (by decide)
            have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
            rw [hi]; exact h0)
      _ = 1 := Finset.card_singleton _
  have h10_eq : (Idist0 (r := r) (m := m) (⊤ : SimpleGraph (Fin 10)) 0).card ≤ (goodPrefKn r m 10).card := by
    classical
    refine Finset.card_le_card fun g hg => ?_
    rcases (mem_filter.mp hg).2 with ⟨h0, hinj, hdist⟩
    exact mem_goodPrefKn.mpr ⟨fun _ => h0, hinj,
      fun u v u' v' a1 a2 hd => hdist u v u' v' a1 a2 hd⟩
  have s1 := card_goodPrefKn_step (r := r) (m := m) 1 (by decide)
  have s2 := card_goodPrefKn_step (r := r) (m := m) 2 (by decide)
  have s3 := card_goodPrefKn_step (r := r) (m := m) 3 (by decide)
  have s4 := card_goodPrefKn_step (r := r) (m := m) 4 (by decide)
  have s5 := card_goodPrefKn_step (r := r) (m := m) 5 (by decide)
  have s6 := card_goodPrefKn_step (r := r) (m := m) 6 (by decide)
  have s7 := card_goodPrefKn_step (r := r) (m := m) 7 (by decide)
  have s8 := card_goodPrefKn_step (r := r) (m := m) 8 (by decide)
  have s9 := card_goodPrefKn_step (r := r) (m := m) 9 (by decide)
  norm_num at s1 s2 s3 s4 s5 s6 s7 s8 s9
  calc (Idist0 (r := r) (m := m) (⊤ : SimpleGraph (Fin 10)) 0).card
      ≤ (goodPrefKn r m 10).card := h10_eq
    _ ≤ (goodPrefKn r m 9).card * (N - 73) := s9
    _ ≤ ((goodPrefKn r m 8).card * (N - 57)) * (N - 73) := Nat.mul_le_mul_right _ s8
    _ ≤ (((goodPrefKn r m 7).card * (N - 43)) * (N - 57)) * (N - 73) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s7)
    _ ≤ ((((goodPrefKn r m 6).card * (N - 31)) * (N - 43)) * (N - 57)) * (N - 73) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s6))
    _ ≤ (((((goodPrefKn r m 5).card * (N - 21)) * (N - 31)) * (N - 43)) * (N - 57)) * (N - 73) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s5)))
    _ ≤ ((((((goodPrefKn r m 4).card * (N - 13)) * (N - 21)) * (N - 31)) * (N - 43)) * (N - 57)) * (N - 73) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s4))))
    _ ≤ (((((((goodPrefKn r m 3).card * (N - 7)) * (N - 13)) * (N - 21)) * (N - 31)) * (N - 43)) * (N - 57)) * (N - 73) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s3)))))
    _ ≤ ((((((((goodPrefKn r m 2).card * (N - 3)) * (N - 7)) * (N - 13)) * (N - 21)) * (N - 31)) * (N - 43)) * (N - 57)) * (N - 73) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s2))))))
    _ ≤ (((((((((goodPrefKn r m 1).card * (N - 1)) * (N - 3)) * (N - 7)) * (N - 13)) * (N - 21)) * (N - 31)) * (N - 43)) * (N - 57)) * (N - 73) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s1)))))))
    _ ≤ (N - 1) * (N - 3) * (N - 7) * (N - 13) * (N - 21) * (N - 31) * (N - 43) * (N - 57) * (N - 73) := by
        simpa [one_mul, mul_assoc] using Nat.mul_le_mul_right ((N - 1) * (N - 3) * (N - 7) * (N - 13) * (N - 21) * (N - 31) * (N - 43) * (N - 57) * (N - 73)) h1

theorem exists_rainbow_free_K10_N271 :
    ∃ c : BalancedColoring 271 45 6, ¬ HasRainbow c (⊤ : SimpleGraph (Fin 10)) := by
  have hId_le : (Idist0 (r := 3) (m := 45) (⊤ : SimpleGraph (Fin 10)) 0).card ≤
      (271 - 1) * (271 - 3) * (271 - 7) * (271 - 13) * (271 - 21)
      * (271 - 31) * (271 - 43) * (271 - 57) * (271 - 73) :=
    card_Idist0_K10_le (r := 3) (m := 45)
  have hbound : (Idist0 (r := 3) (m := 45) (⊤ : SimpleGraph (Fin 10)) 0).card * 3 ^ 45 <
      2 * (Finset.univ : Finset (Equiv.Perm (Fin 10))).card * Nat.choose (3 * 45) 45 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hId_le) arith_K10_N271
  exact exists_rainbow_free_cyclic_of_bound (by decide) (by decide) (⊤ : SimpleGraph (Fin 10)) 0
    (by rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide)
    ⟨0, by decide +kernel⟩
    Finset.univ
    (fun σ _ u v => by simp [σ.injective.ne_iff])
    hbound

end Erdos811.CollisionNegative

