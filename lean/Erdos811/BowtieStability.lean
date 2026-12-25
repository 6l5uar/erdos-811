import Erdos811.Orbits6
import Erdos811.FastKernel
import Erdos811.K5MinusP4Bridge
import Erdos811.TwoK3Bowtie
import Erdos811.SlackEndToEnd

/-!
# Bowtie (`m = 6`) Quantitative `W_cut(3,3)` Stability Theorem (`v2.5-dev`, Wave 2)

Pure-kernel Lean 4.33.1 formalization of the exact `rain`-only PSD certificate
`research/v2_5/certs/cert_bowtie_nonW33_rain_psd.json`:
- **4** integer `rain`-block PSD cuts (`weights = [92, 55, 36, 110]`, entries in `{-2..2}`),
- **135** canonical balance weights (`S_3`-expanded to 199 rows in `yRow_Bowtie_m6`),
- **ZERO EXCEPTIONS (`t ≥ 1`, `n = 6t + 1 ≥ 7`):**
  1. `bowtie_w33_stability_lb`: Every Bowtie-free balanced 6-coloring of `K_{6t+1}` (`t ≥ 1`)
     satisfies `19 * |U5(n)| ≤ 28819 * |W33(c)|` (corollary: `3 * |U5(n)| ≤ 5000 * |W33(c)|`).
  2. `hasRainbow_Bowtie_of_no_W33`: Every balanced 6-coloring of `K_{6t+1}` (`t ≥ 1`)
     with no `W_cut(3,3)`-compatible 5-tuple contains a rainbow `Bowtie`.
  3. `fc_hasRainbow_Bowtie_of_no_W33`: DeepMind `FormalConjectures` `TopEdgeLabeling` bridge.

Pure kernel: 0 `sorry`, 0 `native_decide`, 0 `maxHeartbeats`, standard axioms only.
-/

namespace Erdos811.BowtieStability

open Finset
open scoped BigOperators
open Erdos811

/-! ### Section 1: Fast `Bowtie` & `W_cut(3,3)` Predicates (Permutation & Recolor Invariant) -/

private def patHasBowtieAt (p : Pat5) (c a1 a2 b1 b2 : Fin 5) : Bool :=
  let e0 := p.edge c a1
  let e1 := p.edge c a2
  let e2 := p.edge a1 a2
  let e3 := p.edge c b1
  let e4 := p.edge c b2
  let e5 := p.edge b1 b2
  e0 != e1 && e0 != e2 && e0 != e3 && e0 != e4 && e0 != e5 &&
  e1 != e2 && e1 != e3 && e1 != e4 && e1 != e5 &&
  e2 != e3 && e2 != e4 && e2 != e5 &&
  e3 != e4 && e3 != e5 &&
  e4 != e5

private def bowtieTuples : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [ (0, 1, 2, 3, 4), (0, 1, 3, 2, 4), (0, 1, 4, 2, 3),
    (1, 0, 2, 3, 4), (1, 0, 3, 2, 4), (1, 0, 4, 2, 3),
    (2, 0, 1, 3, 4), (2, 0, 3, 1, 4), (2, 0, 4, 1, 3),
    (3, 0, 1, 2, 4), (3, 0, 2, 1, 4), (3, 0, 4, 1, 2),
    (4, 0, 1, 2, 3), (4, 0, 2, 1, 3), (4, 0, 3, 1, 2) ]

def patHasBowtieFast (p : Pat5) : Bool :=
  bowtieTuples.any fun t => patHasBowtieAt p t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

lemma patHasBowtieFast_sound {p : Pat5} (h : patHasBowtieFast p = true) :
    p.HasRainbow graphBowtie := by
  unfold patHasBowtieFast at h
  rcases List.any_eq_true.mp h with ⟨⟨c, a1, a2, b1, b2⟩, hmem, hat⟩
  have hnd : c ≠ a1 ∧ c ≠ a2 ∧ c ≠ b1 ∧ c ≠ b2 ∧
      a1 ≠ a2 ∧ a1 ≠ b1 ∧ a1 ≠ b2 ∧ a2 ≠ b1 ∧ a2 ≠ b2 ∧ b1 ≠ b2 := by
    simp only [bowtieTuples, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with
      ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide
  let f : Fin 5 → Fin 5
    | 0 => c | 1 => a1 | 2 => a2 | 3 => b1 | 4 => b2
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> tauto
  unfold patHasBowtieAt at hat
  simp only [Bool.and_eq_true, bne_iff_ne] at hat
  rcases hat with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h05⟩, h12⟩, h13⟩, h14⟩, h15⟩, h23⟩, h24⟩, h25⟩, h34⟩, h35⟩, h45⟩
  refine ⟨⟨f, hf_inj⟩, ?_⟩
  intro u1 v1 u2 v2 hA1 hA2 hcol
  have he_symm : ∀ x y : Fin 5, p.edge x y = p.edge y x := fun x y => by
    fin_cases x <;> fin_cases y <;> rfl
  let edgeId : Fin 5 → Fin 5 → Fin 6
    | 0, 1 => 0 | 1, 0 => 0
    | 0, 2 => 1 | 2, 0 => 1
    | 1, 2 => 2 | 2, 1 => 2
    | 0, 3 => 3 | 3, 0 => 3
    | 0, 4 => 4 | 4, 0 => 4
    | 3, 4 => 5 | 4, 3 => 5
    | _, _ => 0
  let colOf : Fin 6 → ℕ
    | 0 => p.edge c a1 | 1 => p.edge c a2 | 2 => p.edge a1 a2
    | 3 => p.edge c b1 | 4 => p.edge c b2 | 5 => p.edge b1 b2
  have hcol_eq : ∀ u v : Fin 5, graphBowtie.Adj u v → p.edge (f u) (f v) = colOf (edgeId u v) := by
    intro u v hA
    fin_cases u <;> fin_cases v <;>
      first
      | exact absurd hA (by decide)
      | (change p.edge _ _ = p.edge _ _; first | rfl | exact he_symm _ _)
  have hcol_inj : Function.Injective colOf := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [colOf] at hij <;>
      first
      | rfl
      | exact absurd hij h01 | exact absurd hij.symm h01
      | exact absurd hij h02 | exact absurd hij.symm h02
      | exact absurd hij h03 | exact absurd hij.symm h03
      | exact absurd hij h04 | exact absurd hij.symm h04
      | exact absurd hij h05 | exact absurd hij.symm h05
      | exact absurd hij h12 | exact absurd hij.symm h12
      | exact absurd hij h13 | exact absurd hij.symm h13
      | exact absurd hij h14 | exact absurd hij.symm h14
      | exact absurd hij h15 | exact absurd hij.symm h15
      | exact absurd hij h23 | exact absurd hij.symm h23
      | exact absurd hij h24 | exact absurd hij.symm h24
      | exact absurd hij h25 | exact absurd hij.symm h25
      | exact absurd hij h34 | exact absurd hij.symm h34
      | exact absurd hij h35 | exact absurd hij.symm h35
      | exact absurd hij h45 | exact absurd hij.symm h45
  have hsym_of_id : ∀ u1 v1 u2 v2 : Fin 5,
      graphBowtie.Adj u1 v1 → graphBowtie.Adj u2 v2 → edgeId u1 v1 = edgeId u2 v2 →
      s(u1, v1) = s(u2, v2) := by
    decide
  exact hsym_of_id u1 v1 u2 v2 hA1 hA2 (hcol_inj (by rwa [← hcol_eq u1 v1 hA1, ← hcol_eq u2 v2 hA2]))

/-- Single-step bitmask update for `W_cut(3,3)` (strict `match` to prevent kernel thunk duplication). -/
private def w33Upd (st : ℕ × ℕ) (same : Bool) (c : ℕ) : ℕ × ℕ :=
  match st with
  | (a, b) => if same then (a ||| (1 <<< c), b) else (a, b ||| (1 <<< c))

/-- Fast bitmask version of `W_cut(3,3)` for `p.Valid 6` (zero Finset allocation). -/
private def isW33MaskFast (p : Pat5) (mask : ℕ) : Bool :=
  let s0 : Bool := false
  let s1 : Bool := (mask &&& 1) != 0
  let s2 : Bool := (mask &&& 2) != 0
  let s3 : Bool := (mask &&& 4) != 0
  let s4 : Bool := (mask &&& 8) != 0
  let st9 :=
    w33Upd (w33Upd (w33Upd (w33Upd (w33Upd (w33Upd (w33Upd (w33Upd (w33Upd (w33Upd
      (0, 0) (s0 == s1) p.e0) (s0 == s2) p.e1) (s0 == s3) p.e2) (s0 == s4) p.e3)
      (s1 == s2) p.e4) (s1 == s3) p.e5) (s1 == s4) p.e6) (s2 == s3) p.e7)
      (s2 == s4) p.e8) (s3 == s4) p.e9
  let pop6 (x : ℕ) : ℕ :=
    (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) +
    ((x >>> 3) &&& 1) + ((x >>> 4) &&& 1) + ((x >>> 5) &&& 1)
  (st9.1 &&& st9.2) == 0 && pop6 st9.1 ≤ 3 && pop6 st9.2 ≤ 3

def patIsW33Fast (p : Pat5) : Bool :=
  (List.range 16).any (fun mask => isW33MaskFast p mask)

/-- Declarative `Prop` version used for effortless `perm` and `recolor` invariance proofs. -/
def PatIsW33Prop (p : Pat5) : Prop :=
  ∃ side : Fin 5 → Bool,
    let edges := (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun xy => xy.1 ≠ xy.2)
    let cIn := (edges.filter (fun xy => side xy.1 = side xy.2)).image (fun xy => p.edge xy.1 xy.2)
    let cCr := (edges.filter (fun xy => side xy.1 ≠ side xy.2)).image (fun xy => p.edge xy.1 xy.2)
    cIn.card ≤ 3 ∧ cCr.card ≤ 3 ∧ Disjoint cIn cCr

lemma patIsW33Prop_perm (π : Equiv.Perm (Fin 5)) (p : Pat5) :
    PatIsW33Prop (permPat5 π p) ↔ PatIsW33Prop p := by
  have hdir : ∀ (τ : Equiv.Perm (Fin 5)) (q : Pat5), PatIsW33Prop q → PatIsW33Prop (permPat5 τ q) := by
    intro τ q ⟨side, hIn, hCr, hDisj⟩
    refine ⟨fun i => side (τ i), ?_, ?_, ?_⟩
    · have hsub : (((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun xy => xy.1 ≠ xy.2)).filter
          (fun xy => side (τ xy.1) = side (τ xy.2))).image (fun xy => (permPat5 τ q).edge xy.1 xy.2) ⊆
          (((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun xy => xy.1 ≠ xy.2)).filter
          (fun xy => side xy.1 = side xy.2)).image (fun xy => q.edge xy.1 xy.2) := by
        intro c hc
        rcases mem_image.mp hc with ⟨⟨x, y⟩, hxy, rfl⟩
        rcases mem_filter.mp hxy with ⟨hxy1, hxy2⟩
        exact mem_image.mpr ⟨(τ x, τ y),
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, τ.injective.ne (mem_filter.mp hxy1).2⟩, hxy2⟩,
          (permPat5_edge τ q (mem_filter.mp hxy1).2).symm⟩
      exact le_trans (Finset.card_le_card hsub) hIn
    · have hsub : (((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun xy => xy.1 ≠ xy.2)).filter
          (fun xy => side (τ xy.1) ≠ side (τ xy.2))).image (fun xy => (permPat5 τ q).edge xy.1 xy.2) ⊆
          (((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun xy => xy.1 ≠ xy.2)).filter
          (fun xy => side xy.1 ≠ side xy.2)).image (fun xy => q.edge xy.1 xy.2) := by
        intro c hc
        rcases mem_image.mp hc with ⟨⟨x, y⟩, hxy, rfl⟩
        rcases mem_filter.mp hxy with ⟨hxy1, hxy2⟩
        exact mem_image.mpr ⟨(τ x, τ y),
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, τ.injective.ne (mem_filter.mp hxy1).2⟩, hxy2⟩,
          (permPat5_edge τ q (mem_filter.mp hxy1).2).symm⟩
      exact le_trans (Finset.card_le_card hsub) hCr
    · rw [Finset.disjoint_left] at hDisj ⊢
      intro c hc1 hc2
      have hmem : ∀ (P : Bool → Bool → Prop) [DecidableRel P],
          c ∈ (((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun xy => xy.1 ≠ xy.2)).filter
            (fun xy => P (side (τ xy.1)) (side (τ xy.2)))).image (fun xy => (permPat5 τ q).edge xy.1 xy.2) →
          c ∈ (((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun xy => xy.1 ≠ xy.2)).filter
            (fun xy => P (side xy.1) (side xy.2))).image (fun xy => q.edge xy.1 xy.2) := by
        intro P _ hc'
        rcases mem_image.mp hc' with ⟨⟨x, y⟩, hxy, rfl⟩
        rcases mem_filter.mp hxy with ⟨hxy1, hxy2⟩
        exact mem_image.mpr ⟨(τ x, τ y),
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, τ.injective.ne (mem_filter.mp hxy1).2⟩, hxy2⟩,
          (permPat5_edge τ q (mem_filter.mp hxy1).2).symm⟩
      exact hDisj (hmem Eq hc1) (hmem Ne hc2)
  refine ⟨fun h => ?_, hdir π p⟩
  have hback := hdir π⁻¹ (permPat5 π p) h
  rwa [permPat5_mul, mul_inv_cancel, permPat5_one] at hback

lemma patIsW33Prop_recolor {m : ℕ} (σ : Equiv.Perm (Fin m)) (p : Pat5) :
    PatIsW33Prop (p.map (permFun σ)) ↔ PatIsW33Prop p := by
  have hinj := permFun_injective σ
  have hcard_img : ∀ (P : Fin 5 × Fin 5 → Prop) [DecidablePred P],
      (((Finset.univ.filter (fun xy : Fin 5 × Fin 5 => xy.1 ≠ xy.2)).filter P).image
        (fun xy => (p.map (permFun σ)).edge xy.1 xy.2)).card =
      (((Finset.univ.filter (fun xy : Fin 5 × Fin 5 => xy.1 ≠ xy.2)).filter P).image
        (fun xy => p.edge xy.1 xy.2)).card := fun P _ => by
    have heq : ((Finset.univ.filter (fun xy : Fin 5 × Fin 5 => xy.1 ≠ xy.2)).filter P).image
          (fun xy => (p.map (permFun σ)).edge xy.1 xy.2) =
        (((Finset.univ.filter (fun xy : Fin 5 × Fin 5 => xy.1 ≠ xy.2)).filter P).image
          (fun xy => p.edge xy.1 xy.2)).image (permFun σ) := by
      ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hne, hP⟩, rfl⟩
        exact ⟨p.edge x y, ⟨(x, y), ⟨hne, hP⟩, rfl⟩, (Pat5.edge_map (permFun σ) p hne).symm⟩
      · rintro ⟨_, ⟨⟨x, y⟩, ⟨hne, hP⟩, rfl⟩, rfl⟩
        exact ⟨(x, y), ⟨hne, hP⟩, Pat5.edge_map (permFun σ) p hne⟩
    rw [heq, Finset.card_image_of_injective _ hinj]
  have hdisj_img : ∀ (P1 P2 : Fin 5 × Fin 5 → Prop) [DecidablePred P1] [DecidablePred P2],
      Disjoint (((Finset.univ.filter (fun xy : Fin 5 × Fin 5 => xy.1 ≠ xy.2)).filter P1).image
                  (fun xy => (p.map (permFun σ)).edge xy.1 xy.2))
               (((Finset.univ.filter (fun xy : Fin 5 × Fin 5 => xy.1 ≠ xy.2)).filter P2).image
                  (fun xy => (p.map (permFun σ)).edge xy.1 xy.2)) ↔
      Disjoint (((Finset.univ.filter (fun xy : Fin 5 × Fin 5 => xy.1 ≠ xy.2)).filter P1).image
                  (fun xy => p.edge xy.1 xy.2))
               (((Finset.univ.filter (fun xy : Fin 5 × Fin 5 => xy.1 ≠ xy.2)).filter P2).image
                  (fun xy => p.edge xy.1 xy.2)) := fun P1 P2 _ _ => by
    have hmap : ∀ (P : Fin 5 × Fin 5 → Prop) [DecidablePred P],
        ((Finset.univ.filter (fun xy : Fin 5 × Fin 5 => xy.1 ≠ xy.2)).filter P).image
          (fun xy => (p.map (permFun σ)).edge xy.1 xy.2) =
        (((Finset.univ.filter (fun xy : Fin 5 × Fin 5 => xy.1 ≠ xy.2)).filter P).image
          (fun xy => p.edge xy.1 xy.2)).image (permFun σ) := fun P _ => by
      ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hne, hP⟩, rfl⟩
        exact ⟨p.edge x y, ⟨(x, y), ⟨hne, hP⟩, rfl⟩, (Pat5.edge_map (permFun σ) p hne).symm⟩
      · rintro ⟨_, ⟨⟨x, y⟩, ⟨hne, hP⟩, rfl⟩, rfl⟩
        exact ⟨(x, y), ⟨hne, hP⟩, Pat5.edge_map (permFun σ) p hne⟩
    rw [hmap P1, hmap P2]
    constructor
    · intro hd; rw [Finset.disjoint_left] at hd ⊢; intro c hc1 hc2
      exact hd (mem_image_of_mem _ hc1) (mem_image_of_mem _ hc2)
    · intro hd; rw [Finset.disjoint_left] at hd ⊢; intro c hc1 hc2
      rcases mem_image.mp hc1 with ⟨a, ha, rfl⟩
      rcases mem_image.mp hc2 with ⟨b, hb, hab⟩
      rw [hinj hab] at hb; exact hd ha hb
  constructor
  · rintro ⟨side, h1, h2, h3⟩
    exact ⟨side, by rwa [← hcard_img], by rwa [← hcard_img], (hdisj_img _ _).mp h3⟩
  · rintro ⟨side, h1, h2, h3⟩
    exact ⟨side, by rwa [hcard_img], by rwa [hcard_img], (hdisj_img _ _).mpr h3⟩

private lemma testBit_one_shiftLeft (a k : ℕ) :
    (1 <<< a).testBit k = decide (k = a) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hka : k = a
  · subst hka; simp
  · by_cases hle : a ≤ k
    · have hgt : 0 < k - a := by omega
      cases hd : k - a with
      | zero => omega
      | succ d => simp [hka, Nat.testBit_succ]
    · simp [hka, hle]

private lemma fold_or_testBit (S : Finset ℕ) (k : ℕ) :
    (S.fold (· ||| ·) 0 (fun c => 1 <<< c)).testBit k = true ↔ k ∈ S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.fold_insert ha, Nat.testBit_or, Bool.or_eq_true, ih, mem_insert,
        testBit_one_shiftLeft, decide_eq_true_eq]

private lemma pop6_eq_card (S : Finset ℕ) (hS : ∀ c ∈ S, c < 6) :
    let m := S.fold (· ||| ·) 0 (fun c => 1 <<< c)
    (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) +
    ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1) = S.card := by
  intro m
  have hbit : ∀ k : ℕ, (m >>> k) &&& 1 = if k ∈ S then 1 else 0 := by
    intro k
    have ht : m.testBit k = true ↔ k ∈ S := fold_or_testBit S k
    rw [show (m >>> k) &&& 1 = (m.testBit k).toNat by
      rw [Nat.testBit, Nat.and_one_is_mod]
      by_cases h0 : (m >>> k) % 2 = 0
      · simp [h0]
      · have h1 : (m >>> k) % 2 = 1 := by omega
        simp [h1]]
    by_cases hk : k ∈ S
    · rw [ht.mpr hk, if_pos hk]; rfl
    · have : m.testBit k = false := by cases hb : m.testBit k; rfl; exact absurd (ht.mp hb) hk
      rw [this, if_neg hk]; rfl
  have hsub : S ⊆ {0, 1, 2, 3, 4, 5} := fun c hc => by have := hS c hc; simp; omega
  have hsum : S.card = ∑ k ∈ ({0, 1, 2, 3, 4, 5} : Finset ℕ), if k ∈ S then 1 else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum]
  simp only [Finset.sum_insert, Finset.sum_singleton, mem_insert, mem_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  rw [show m &&& 1 = (m >>> 0) &&& 1 by simp,
      hbit 0, hbit 1, hbit 2, hbit 3, hbit 4, hbit 5]
  ring

private lemma w33_steps_eq (s0 s1 s2 s3 s4 : Bool) (p : Pat5) :
    let side : Fin 5 → Bool := fun i =>
      match i with | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4
    w33Upd (w33Upd (w33Upd (w33Upd (w33Upd (w33Upd (w33Upd (w33Upd (w33Upd (w33Upd
      (0, 0) (s0 == s1) p.e0) (s0 == s2) p.e1) (s0 == s3) p.e2) (s0 == s4) p.e3)
      (s1 == s2) p.e4) (s1 == s3) p.e5) (s1 == s4) p.e6) (s2 == s3) p.e7)
      (s2 == s4) p.e8) (s3 == s4) p.e9 =
    ([(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)] : List (Fin 5 × Fin 5)).foldl
      (fun (st : ℕ × ℕ) xy => w33Upd st (side xy.1 == side xy.2) (p.edge xy.1 xy.2)) (0, 0) := by
  simp only [List.foldl_cons, List.foldl_nil]
  rfl

private lemma patIsW33Fast_iff_prop {p : Pat5} (hp : p.Valid 6) :
    patIsW33Fast p = true ↔ PatIsW33Prop p := by
  have he_lt : ∀ x y : Fin 5, x ≠ y → p.edge x y < 6 := by
    intro x y hne; rcases hp with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    fin_cases x <;> fin_cases y <;> first | contradiction | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9
  have he_symm : ∀ x y : Fin 5, p.edge x y = p.edge y x := fun x y => by
    fin_cases x <;> fin_cases y <;> rfl
  let edgeList : List (Fin 5 × Fin 5) :=
    [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
  have hmask_iff : ∀ mask : ℕ,
      let side : Fin 5 → Bool := fun i =>
        match i with
        | 0 => false | 1 => (mask &&& 1) != 0 | 2 => (mask &&& 2) != 0
        | 3 => (mask &&& 4) != 0 | 4 => (mask &&& 8) != 0
      let edges := (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun xy => xy.1 ≠ xy.2)
      let cIn := (edges.filter (fun xy => side xy.1 = side xy.2)).image (fun xy => p.edge xy.1 xy.2)
      let cCr := (edges.filter (fun xy => side xy.1 ≠ side xy.2)).image (fun xy => p.edge xy.1 xy.2)
      isW33MaskFast p mask = true ↔ (cIn.card ≤ 3 ∧ cCr.card ≤ 3 ∧ Disjoint cIn cCr) := by
    intro mask side edges cIn cCr
    have hfold_eq : ∀ (f : Fin 5 × Fin 5 → Bool) (l : List (Fin 5 × Fin 5)) (acc : ℕ),
        l.foldl (fun a xy => if f xy then a ||| (1 <<< p.edge xy.1 xy.2) else a) acc =
        acc ||| ((l.filter f).toFinset.image (fun xy => p.edge xy.1 xy.2)).fold (· ||| ·) 0 (fun c => 1 <<< c) := by
      intro f l; induction l with
      | nil => intro acc; simp
      | cons hd tl ih =>
        intro acc; simp only [List.foldl_cons, List.filter_cons]
        by_cases hf : f hd = true
        · rw [if_pos hf, if_pos hf, ih]
          apply Nat.eq_of_testBit_eq; intro k
          simp only [Nat.testBit_or, List.toFinset_cons, Finset.image_insert]
          rw [show (insert (p.edge hd.1 hd.2) ((tl.filter f).toFinset.image (fun xy => p.edge xy.1 xy.2))).fold (· ||| ·) 0 (fun c => 1 <<< c) =
                (1 <<< p.edge hd.1 hd.2) ||| ((tl.filter f).toFinset.image (fun xy => p.edge xy.1 xy.2)).fold (· ||| ·) 0 (fun c => 1 <<< c) by
              apply Nat.eq_of_testBit_eq; intro j
              rw [Nat.testBit_or]
              apply Bool.eq_iff_iff.mpr
              simp only [Bool.or_eq_true, fold_or_testBit, mem_insert,
                testBit_one_shiftLeft, decide_eq_true_eq]]
          simp [Bool.or_assoc]
        · rw [if_neg hf, if_neg hf, ih]
    have hedge_cov : ∀ x y : Fin 5, x ≠ y → (x, y) ∈ edgeList ∨ (y, x) ∈ edgeList := by decide
    have hedge_ne : ∀ xy ∈ edgeList, xy.1 ≠ xy.2 := by decide
    have hcIn_eq : cIn = (edgeList.filter (fun xy => side xy.1 == side xy.2)).toFinset.image (fun xy => p.edge xy.1 xy.2) := by
      ext c; simp only [cIn, mem_image, mem_filter, mem_univ, true_and, edges, List.mem_toFinset, List.mem_filter, beq_iff_eq]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hne, hs⟩, rfl⟩
        rcases hedge_cov x y hne with hm | hm
        · exact ⟨(x, y), ⟨hm, hs⟩, rfl⟩
        · exact ⟨(y, x), ⟨hm, hs.symm⟩, he_symm y x⟩
      · rintro ⟨⟨x, y⟩, ⟨hm, hs⟩, rfl⟩
        exact ⟨(x, y), ⟨hedge_ne (x, y) hm, hs⟩, rfl⟩
    have hcCr_eq : cCr = (edgeList.filter (fun xy => side xy.1 != side xy.2)).toFinset.image (fun xy => p.edge xy.1 xy.2) := by
      ext c; simp only [cCr, mem_image, mem_filter, mem_univ, true_and, edges, List.mem_toFinset, List.mem_filter, bne_iff_ne]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hne, hs⟩, rfl⟩
        rcases hedge_cov x y hne with hm | hm
        · exact ⟨(x, y), ⟨hm, hs⟩, rfl⟩
        · exact ⟨(y, x), ⟨hm, hs.symm⟩, he_symm y x⟩
      · rintro ⟨⟨x, y⟩, ⟨hm, hs⟩, rfl⟩
        exact ⟨(x, y), ⟨hedge_ne (x, y) hm, hs⟩, rfl⟩
    have hpair : ∀ (l : List (Fin 5 × Fin 5)) (a b : ℕ),
        l.foldl (fun (st : ℕ × ℕ) xy => w33Upd st (side xy.1 == side xy.2) (p.edge xy.1 xy.2)) (a, b) =
        (l.foldl (fun s xy => if side xy.1 == side xy.2 then s ||| (1 <<< p.edge xy.1 xy.2) else s) a,
         l.foldl (fun s xy => if side xy.1 != side xy.2 then s ||| (1 <<< p.edge xy.1 xy.2) else s) b) := by
      intro l; induction l with
      | nil => intro a b; rfl
      | cons hd tl ih =>
        intro a b; rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, w33Upd]
        by_cases h : side hd.1 == side hd.2
        · have hne : (side hd.1 != side hd.2) = false := by cases h1 : side hd.1 <;> cases h2 : side hd.2 <;> simp_all
          rw [if_pos h, if_pos h, if_neg (by simp [hne]), ih]
        · have hne : (side hd.1 != side hd.2) = true := by cases h1 : side hd.1 <;> cases h2 : side hd.2 <;> simp_all
          rw [if_neg h, if_neg h, if_pos hne, ih]
    have h1 := hpair edgeList 0 0
    rw [hfold_eq _ edgeList 0, hfold_eq _ edgeList 0, Nat.zero_or, Nat.zero_or, ← hcIn_eq, ← hcCr_eq] at h1
    have hstep_eq :
        isW33MaskFast p mask =
        (let mIn := cIn.fold (· ||| ·) 0 (fun c => 1 <<< c)
         let mCr := cCr.fold (· ||| ·) 0 (fun c => 1 <<< c)
         (mIn &&& mCr) == 0 &&
         ((mIn &&& 1) + ((mIn >>> 1) &&& 1) + ((mIn >>> 2) &&& 1) +
          ((mIn >>> 3) &&& 1) + ((mIn >>> 4) &&& 1) + ((mIn >>> 5) &&& 1) ≤ 3) &&
         ((mCr &&& 1) + ((mCr >>> 1) &&& 1) + ((mCr >>> 2) &&& 1) +
          ((mCr >>> 3) &&& 1) + ((mCr >>> 4) &&& 1) + ((mCr >>> 5) &&& 1) ≤ 3)) := by
      have hp_eq := w33_steps_eq false ((mask &&& 1) != 0) ((mask &&& 2) != 0) ((mask &&& 4) != 0) ((mask &&& 8) != 0) p
      change _ = edgeList.foldl (fun (st : ℕ × ℕ) xy => w33Upd st (side xy.1 == side xy.2) (p.edge xy.1 xy.2)) (0, 0) at hp_eq
      rw [h1] at hp_eq
      unfold isW33MaskFast
      dsimp only
      simp only [hp_eq]
    rw [hstep_eq]
    dsimp only
    have hIn_lt : ∀ c ∈ cIn, c < 6 := fun c hc => by
      rcases mem_image.mp hc with ⟨⟨x, y⟩, hxy, rfl⟩
      exact he_lt x y (mem_filter.mp (mem_filter.mp hxy).1).2
    have hCr_lt : ∀ c ∈ cCr, c < 6 := fun c hc => by
      rcases mem_image.mp hc with ⟨⟨x, y⟩, hxy, rfl⟩
      exact he_lt x y (mem_filter.mp (mem_filter.mp hxy).1).2
    rw [pop6_eq_card cIn hIn_lt, pop6_eq_card cCr hCr_lt]
    have hdisj_and : (cIn.fold (· ||| ·) 0 (fun c => 1 <<< c) &&& cCr.fold (· ||| ·) 0 (fun c => 1 <<< c) = 0) ↔
        Disjoint cIn cCr := by
      rw [Finset.disjoint_left]
      constructor
      · intro hand c hc1 hc2
        have hb : ((cIn.fold (· ||| ·) 0 (fun x => 1 <<< x)) &&& (cCr.fold (· ||| ·) 0 (fun x => 1 <<< x))).testBit c = true := by
          rw [Nat.testBit_and, (fold_or_testBit cIn c).mpr hc1, (fold_or_testBit cCr c).mpr hc2]; rfl
        rw [hand, Nat.zero_testBit] at hb; cases hb
      · intro hdj; apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases hk : k ∈ cIn
        · have hf2 : (cCr.fold (· ||| ·) 0 (fun c => 1 <<< c)).testBit k = false := by
            cases hb : (cCr.fold (· ||| ·) 0 (fun c => 1 <<< c)).testBit k; rfl
            exact absurd ((fold_or_testBit cCr k).mp hb) (hdj hk)
          rw [hf2, Bool.and_false]
        · have hf1 : (cIn.fold (· ||| ·) 0 (fun c => 1 <<< c)).testBit k = false := by
            cases hb : (cIn.fold (· ||| ·) 0 (fun c => 1 <<< c)).testBit k; rfl
            exact absurd ((fold_or_testBit cIn k).mp hb) hk
          rw [hf1, Bool.false_and]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hdisj_and]
    tauto
  unfold patIsW33Fast
  constructor
  · intro h; rcases List.any_eq_true.mp h with ⟨mask, _, hm⟩
    exact ⟨fun i => match i with
      | 0 => false | 1 => (mask &&& 1) != 0 | 2 => (mask &&& 2) != 0
      | 3 => (mask &&& 4) != 0 | 4 => (mask &&& 8) != 0, (hmask_iff mask).mp hm⟩
  · rintro ⟨side, h1, h2, h3⟩
    let side0 : Fin 5 → Bool := fun i => xor (side 0) (side i)
    have hside0_eq : ∀ x y : Fin 5, (side0 x = side0 y) ↔ (side x = side y) := fun x y => by
      dsimp [side0]; cases side 0 <;> cases side x <;> cases side y <;> decide
    let mask : ℕ :=
      (if side0 1 then 1 else 0) + (if side0 2 then 2 else 0) +
      (if side0 3 then 4 else 0) + (if side0 4 then 8 else 0)
    have hmask_lt : mask < 16 := by dsimp [mask]; split_ifs <;> omega
    have hsm : ∀ i : Fin 5,
        (match i with
         | 0 => false | 1 => (mask &&& 1) != 0 | 2 => (mask &&& 2) != 0
         | 3 => (mask &&& 4) != 0 | 4 => (mask &&& 8) != 0) = side0 i := by
      intro i
      fin_cases i
      · simp [side0]
      all_goals (dsimp [mask]; cases side0 1 <;> cases side0 2 <;> cases side0 3 <;> cases side0 4 <;> decide)
    refine List.any_eq_true.mpr ⟨mask, List.mem_range.mpr hmask_lt, (hmask_iff mask).mpr ?_⟩
    have hf1 : ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun xy => xy.1 ≠ xy.2)).filter
        (fun xy => (match xy.1 with | 0 => false | 1 => (mask &&& 1) != 0 | 2 => (mask &&& 2) != 0 | 3 => (mask &&& 4) != 0 | 4 => (mask &&& 8) != 0) =
                   (match xy.2 with | 0 => false | 1 => (mask &&& 1) != 0 | 2 => (mask &&& 2) != 0 | 3 => (mask &&& 4) != 0 | 4 => (mask &&& 8) != 0)) =
        ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun xy => xy.1 ≠ xy.2)).filter (fun xy => side xy.1 = side xy.2) :=
      Finset.filter_congr fun xy _ => by rw [hsm xy.1, hsm xy.2, hside0_eq]
    have hf2 : ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun xy => xy.1 ≠ xy.2)).filter
        (fun xy => (match xy.1 with | 0 => false | 1 => (mask &&& 1) != 0 | 2 => (mask &&& 2) != 0 | 3 => (mask &&& 4) != 0 | 4 => (mask &&& 8) != 0) ≠
                   (match xy.2 with | 0 => false | 1 => (mask &&& 1) != 0 | 2 => (mask &&& 2) != 0 | 3 => (mask &&& 4) != 0 | 4 => (mask &&& 8) != 0)) =
        ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun xy => xy.1 ≠ xy.2)).filter (fun xy => side xy.1 ≠ side xy.2) :=
      Finset.filter_congr fun xy _ => by rw [hsm xy.1, hsm xy.2, ne_eq, ne_eq, hside0_eq]
    rw [hf1, hf2]; exact ⟨h1, h2, h3⟩

/-- Predicate on a 5-tuple `u ∈ U5 n` indicating `W_cut(3,3)` compatibility. -/
def isW33Tuple {n t : ℕ} (c : BalancedColoring n 6 t) (u : Fin 5 → Fin n) : Bool :=
  patIsW33Fast (extractPat5 c u)

/-! ### Section 2: Zero-Allocation `m = 6` `rain`-Block Multi-Cut Evaluator (`Cut6`) -/

structure Vec6 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α

def Vec6.get {α : Type} (v : Vec6 α) : ℕ → α
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3 | 4 => v.v4 | _ => v.v5

abbrev Cut6 (α : Type) := Vec6 (Vec6 (Vec6 α))

def Cut6.get {α : Type} (c : Cut6 α) (a b d : ℕ) : α :=
  Vec6.get (Vec6.get (Vec6.get c a) b) d

def vCut6Of4 (pack : Cut6 (ℤ × ℤ × ℤ × ℤ)) (k : Fin 4) (a b c : Fin 6) : ℤ :=
  let t := Cut6.get pack a.val b.val c.val
  match k with
  | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2

/-- Exact `rain` matching predicate for `m = 6`. -/
def rainMatch6 (a b d : Fin 6) (φ : Equiv.Perm (Fin 6)) : Prop :=
  φ a = 0 ∧ φ b = 1 ∧ φ d = 2

instance : ∀ a b d φ, Decidable (rainMatch6 a b d φ) :=
  fun _ _ _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Invariance of `v3S5Raw`/`v3D4Raw` under vertex permutation and color permutation. -/
private lemma v3S5Raw_perm6 (vCut : Fin 6 → Fin 6 → Fin 6 → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v3S5Raw 6 rainMatch6 vCut (permPat5 τ p) = v3S5Raw 6 rainMatch6 vCut p := by
  unfold v3S5Raw; simp_rw [permPat5_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v3S5One 6 rainMatch6 vCut (permPat5 π p))

private lemma v3D4Raw_perm6 (vCut : Fin 6 → Fin 6 → Fin 6 → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v3D4Raw 6 rainMatch6 vCut (permPat5 τ p) = v3D4Raw 6 rainMatch6 vCut p := by
  unfold v3D4Raw; simp_rw [permPat5_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v3D4One 6 rainMatch6 vCut (permPat5 π p))

private lemma v3S5Raw_recolor6 (vCut : Fin 6 → Fin 6 → Fin 6 → ℤ) (σ : Equiv.Perm (Fin 6))
    {p : Pat5} (hp : p.Valid 6) :
    v3S5Raw 6 rainMatch6 vCut (p.map (permFun σ)) = v3S5Raw 6 rainMatch6 vCut p := by
  unfold v3S5Raw; refine Finset.sum_congr rfl fun π _ => ?_
  have hvp : (permPat5 π p).Valid 6 := permPat5_valid π hp
  rcases hvp with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  have hmp : permPat5 π (p.map (permFun σ)) = (permPat5 π p).map (permFun σ) := permPat5_map π _ p
  rw [hmp]
  have hlt : ∀ e, e < 6 → permFun σ e < 6 := fun e he => by simp only [permFun, he, ↓reduceDIte]; exact Fin.isLt _
  have hfin : ∀ e (he : e < 6), (⟨permFun σ e, hlt e he⟩ : Fin 6) = σ ⟨e, he⟩ := fun e he => by
    apply Fin.ext; simp only [permFun, he, ↓reduceDIte]
  unfold v3S5One
  rw [dif_pos ⟨hlt _ h0, hlt _ h1, hlt _ h4, hlt _ h2, hlt _ h5, hlt _ h7, hlt _ h3, hlt _ h6, hlt _ h8⟩,
      dif_pos ⟨h0, h1, h4, h2, h5, h7, h3, h6, h8⟩]
  refine (Equiv.sum_comp (Equiv.mulRight σ⁻¹) _).symm.trans ?_
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, rainMatch6, Pat5.map, hfin _ h0, hfin _ h1,
    hfin _ h4, hfin _ h2, hfin _ h5, hfin _ h7, hfin _ h3, hfin _ h6, hfin _ h8,
    Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  rfl

private lemma v3D4Raw_recolor6 (vCut : Fin 6 → Fin 6 → Fin 6 → ℤ) (σ : Equiv.Perm (Fin 6))
    {p : Pat5} (hp : p.Valid 6) :
    v3D4Raw 6 rainMatch6 vCut (p.map (permFun σ)) = v3D4Raw 6 rainMatch6 vCut p := by
  unfold v3D4Raw; refine Finset.sum_congr rfl fun π _ => ?_
  have hvp : (permPat5 π p).Valid 6 := permPat5_valid π hp
  rcases hvp with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  have hmp : permPat5 π (p.map (permFun σ)) = (permPat5 π p).map (permFun σ) := permPat5_map π _ p
  rw [hmp]
  have hlt : ∀ e, e < 6 → permFun σ e < 6 := fun e he => by simp only [permFun, he, ↓reduceDIte]; exact Fin.isLt _
  have hfin : ∀ e (he : e < 6), (⟨permFun σ e, hlt e he⟩ : Fin 6) = σ ⟨e, he⟩ := fun e he => by
    apply Fin.ext; simp only [permFun, he, ↓reduceDIte]
  unfold v3D4One
  rw [dif_pos ⟨hlt _ h0, hlt _ h1, hlt _ h4, hlt _ h2, hlt _ h5, hlt _ h7⟩,
      dif_pos ⟨h0, h1, h4, h2, h5, h7⟩]
  refine (Equiv.sum_comp (Equiv.mulRight σ⁻¹) _).symm.trans ?_
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, rainMatch6, Pat5.map, hfin _ h0, hfin _ h1,
    hfin _ h4, hfin _ h2, hfin _ h5, hfin _ h7,
    Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  rfl

/-- Fast allocation-free calculation of the 3 remaining colors in `{0,1,2,3,4,5} \ {a,b,c}`. -/
def rem3Of6 (a b c : ℕ) : ℕ × ℕ × ℕ :=
  let r3 :=
    if 0 != a && 0 != b && 0 != c then 0
    else if 1 != a && 1 != b && 1 != c then 1
    else if 2 != a && 2 != b && 2 != c then 2
    else 3
  let r5 :=
    if 5 != a && 5 != b && 5 != c then 5
    else if 4 != a && 4 != b && 4 != c then 4
    else if 3 != a && 3 != b && 3 != c then 3
    else 2
  let r4 :=
    if 1 != a && 1 != b && 1 != c && 1 != r3 && 1 != r5 then 1
    else if 2 != a && 2 != b && 2 != c && 2 != r3 && 2 != r5 then 2
    else if 3 != a && 3 != b && 3 != c && 3 != r3 && 3 != r5 then 3
    else 4
  (r3, r4, r5)

private lemma rem3Of6_spec : ∀ a b c : Fin 6,
    a ≠ b → a ≠ c → b ≠ c →
    let (r3, r4, r5) := rem3Of6 a.val b.val c.val
    r3 < 6 ∧ r4 < 6 ∧ r5 < 6 ∧
    r3 ≠ a.val ∧ r3 ≠ b.val ∧ r3 ≠ c.val ∧
    r4 ≠ a.val ∧ r4 ≠ b.val ∧ r4 ≠ c.val ∧
    r5 ≠ a.val ∧ r5 ≠ b.val ∧ r5 ≠ c.val ∧
    r3 ≠ r4 ∧ r3 ≠ r5 ∧ r4 ≠ r5 := by
  decide +kernel

private def dot4 (w : ℤ × ℤ × ℤ × ℤ) (vx vy : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ :=
  (w.1 * (vx.1 * vy.1) + w.2.1 * (vx.2.1 * vy.2.1) + w.2.2.1 * (vx.2.2.1 * vy.2.2.1) + w.2.2.2 * (vx.2.2.2 * vy.2.2.2),
   w.1 * (vx.1 * vx.1 + vy.1 * vy.1) + w.2.1 * (vx.2.1 * vx.2.1 + vy.2.1 * vy.2.1) +
   w.2.2.1 * (vx.2.2.1 * vx.2.2.1 + vy.2.2.1 * vy.2.2.1) + w.2.2.2 * (vx.2.2.2 * vx.2.2.2 + vy.2.2.2 * vy.2.2.2))

private def dot4Acc (w vx vy : ℤ × ℤ × ℤ × ℤ) (s d : ℤ) : ℤ × ℤ :=
  match w, vx, vy with
  | (w0, w1, w2, w3), (x0, x1, x2, x3), (y0, y1, y2, y3) =>
    (s + (w0 * (x0 * y0) + w1 * (x1 * y1) + w2 * (x2 * y2) + w3 * (x3 * y3)),
     d + (w0 * (x0 * x0 + y0 * y0) + w1 * (x1 * x1 + y1 * y1) +
          w2 * (x2 * x2 + y2 * y2) + w3 * (x3 * x3 + y3 * y3)))

private lemma dot4Acc_eq (w vx vy : ℤ × ℤ × ℤ × ℤ) (s d : ℤ) :
    dot4Acc w vx vy s d = (s + (dot4 w vx vy).1, d + (dot4 w vx vy).2) := by
  rcases w with ⟨w0, w1, w2, w3⟩
  rcases vx with ⟨x0, x1, x2, x3⟩
  rcases vy with ⟨y0, y1, y2, y3⟩
  rfl

private def mapCol6 (c01 c02 c12 r3 r4 _r5 c : ℕ) : ℕ :=
  if c == c01 then 0
  else if c == c02 then 1
  else if c == c12 then 2
  else if c == r3 then 3
  else if c == r4 then 4
  else 5

private def rainOrdStep6 (w : ℤ × ℤ × ℤ × ℤ) (pack : Cut6 (ℤ × ℤ × ℤ × ℤ))
    (c01 c02 c12 r3 r4 r5 x0 x1 x2 y0 y1 y2 : ℕ) (acc : ℤ × ℤ) : ℤ × ℤ :=
  match acc with
  | (s0, d0) =>
    let m := mapCol6 c01 c02 c12
    match dot4Acc w (Cut6.get pack (m r3 r4 r5 x0) (m r3 r4 r5 x1) (m r3 r4 r5 x2))
                    (Cut6.get pack (m r3 r4 r5 y0) (m r3 r4 r5 y1) (m r3 r4 r5 y2)) 0 0 with
    | (s1, d1) =>
      match dot4Acc w (Cut6.get pack (m r3 r5 r4 x0) (m r3 r5 r4 x1) (m r3 r5 r4 x2))
                      (Cut6.get pack (m r3 r5 r4 y0) (m r3 r5 r4 y1) (m r3 r5 r4 y2)) s1 d1 with
      | (s2, d2) =>
        match dot4Acc w (Cut6.get pack (m r4 r3 r5 x0) (m r4 r3 r5 x1) (m r4 r3 r5 x2))
                        (Cut6.get pack (m r4 r3 r5 y0) (m r4 r3 r5 y1) (m r4 r3 r5 y2)) s2 d2 with
        | (s3, d3) =>
          match dot4Acc w (Cut6.get pack (m r4 r5 r3 x0) (m r4 r5 r3 x1) (m r4 r5 r3 x2))
                          (Cut6.get pack (m r4 r5 r3 y0) (m r4 r5 r3 y1) (m r4 r5 r3 y2)) s3 d3 with
          | (s4, d4) =>
            match dot4Acc w (Cut6.get pack (m r5 r3 r4 x0) (m r5 r3 r4 x1) (m r5 r3 r4 x2))
                            (Cut6.get pack (m r5 r3 r4 y0) (m r5 r3 r4 y1) (m r5 r3 r4 y2)) s4 d4 with
            | (s5, d5) =>
              match dot4Acc w (Cut6.get pack (m r5 r4 r3 x0) (m r5 r4 r3 x1) (m r5 r4 r3 x2))
                              (Cut6.get pack (m r5 r4 r3 y0) (m r5 r4 r3 y1) (m r5 r4 r3 y2)) s5 d5 with
              | (s6, d6) => (s0 + 2 * s6, d0 + d6)

private def rainTriStep6 (w : ℤ × ℤ × ℤ × ℤ) (pack : Cut6 (ℤ × ℤ × ℤ × ℤ))
    (c01 c02 c12 x0 x1 x2 y0 y1 y2 : ℕ) (acc : ℤ × ℤ) : ℤ × ℤ :=
  if c01 == c02 || c01 == c12 || c02 == c12 then acc
  else
    match rem3Of6 c01 c02 c12 with
    | (r3, r4, r5) =>
      let a1 := rainOrdStep6 w pack c01 c02 c12 r3 r4 r5 x0 x1 x2 y0 y1 y2 acc
      let a2 := rainOrdStep6 w pack c02 c01 c12 r3 r4 r5 x0 x2 x1 y0 y2 y1 a1
      let a3 := rainOrdStep6 w pack c01 c12 c02 r3 r4 r5 x1 x0 x2 y1 y0 y2 a2
      let a4 := rainOrdStep6 w pack c12 c01 c02 r3 r4 r5 x1 x2 x0 y1 y2 y0 a3
      let a5 := rainOrdStep6 w pack c02 c12 c01 r3 r4 r5 x2 x0 x1 y2 y0 y1 a4
      rainOrdStep6 w pack c12 c02 c01 r3 r4 r5 x2 x1 x0 y2 y1 y0 a5

def rainEvalPack6 (w : ℤ × ℤ × ℤ × ℤ) (pack : Cut6 (ℤ × ℤ × ℤ × ℤ)) (p : Pat5) : ℤ × ℤ :=
  let t0 := rainTriStep6 w pack p.e0 p.e1 p.e4 p.e2 p.e5 p.e7 p.e3 p.e6 p.e8 (0, 0)
  let t1 := rainTriStep6 w pack p.e0 p.e2 p.e5 p.e1 p.e4 p.e7 p.e3 p.e6 p.e9 t0
  let t2 := rainTriStep6 w pack p.e0 p.e3 p.e6 p.e1 p.e4 p.e8 p.e2 p.e5 p.e9 t1
  let t3 := rainTriStep6 w pack p.e1 p.e2 p.e7 p.e0 p.e4 p.e5 p.e3 p.e8 p.e9 t2
  let t4 := rainTriStep6 w pack p.e1 p.e3 p.e8 p.e0 p.e4 p.e6 p.e2 p.e7 p.e9 t3
  let t5 := rainTriStep6 w pack p.e2 p.e3 p.e9 p.e0 p.e5 p.e6 p.e1 p.e7 p.e8 t4
  let t6 := rainTriStep6 w pack p.e4 p.e5 p.e7 p.e0 p.e1 p.e2 p.e6 p.e8 p.e9 t5
  let t7 := rainTriStep6 w pack p.e4 p.e6 p.e8 p.e0 p.e1 p.e3 p.e5 p.e7 p.e9 t6
  let t8 := rainTriStep6 w pack p.e5 p.e6 p.e9 p.e0 p.e2 p.e3 p.e4 p.e7 p.e8 t7
  rainTriStep6 w pack p.e7 p.e8 p.e9 p.e1 p.e2 p.e3 p.e4 p.e5 p.e6 t8

/-! ### Section 3: Exact Certificate Data (`yRow_Bowtie_m6`, `ws_Bowtie_m6`, `pack_Bowtie_m6`) -/

def yRow_Bowtie_m6 (r1 r2 r3 r4 r5 : ℕ) : Option (Vec7 ℤ) :=
  match r1 with
  | 0 =>
    match r2 with
    | 0 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 288, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨0, -655, 0, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, -655, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨0, -443, 188, 0, 0, 0, 0⟩
          | 2 => some ⟨0, -227, -227, 169, 0, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, -655, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨0, -443, 188, 0, 0, 0, 0⟩
          | 2 => some ⟨0, -227, -227, 169, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, -443, 188, 0, 0, 0, 0⟩
          | 2 => some ⟨968, -278, -155, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, -227, -227, 169, 0, 0, 0⟩
          | 1 => some ⟨968, -278, -155, 0, 0, 0, 0⟩
          | 2 => some ⟨968, -155, -278, 0, 0, 0, 0⟩
          | 3 => some ⟨174, 0, 0, 0, -214, 0, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨285, -35, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨-188, 256, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨105, 0, -13, -56, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨-188, 256, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 195, 31, -16, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨105, 0, -13, -56, 0, 0, 0⟩
          | 1 => some ⟨0, 195, 31, -16, 0, 0, 0⟩
          | 2 => some ⟨0, 96, 266, -313, 0, 0, 0⟩
          | 3 => some ⟨0, 186, -87, -87, -172, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, -89, 0, 0, 0, 0⟩
          | 1 => some ⟨18, -284, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 102, 23, -150, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨18, -284, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨204, -132, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨257, -17, 0, 69, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 102, 23, -150, 0, 0, 0⟩
          | 1 => some ⟨257, -17, 0, 69, 0, 0, 0⟩
          | 2 => some ⟨0, 4, -378, -352, 0, 0, 0⟩
          | 3 => some ⟨250, 27, 0, 0, -273, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨213, -164, 0, 138, 0, 0, 0⟩
          | 1 => some ⟨66, 0, -104, 0, 0, 0, 0⟩
          | 2 => some ⟨32, -114, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 168, -83, 184, -24, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨66, 0, -104, 0, 0, 0, 0⟩
          | 1 => some ⟨32, 0, -43, -115, 0, 0, 0⟩
          | 2 => some ⟨0, 63, -86, -42, 0, 0, 0⟩
          | 3 => some ⟨63, 0, -115, 1, -341, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨32, -114, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 63, -86, -42, 0, 0, 0⟩
          | 2 => some ⟨0, -13, 515, -92, 0, 0, 0⟩
          | 3 => some ⟨-46, 69, 0, 51, -10, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 168, -83, 184, -24, 0, 0⟩
          | 1 => some ⟨63, 0, -115, 1, -341, 0, 0⟩
          | 2 => some ⟨-46, 69, 0, 51, -10, 0, 0⟩
          | 3 => some ⟨-89, 0, -32, 319, 1, 0, 0⟩
          | 4 => some ⟨136, -509, 111, 0, 0, -402, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | 1 =>
    match r2 with
    | 0 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨285, -35, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨-188, 256, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨105, 0, -13, -56, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -89, 0, 0, 0, 0⟩
          | 1 => some ⟨18, -284, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 102, 23, -150, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨213, -164, 0, 138, 0, 0, 0⟩
          | 1 => some ⟨66, 0, -104, 0, 0, 0, 0⟩
          | 2 => some ⟨32, -114, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 168, -83, 184, -24, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨-188, 256, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 195, 31, -16, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨18, -284, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨204, -132, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨257, -17, 0, 69, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨66, 0, -104, 0, 0, 0, 0⟩
          | 1 => some ⟨32, 0, -43, -115, 0, 0, 0⟩
          | 2 => some ⟨0, 63, -86, -42, 0, 0, 0⟩
          | 3 => some ⟨63, 0, -115, 1, -341, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨105, 0, -13, -56, 0, 0, 0⟩
          | 1 => some ⟨0, 195, 31, -16, 0, 0, 0⟩
          | 2 => some ⟨0, 96, 266, -313, 0, 0, 0⟩
          | 3 => some ⟨0, 186, -87, -87, -172, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 102, 23, -150, 0, 0, 0⟩
          | 1 => some ⟨257, -17, 0, 69, 0, 0, 0⟩
          | 2 => some ⟨0, 4, -378, -352, 0, 0, 0⟩
          | 3 => some ⟨250, 27, 0, 0, -273, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨32, -114, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 63, -86, -42, 0, 0, 0⟩
          | 2 => some ⟨0, -13, 515, -92, 0, 0, 0⟩
          | 3 => some ⟨-46, 69, 0, 51, -10, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 168, 184, -83, -24, 0, 0⟩
          | 1 => some ⟨63, 0, 1, -115, -341, 0, 0⟩
          | 2 => some ⟨-89, 0, 319, -32, 1, 0, 0⟩
          | 3 => some ⟨-46, 69, 51, 0, -10, 0, 0⟩
          | 4 => some ⟨136, -509, 0, 111, 0, -402, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨-132, 204, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 32, -43, -115, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨-284, 18, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨256, -188, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 66, -104, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨-17, 257, 0, 69, 0, 0, 0⟩
          | 1 => some ⟨195, 0, 31, -16, 0, 0, 0⟩
          | 2 => some ⟨63, 0, -86, -42, 0, 0, 0⟩
          | 3 => some ⟨0, 63, 1, -115, -341, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨-284, 18, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨256, -188, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 66, -104, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -89, 0, 0, 0, 0⟩
          | 1 => some ⟨-35, 285, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨-164, 213, 0, 138, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨102, 0, 23, -150, 0, 0, 0⟩
          | 1 => some ⟨0, 105, -13, -56, 0, 0, 0⟩
          | 2 => some ⟨-114, 32, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨168, 0, 184, -83, -24, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨-17, 257, 0, 69, 0, 0, 0⟩
          | 1 => some ⟨195, 0, 31, -16, 0, 0, 0⟩
          | 2 => some ⟨63, 0, -86, -42, 0, 0, 0⟩
          | 3 => some ⟨0, 63, 1, -115, -341, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨102, 0, 23, -150, 0, 0, 0⟩
          | 1 => some ⟨0, 105, -13, -56, 0, 0, 0⟩
          | 2 => some ⟨-114, 32, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨168, 0, 184, -83, -24, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4, 0, -378, -352, 0, 0, 0⟩
          | 1 => some ⟨96, 0, 266, -313, 0, 0, 0⟩
          | 2 => some ⟨-13, 0, 515, -92, 0, 0, 0⟩
          | 3 => some ⟨0, -89, 319, -32, 1, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨27, 250, 0, 0, -273, 0, 0⟩
          | 1 => some ⟨186, 0, -87, -87, -172, 0, 0⟩
          | 2 => some ⟨69, -46, 0, 51, -10, 0, 0⟩
          | 3 => some ⟨69, -46, 51, 0, -10, 0, 0⟩
          | 4 => some ⟨-509, 136, 0, 0, 111, -402, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 2 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨218, 0, 0, -84, 0, 0, 0⟩
          | 1 => some ⟨0, 148, -81, 12, 0, 0, 0⟩
          | 2 => some ⟨0, -81, 148, 12, 0, 0, 0⟩
          | 3 => some ⟨44, 65, 65, -12, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 216, -195, -256, 0, 0, 0⟩
          | 1 => some ⟨63, 87, -109, 0, 0, 0, 0⟩
          | 2 => some ⟨15, -179, 15, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 20, 43, -83, -159, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨87, -109, 63, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, 275, 0, 0, 0⟩
          | 2 => some ⟨148, -81, 0, 12, 0, 0, 0⟩
          | 3 => some ⟨-128, 0, 0, 39, -207, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 0, 30, 26, -50, 0, 0⟩
          | 1 => some ⟨0, -128, 0, 39, -207, 0, 0⟩
          | 2 => some ⟨0, -248, 0, 404, -365, 0, 0⟩
          | 3 => some ⟨-122, 0, 216, 169, -172, 0, 0⟩
          | 4 => some ⟨483, 154, -72, 83, 0, -914, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨87, 63, -109, 0, 0, 0, 0⟩
          | 1 => some ⟨148, 0, -81, 12, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, 275, 0, 0, 0⟩
          | 3 => some ⟨-128, 0, 0, 39, -207, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨216, 0, -195, -256, 0, 0, 0⟩
          | 1 => some ⟨0, 218, 0, -84, 0, 0, 0⟩
          | 2 => some ⟨-109, 87, 63, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 30, 26, -50, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨-179, 15, 15, 0, 0, 0, 0⟩
          | 1 => some ⟨-81, 0, 148, 12, 0, 0, 0⟩
          | 2 => some ⟨-81, 148, 0, 12, 0, 0, 0⟩
          | 3 => some ⟨-248, 0, 0, 404, -365, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨20, 0, 43, -83, -159, 0, 0⟩
          | 1 => some ⟨65, 44, 65, -12, 0, 0, 0⟩
          | 2 => some ⟨0, -128, 0, 39, -207, 0, 0⟩
          | 3 => some ⟨0, -122, 216, 169, -172, 0, 0⟩
          | 4 => some ⟨154, 483, -72, 0, 83, -914, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, -195, 216, -256, 0, 0, 0⟩
          | 1 => some ⟨15, 15, -179, 0, 0, 0, 0⟩
          | 2 => some ⟨63, -109, 87, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 43, 20, -83, -159, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨68, 68, 68, 0, 0, 0, 0⟩
          | 1 => some ⟨-195, 0, 216, -256, 0, 0, 0⟩
          | 2 => some ⟨-195, 216, 0, -256, 0, 0, 0⟩
          | 3 => some ⟨0, 55, 55, 0, -107, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨216, -195, 0, -256, 0, 0, 0⟩
          | 1 => some ⟨-109, 63, 87, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 218, -84, 0, 0, 0⟩
          | 3 => some ⟨0, 30, 0, 26, -50, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨55, 0, 55, 0, -107, 0, 0⟩
          | 1 => some ⟨43, 0, 20, -83, -159, 0, 0⟩
          | 2 => some ⟨30, 0, 0, 26, -50, 0, 0⟩
          | 3 => some ⟨6, 6, 81, -42, 0, 0, 0⟩
          | 4 => some ⟨0, 0, 134, 14, 14, -227, 0⟩
          | _ => none
        | _ => none
      | 3 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 30, 0, 26, -50, 0, 0⟩
          | 1 => some ⟨0, 0, -248, 404, -365, 0, 0⟩
          | 2 => some ⟨0, 0, -128, 39, -207, 0, 0⟩
          | 3 => some ⟨-122, 216, 0, 169, -172, 0, 0⟩
          | 4 => some ⟨483, -72, 154, 83, 0, -914, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨55, 55, 0, 0, -107, 0, 0⟩
          | 1 => some ⟨30, 0, 0, 26, -50, 0, 0⟩
          | 2 => some ⟨43, 20, 0, -83, -159, 0, 0⟩
          | 3 => some ⟨6, 81, 6, -42, 0, 0, 0⟩
          | 4 => some ⟨0, 134, 0, 14, 14, -227, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨20, 43, 0, -83, -159, 0, 0⟩
          | 1 => some ⟨0, 0, -128, 39, -207, 0, 0⟩
          | 2 => some ⟨65, 65, 44, -12, 0, 0, 0⟩
          | 3 => some ⟨0, 216, -122, 169, -172, 0, 0⟩
          | 4 => some ⟨154, -72, 483, 0, 83, -914, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨81, 6, 6, -42, 0, 0, 0⟩
          | 1 => some ⟨216, -122, 0, 169, -172, 0, 0⟩
          | 2 => some ⟨216, 0, -122, 169, -172, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 94, -294, 0, 0⟩
          | 4 => some ⟨168, 57, 57, 0, -246, -44, 0⟩
          | _ => none
        | 4 =>
          match r5 with
          | 0 => some ⟨134, 0, 0, 14, 14, -227, 0⟩
          | 1 => some ⟨-72, 483, 154, 83, 0, -914, 0⟩
          | 2 => some ⟨-72, 154, 483, 0, 83, -914, 0⟩
          | 3 => some ⟨57, 168, 57, 0, -246, -44, 0⟩
          | 4 => some ⟨57, 57, 168, -246, 0, -44, 0⟩
          | 5 => some ⟨0, 0, 0, 177, 177, 177, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

def ws_Bowtie_m6 : ℤ × ℤ × ℤ × ℤ := (92, 55, 36, 110)

def pack_Bowtie_m6 : Cut6 (ℤ × ℤ × ℤ × ℤ) := ⟨
  ⟨
    ⟨(0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0)⟩,
    ⟨(0,0,0,0), (1,1,0,1), (0,0,0,1), (0,0,1,0), (0,0,0,0), (0,0,-1,0)⟩,
    ⟨(1,-1,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0)⟩,
    ⟨(0,-1,0,1), (0,0,0,1), (0,0,0,0), (0,0,1,0), (-1,0,0,-1), (-1,0,0,-1)⟩,
    ⟨(0,-1,0,1), (0,0,0,1), (0,0,0,0), (-1,0,0,-1), (0,0,0,0), (-1,0,0,-1)⟩,
    ⟨(0,-1,0,1), (0,0,0,1), (0,0,0,0), (-1,0,0,-1), (-1,0,0,-1), (0,0,-1,0)⟩
  ⟩,
  ⟨
    ⟨(1,1,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0)⟩,
    ⟨(0,0,0,0), (0,0,0,0), (1,0,0,1), (0,0,0,0), (0,0,0,0), (0,0,0,0)⟩,
    ⟨(0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0)⟩,
    ⟨(0,0,1,1), (0,0,0,0), (0,1,0,0), (0,0,1,-1), (-1,0,0,0), (-1,0,0,0)⟩,
    ⟨(0,0,0,1), (0,0,0,0), (0,1,0,0), (-1,0,0,0), (0,0,0,-1), (-1,0,0,0)⟩,
    ⟨(0,0,-1,1), (0,0,0,0), (0,1,0,0), (-1,0,0,0), (-1,0,0,0), (0,0,-1,-1)⟩
  ⟩,
  ⟨
    ⟨(0,0,0,0), (0,0,0,-1), (1,-1,0,-1), (0,0,1,0), (0,0,0,0), (0,0,-1,0)⟩,
    ⟨(0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0)⟩,
    ⟨(0,0,0,0), (1,0,0,-1), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0)⟩,
    ⟨(0,0,0,0), (0,0,1,1), (0,-1,0,1), (0,1,1,0), (0,0,-1,0), (0,0,0,0)⟩,
    ⟨(0,0,0,0), (0,0,0,1), (0,-1,0,1), (0,0,-1,0), (0,1,0,0), (0,0,1,0)⟩,
    ⟨(0,0,0,0), (0,0,-1,1), (0,-1,0,1), (0,0,0,0), (0,0,1,0), (0,1,-1,0)⟩
  ⟩,
  ⟨
    ⟨(0,1,0,-1), (0,0,0,0), (0,0,0,-1), (0,0,1,0), (-1,0,0,1), (-1,0,0,1)⟩,
    ⟨(0,0,0,0), (0,1,0,-1), (0,0,1,-1), (0,-1,1,0), (0,0,-1,0), (0,0,0,0)⟩,
    ⟨(0,0,1,-1), (0,-1,0,0), (0,0,0,0), (0,0,1,1), (-1,0,0,0), (-1,0,0,0)⟩,
    ⟨(0,0,1,0), (0,-1,1,-1), (0,1,1,1), (2,0,-2,0), (0,0,0,0), (0,0,0,0)⟩,
    ⟨(0,0,-1,0), (-1,0,0,0), (-1,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0)⟩,
    ⟨(0,0,0,0), (-1,0,0,0), (-1,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0)⟩
  ⟩,
  ⟨
    ⟨(0,1,0,-1), (0,0,0,0), (0,0,0,-1), (-1,0,0,1), (0,0,0,0), (-1,0,0,1)⟩,
    ⟨(0,0,0,0), (0,1,0,-1), (0,0,0,-1), (0,0,-1,0), (0,-1,0,0), (0,0,1,0)⟩,
    ⟨(0,0,0,-1), (0,-1,0,0), (0,0,0,0), (-1,0,0,0), (0,0,0,1), (-1,0,0,0)⟩,
    ⟨(0,0,-1,0), (-1,0,0,0), (-1,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0)⟩,
    ⟨(0,0,0,0), (0,-1,0,-1), (0,1,0,1), (0,0,0,0), (2,0,0,0), (0,0,0,0)⟩,
    ⟨(0,0,1,0), (-1,0,0,0), (-1,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0)⟩
  ⟩,
  ⟨
    ⟨(0,1,0,-1), (0,0,0,0), (0,0,0,-1), (-1,0,0,1), (-1,0,0,1), (0,0,-1,0)⟩,
    ⟨(0,0,0,0), (0,1,0,-1), (0,0,-1,-1), (0,0,0,0), (0,0,1,0), (0,-1,-1,0)⟩,
    ⟨(0,0,-1,-1), (0,-1,0,0), (0,0,0,0), (-1,0,0,0), (-1,0,0,0), (0,0,-1,1)⟩,
    ⟨(0,0,0,0), (-1,0,0,0), (-1,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0)⟩,
    ⟨(0,0,1,0), (-1,0,0,0), (-1,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0)⟩,
    ⟨(0,0,-1,0), (0,-1,-1,-1), (0,1,-1,1), (0,0,0,0), (0,0,0,0), (2,0,2,0)⟩
  ⟩
⟩

private lemma cert_Bowtie_m6_yS3 : checkYRowS3 yRow_Bowtie_m6 = true := by decide +kernel

private def bowtie_m6_ok (p : Pat5) : Bool :=
  if patHasBowtieFast p then true
  else
    match balAB20Fast 6 yRow_Bowtie_m6 p, rainEvalPack6 ws_Bowtie_m6 pack_Bowtie_m6 p with
    | (a, b), (s, d) =>
      let gap6 := 6 * a - s
      let e4_6 := 6 * b + d
      let e4pos := if e4_6 > 0 then e4_6 else 0
      if patIsW33Fast p then
        decide (-(3 * (6 * 57600 : ℤ)) ≤ 3 * gap6 - e4pos)
      else
        decide ((3 * (6 * 38 : ℤ)) ≤ 3 * gap6 - e4pos)

private def pat5TreeToList : Pat5Tree → List Pat5
  | .leaf => []
  | .node p l r => p :: (pat5TreeToList l ++ pat5TreeToList r)

private lemma pat5Tree_all_eq_toList_all (f : Pat5 → Bool) :
    ∀ t : Pat5Tree, t.all f = (pat5TreeToList t).all f
  | .leaf => rfl
  | .node p l r => by
    change (f p && l.all f && r.all f) = (p :: (pat5TreeToList l ++ pat5TreeToList r)).all f
    rw [List.all_cons, List.all_append, pat5Tree_all_eq_toList_all f l, pat5Tree_all_eq_toList_all f r]
    cases f p <;> cases (pat5TreeToList l).all f <;> cases (pat5TreeToList r).all f <;> rfl

private lemma list_all_drop_step {α : Type*} {f : α → Bool} (n k : ℕ) (l : List α)
    (h1 : ((l.drop n).take k).all f = true) (h2 : (l.drop (n + k)).all f = true) :
    (l.drop n).all f = true := by
  rw [← List.take_append_drop k (l.drop n), List.all_append, h1, List.drop_drop, h2]; rfl

private lemma list_all_drop_end {α : Type*} {f : α → Bool} (n : ℕ) (l : List α)
    (hle : l.length ≤ n) : (l.drop n).all f = true := by
  rw [List.drop_eq_nil_of_le hle]; rfl

private lemma pat5Tree_all_of_chunks32 (t : Pat5Tree) (f : Pat5 → Bool)
    (h0 : (((pat5TreeToList t).drop 0).take 32).all f = true)
    (h1 : (((pat5TreeToList t).drop 32).take 32).all f = true)
    (h2 : (((pat5TreeToList t).drop 64).take 32).all f = true)
    (h3 : (((pat5TreeToList t).drop 96).take 32).all f = true)
    (h4 : (((pat5TreeToList t).drop 128).take 32).all f = true)
    (h5 : (((pat5TreeToList t).drop 160).take 32).all f = true)
    (h6 : (((pat5TreeToList t).drop 192).take 32).all f = true)
    (h7 : (((pat5TreeToList t).drop 224).take 32).all f = true)
    (h8 : (((pat5TreeToList t).drop 256).take 32).all f = true)
    (h9 : (((pat5TreeToList t).drop 288).take 32).all f = true)
    (hend : (pat5TreeToList t).length ≤ 320) : t.all f = true := by
  rw [pat5Tree_all_eq_toList_all]
  let l := pat5TreeToList t
  have d10 : (l.drop 320).all f = true := list_all_drop_end 320 l hend
  have d9 := list_all_drop_step 288 32 l h9 d10
  have d8 := list_all_drop_step 256 32 l h8 d9
  have d7 := list_all_drop_step 224 32 l h7 d8
  have d6 := list_all_drop_step 192 32 l h6 d7
  have d5 := list_all_drop_step 160 32 l h5 d6
  have d4 := list_all_drop_step 128 32 l h4 d5
  have d3 := list_all_drop_step 96 32 l h3 d4
  have d2 := list_all_drop_step 64 32 l h2 d3
  have d1 := list_all_drop_step 32 32 l h1 d2
  have d0 := list_all_drop_step 0 32 l h0 d1
  simpa [l] using d0

private lemma bowtie_m6_q0_c0 : (((pat5TreeToList orbitsTree6_q0).drop 0).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q0_c1 : (((pat5TreeToList orbitsTree6_q0).drop 32).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q0_c2 : (((pat5TreeToList orbitsTree6_q0).drop 64).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q0_c3 : (((pat5TreeToList orbitsTree6_q0).drop 96).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q0_c4 : (((pat5TreeToList orbitsTree6_q0).drop 128).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q0_c5 : (((pat5TreeToList orbitsTree6_q0).drop 160).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q0_c6 : (((pat5TreeToList orbitsTree6_q0).drop 192).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q0_c7 : (((pat5TreeToList orbitsTree6_q0).drop 224).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q0_c8 : (((pat5TreeToList orbitsTree6_q0).drop 256).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q0_c9 : (((pat5TreeToList orbitsTree6_q0).drop 288).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q0 : orbitsTree6_q0.all bowtie_m6_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree6_q0 bowtie_m6_ok
    bowtie_m6_q0_c0 bowtie_m6_q0_c1 bowtie_m6_q0_c2 bowtie_m6_q0_c3 bowtie_m6_q0_c4
    bowtie_m6_q0_c5 bowtie_m6_q0_c6 bowtie_m6_q0_c7 bowtie_m6_q0_c8 bowtie_m6_q0_c9
    (by decide +kernel)

private lemma bowtie_m6_q1_c0 : (((pat5TreeToList orbitsTree6_q1).drop 0).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q1_c1 : (((pat5TreeToList orbitsTree6_q1).drop 32).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q1_c2 : (((pat5TreeToList orbitsTree6_q1).drop 64).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q1_c3 : (((pat5TreeToList orbitsTree6_q1).drop 96).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q1_c4 : (((pat5TreeToList orbitsTree6_q1).drop 128).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q1_c5 : (((pat5TreeToList orbitsTree6_q1).drop 160).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q1_c6 : (((pat5TreeToList orbitsTree6_q1).drop 192).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q1_c7 : (((pat5TreeToList orbitsTree6_q1).drop 224).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q1_c8 : (((pat5TreeToList orbitsTree6_q1).drop 256).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q1_c9 : (((pat5TreeToList orbitsTree6_q1).drop 288).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q1 : orbitsTree6_q1.all bowtie_m6_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree6_q1 bowtie_m6_ok
    bowtie_m6_q1_c0 bowtie_m6_q1_c1 bowtie_m6_q1_c2 bowtie_m6_q1_c3 bowtie_m6_q1_c4
    bowtie_m6_q1_c5 bowtie_m6_q1_c6 bowtie_m6_q1_c7 bowtie_m6_q1_c8 bowtie_m6_q1_c9
    (by decide +kernel)

private lemma bowtie_m6_q2_c0 : (((pat5TreeToList orbitsTree6_q2).drop 0).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q2_c1 : (((pat5TreeToList orbitsTree6_q2).drop 32).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q2_c2 : (((pat5TreeToList orbitsTree6_q2).drop 64).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q2_c3 : (((pat5TreeToList orbitsTree6_q2).drop 96).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q2_c4 : (((pat5TreeToList orbitsTree6_q2).drop 128).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q2_c5 : (((pat5TreeToList orbitsTree6_q2).drop 160).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q2_c6 : (((pat5TreeToList orbitsTree6_q2).drop 192).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q2_c7 : (((pat5TreeToList orbitsTree6_q2).drop 224).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q2_c8 : (((pat5TreeToList orbitsTree6_q2).drop 256).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q2_c9 : (((pat5TreeToList orbitsTree6_q2).drop 288).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q2 : orbitsTree6_q2.all bowtie_m6_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree6_q2 bowtie_m6_ok
    bowtie_m6_q2_c0 bowtie_m6_q2_c1 bowtie_m6_q2_c2 bowtie_m6_q2_c3 bowtie_m6_q2_c4
    bowtie_m6_q2_c5 bowtie_m6_q2_c6 bowtie_m6_q2_c7 bowtie_m6_q2_c8 bowtie_m6_q2_c9
    (by decide +kernel)

private lemma bowtie_m6_q3_c0 : (((pat5TreeToList orbitsTree6_q3).drop 0).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q3_c1 : (((pat5TreeToList orbitsTree6_q3).drop 32).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q3_c2 : (((pat5TreeToList orbitsTree6_q3).drop 64).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q3_c3 : (((pat5TreeToList orbitsTree6_q3).drop 96).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q3_c4 : (((pat5TreeToList orbitsTree6_q3).drop 128).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q3_c5 : (((pat5TreeToList orbitsTree6_q3).drop 160).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q3_c6 : (((pat5TreeToList orbitsTree6_q3).drop 192).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q3_c7 : (((pat5TreeToList orbitsTree6_q3).drop 224).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q3_c8 : (((pat5TreeToList orbitsTree6_q3).drop 256).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q3_c9 : (((pat5TreeToList orbitsTree6_q3).drop 288).take 32).all bowtie_m6_ok = true := by decide +kernel
private lemma bowtie_m6_q3 : orbitsTree6_q3.all bowtie_m6_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree6_q3 bowtie_m6_ok
    bowtie_m6_q3_c0 bowtie_m6_q3_c1 bowtie_m6_q3_c2 bowtie_m6_q3_c3 bowtie_m6_q3_c4
    bowtie_m6_q3_c5 bowtie_m6_q3_c6 bowtie_m6_q3_c7 bowtie_m6_q3_c8 bowtie_m6_q3_c9
    (by decide +kernel)
private lemma bowtie_m6_sp :
    bowtie_m6_ok orbitsTree6_r = true ∧
    bowtie_m6_ok orbitsTree6_rL = true ∧
    bowtie_m6_ok orbitsTree6_rR = true := by decide +kernel

private lemma bowtie_m6_check : orbitsTree6.all bowtie_m6_ok = true :=
  orbitsTree6_all_of_quarters bowtie_m6_q0 bowtie_m6_q1 bowtie_m6_q2 bowtie_m6_q3
    bowtie_m6_sp.1 bowtie_m6_sp.2.1 bowtie_m6_sp.2.2

/-- Helper equating one `rainOrdStep6` term to the weighted sum of `v3S5One`/`v3D4One` over the 4 cuts. -/
private lemma rainOrdStep6_eq (w : ℤ × ℤ × ℤ × ℤ) (pack : Cut6 (ℤ × ℤ × ℤ × ℤ))
    (c01 c02 c12 x0 x1 x2 y0 y1 y2 : Fin 6) (hne : c01 ≠ c02 ∧ c01 ≠ c12 ∧ c02 ≠ c12) (acc : ℤ × ℤ) :
    let rr := rem3Of6 c01.val c02.val c12.val
    let ws : Fin 4 → ℤ := fun k => match k with | 0 => w.1 | 1 => w.2.1 | 2 => w.2.2.1 | 3 => w.2.2.2
    let fS := fun (φ : Equiv.Perm (Fin 6)) =>
      if rainMatch6 c01 c02 c12 φ then
        ∑ k : Fin 4, ws k * (vCut6Of4 pack k (φ x0) (φ x1) (φ x2) * vCut6Of4 pack k (φ y0) (φ y1) (φ y2))
      else 0
    let fD := fun (φ : Equiv.Perm (Fin 6)) =>
      if rainMatch6 c01 c02 c12 φ then
        ∑ k : Fin 4, ws k * (vCut6Of4 pack k (φ x0) (φ x1) (φ x2) ^ 2 + vCut6Of4 pack k (φ y0) (φ y1) (φ y2) ^ 2)
      else 0
    rainOrdStep6 w pack c01.val c02.val c12.val rr.1 rr.2.1 rr.2.2 x0.val x1.val x2.val y0.val y1.val y2.val acc =
    (acc.1 + 2 * ∑ φ : Equiv.Perm (Fin 6), fS φ, acc.2 + ∑ φ : Equiv.Perm (Fin 6), fD φ) := by
  intro rr ws fS fD
  have hs := rem3Of6_spec c01 c02 c12 hne.1 hne.2.1 hne.2.2
  let r3 : Fin 6 := ⟨rr.1, hs.1⟩
  let r4 : Fin 6 := ⟨rr.2.1, hs.2.1⟩
  let r5 : Fin 6 := ⟨rr.2.2, hs.2.2.1⟩
  have hr3 : r3 ≠ c01 ∧ r3 ≠ c02 ∧ r3 ≠ c12 :=
    ⟨Fin.ne_of_val_ne hs.2.2.2.1, Fin.ne_of_val_ne hs.2.2.2.2.1, Fin.ne_of_val_ne hs.2.2.2.2.2.1⟩
  have hr4 : r4 ≠ c01 ∧ r4 ≠ c02 ∧ r4 ≠ c12 :=
    ⟨Fin.ne_of_val_ne hs.2.2.2.2.2.2.1, Fin.ne_of_val_ne hs.2.2.2.2.2.2.2.1, Fin.ne_of_val_ne hs.2.2.2.2.2.2.2.2.1⟩
  have hr5 : r5 ≠ c01 ∧ r5 ≠ c02 ∧ r5 ≠ c12 :=
    ⟨Fin.ne_of_val_ne hs.2.2.2.2.2.2.2.2.2.1, Fin.ne_of_val_ne hs.2.2.2.2.2.2.2.2.2.2.1, Fin.ne_of_val_ne hs.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have h34 : r3 ≠ r4 := Fin.ne_of_val_ne hs.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h35 : r3 ≠ r5 := Fin.ne_of_val_ne hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h45 : r4 ≠ r5 := Fin.ne_of_val_ne hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hfin6_cov : ∀ (a0 a1 a2 a3 a4 a5 : Fin 6),
      a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a0 ≠ a4 → a0 ≠ a5 →
      a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a1 ≠ a5 →
      a2 ≠ a3 → a2 ≠ a4 → a2 ≠ a5 →
      a3 ≠ a4 → a3 ≠ a5 → a4 ≠ a5 →
      ∀ z : Fin 6, z = a0 ∨ z = a1 ∨ z = a2 ∨ z = a3 ∨ z = a4 ∨ z = a5 := by
    intro a0 a1 a2 a3 a4 a5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34' h35' h45' z
    let S : Finset (Fin 6) := {a0, a1, a2, a3, a4, a5}
    have hc : S.card = 6 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, h04, h05]),
          Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15]),
          Finset.card_insert_of_notMem (by simp [h23, h24, h25]),
          Finset.card_insert_of_notMem (by simp [h34', h35']),
          Finset.card_insert_of_notMem (by simp [h45']),
          Finset.card_singleton]
    have hu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hc)
    have hz : z ∈ S := hu ▸ Finset.mem_univ z
    simpa [S] using hz
  have mkP : ∀ (s3 s4 s5 : Fin 6),
      s3 ≠ c01 ∧ s3 ≠ c02 ∧ s3 ≠ c12 → s4 ≠ c01 ∧ s4 ≠ c02 ∧ s4 ≠ c12 →
      s5 ≠ c01 ∧ s5 ≠ c02 ∧ s5 ≠ c12 → s3 ≠ s4 → s3 ≠ s5 → s4 ≠ s5 →
      ∃ φ : Equiv.Perm (Fin 6), rainMatch6 c01 c02 c12 φ ∧
        ∀ z : Fin 6, (φ z).val = mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val z.val := by
    intro s3 s4 s5 hs3 hs4 hs5 h34' h35' h45'
    have hcov := hfin6_cov c01 c02 c12 s3 s4 s5
      hne.1 hne.2.1 hs3.1.symm hs4.1.symm hs5.1.symm
      hne.2.2 hs3.2.1.symm hs4.2.1.symm hs5.2.1.symm
      hs3.2.2.symm hs4.2.2.symm hs5.2.2.symm
      h34' h35' h45'
    let fn : Fin 6 → Fin 6 := fun z =>
      if z = c01 then 0 else if z = c02 then 1 else if z = c12 then 2
      else if z = s3 then 3 else if z = s4 then 4 else 5
    have hfn_val :
        fn c01 = 0 ∧ fn c02 = 1 ∧ fn c12 = 2 ∧ fn s3 = 3 ∧ fn s4 = 4 ∧ fn s5 = 5 := by
      refine ⟨by simp [fn],
              by simp [fn, hne.1.symm],
              by simp [fn, hne.2.1.symm, hne.2.2.symm],
              by simp [fn, hs3.1, hs3.2.1, hs3.2.2],
              by simp [fn, hs4.1, hs4.2.1, hs4.2.2, h34'.symm],
              by simp [fn, hs5.1, hs5.2.1, hs5.2.2, h35'.symm, h45'.symm]⟩
    have hfn_inj : Function.Injective fn := fun a b hab => by
      rcases hcov a with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hcov b with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | (simp only [hfn_val] at hab; exact absurd hab (by decide))
    let φ := Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hfn_inj)
    refine ⟨φ, ⟨hfn_val.1, hfn_val.2.1, hfn_val.2.2.1⟩, fun z => ?_⟩
    have hmv :
        mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val c01.val = 0 ∧
        mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val c02.val = 1 ∧
        mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val c12.val = 2 ∧
        mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val s3.val = 3 ∧
        mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val s4.val = 4 ∧
        mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val s5.val = 5 := by
      refine ⟨by simp [mapCol6],
              by simp [mapCol6, Fin.val_ne_of_ne hne.1.symm],
              by simp [mapCol6, Fin.val_ne_of_ne hne.2.1.symm, Fin.val_ne_of_ne hne.2.2.symm],
              by simp [mapCol6, Fin.val_ne_of_ne hs3.1, Fin.val_ne_of_ne hs3.2.1, Fin.val_ne_of_ne hs3.2.2],
              by simp [mapCol6, Fin.val_ne_of_ne hs4.1, Fin.val_ne_of_ne hs4.2.1, Fin.val_ne_of_ne hs4.2.2, Fin.val_ne_of_ne h34'.symm],
              by simp [mapCol6, Fin.val_ne_of_ne hs5.1, Fin.val_ne_of_ne hs5.2.1, Fin.val_ne_of_ne hs5.2.2, Fin.val_ne_of_ne h35'.symm, Fin.val_ne_of_ne h45'.symm]⟩
    change (fn z).val = _
    rcases hcov z with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [hfn_val, hmv] <;> rfl
  rcases mkP r3 r4 r5 hr3 hr4 hr5 h34 h35 h45 with ⟨p1, hp1, hv1⟩
  rcases mkP r3 r5 r4 hr3 hr5 hr4 h35 h34 h45.symm with ⟨p2, hp2, hv2⟩
  rcases mkP r4 r3 r5 hr4 hr3 hr5 h34.symm h45 h35 with ⟨p3, hp3, hv3⟩
  rcases mkP r4 r5 r3 hr4 hr5 hr3 h45 h34.symm h35.symm with ⟨p4, hp4, hv4⟩
  rcases mkP r5 r3 r4 hr5 hr3 hr4 h35.symm h45.symm h34 with ⟨p5, hp5, hv5⟩
  rcases mkP r5 r4 r3 hr5 hr4 hr3 h45.symm h35.symm h34.symm with ⟨p6, hp6, hv6⟩
  have hcov := hfin6_cov c01 c02 c12 r3 r4 r5
    hne.1 hne.2.1 hr3.1.symm hr4.1.symm hr5.1.symm
    hne.2.2 hr3.2.1.symm hr4.2.1.symm hr5.2.1.symm
    hr3.2.2.symm hr4.2.2.symm hr5.2.2.symm
    h34 h35 h45
  have hmap_eq : ∀ (φ q : Equiv.Perm (Fin 6)) (h0 : φ c01 = 0) (h1 : φ c02 = 1) (h2 : φ c12 = 2)
      (s3 s4 s5 : Fin 6) (hs3 : s3 ≠ c01 ∧ s3 ≠ c02 ∧ s3 ≠ c12) (hs4 : s4 ≠ c01 ∧ s4 ≠ c02 ∧ s4 ≠ c12)
      (hs5 : s5 ≠ c01 ∧ s5 ≠ c02 ∧ s5 ≠ c12) (h34' : s3 ≠ s4) (h35' : s3 ≠ s5) (h45' : s4 ≠ s5)
      (e3' : φ s3 = 3) (e4' : φ s4 = 4) (e5' : φ s5 = 5)
      (hq : ∀ z : Fin 6, (q z).val = mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val z.val),
      φ = q := by
    intro φ q h0 h1 h2 s3 s4 s5 hs3 hs4 hs5 h34' h35' h45' e3' e4' e5' hq
    have hcov' := hfin6_cov c01 c02 c12 s3 s4 s5
      hne.1 hne.2.1 hs3.1.symm hs4.1.symm hs5.1.symm
      hne.2.2 hs3.2.1.symm hs4.2.1.symm hs5.2.1.symm
      hs3.2.2.symm hs4.2.2.symm hs5.2.2.symm
      h34' h35' h45'
    ext z; rw [hq z]
    rcases hcov' z with rfl|rfl|rfl|rfl|rfl|rfl
    · simp [h0, mapCol6]
    · simp [h1, mapCol6, Fin.val_ne_of_ne hne.1.symm]
    · simp [h2, mapCol6, Fin.val_ne_of_ne hne.2.1.symm, Fin.val_ne_of_ne hne.2.2.symm]
    · simp [e3', mapCol6, Fin.val_ne_of_ne hs3.1, Fin.val_ne_of_ne hs3.2.1, Fin.val_ne_of_ne hs3.2.2]
    · simp [e4', mapCol6, Fin.val_ne_of_ne hs4.1, Fin.val_ne_of_ne hs4.2.1, Fin.val_ne_of_ne hs4.2.2, Fin.val_ne_of_ne h34'.symm]
    · simp [e5', mapCol6, Fin.val_ne_of_ne hs5.1, Fin.val_ne_of_ne hs5.2.1, Fin.val_ne_of_ne hs5.2.2, Fin.val_ne_of_ne h35'.symm, Fin.val_ne_of_ne h45'.symm]
  have hfilt_eq : Finset.univ.filter (rainMatch6 c01 c02 c12) = {p1, p2, p3, p4, p5, p6} := by
    ext φ; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro ⟨h0, h1, h2⟩
      have hrem : ∀ z ∈ ({r3, r4, r5} : Finset (Fin 6)), φ z ∈ ({3, 4, 5} : Finset (Fin 6)) := by
        intro z hz
        have hzn : z ≠ c01 ∧ z ≠ c02 ∧ z ≠ c12 := by
          simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl|rfl|rfl <;> assumption
        have n0 : φ z ≠ 0 := fun e => hzn.1 (φ.injective (e.trans h0.symm))
        have n1 : φ z ≠ 1 := fun e => hzn.2.1 (φ.injective (e.trans h1.symm))
        have n2 : φ z ≠ 2 := fun e => hzn.2.2 (φ.injective (e.trans h2.symm))
        have := (φ z).isLt; simp only [mem_insert, mem_singleton, Fin.ext_iff] at n0 n1 n2 ⊢; omega
      have e3 := hrem r3 (by simp); have e4 := hrem r4 (by simp); have e5 := hrem r5 (by simp)
      have n34 := φ.injective.ne h34; have n35 := φ.injective.ne h35; have n45 := φ.injective.ne h45
      simp only [mem_insert, mem_singleton] at e3 e4 e5
      rcases e3 with e3|e3|e3 <;> rcases e4 with e4|e4|e4 <;> rcases e5 with e5|e5|e5 <;>
        try (first | exact absurd (e3.trans e4.symm) n34 | exact absurd (e3.trans e5.symm) n35 | exact absurd (e4.trans e5.symm) n45)
      · exact Or.inl (hmap_eq φ p1 h0 h1 h2 r3 r4 r5 hr3 hr4 hr5 h34 h35 h45 e3 e4 e5 hv1)
      · exact Or.inr (Or.inl (hmap_eq φ p2 h0 h1 h2 r3 r5 r4 hr3 hr5 hr4 h35 h34 h45.symm e3 e5 e4 hv2))
      · exact Or.inr (Or.inr (Or.inl (hmap_eq φ p3 h0 h1 h2 r4 r3 r5 hr4 hr3 hr5 h34.symm h45 h35 e4 e3 e5 hv3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmap_eq φ p5 h0 h1 h2 r5 r3 r4 hr5 hr3 hr4 h35.symm h45.symm h34 e5 e3 e4 hv5)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hmap_eq φ p4 h0 h1 h2 r4 r5 r3 hr4 hr5 hr3 h45 h34.symm h35.symm e4 e5 e3 hv4))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmap_eq φ p6 h0 h1 h2 r5 r4 r3 hr5 hr4 hr3 h45.symm h35.symm h34.symm e5 e4 e3 hv6)))))
    · rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption
  have hpd : p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p1 ≠ p5 ∧ p1 ≠ p6 ∧
             p2 ≠ p3 ∧ p2 ≠ p4 ∧ p2 ≠ p5 ∧ p2 ≠ p6 ∧
             p3 ≠ p4 ∧ p3 ≠ p5 ∧ p3 ≠ p6 ∧ p4 ≠ p5 ∧ p4 ≠ p6 ∧ p5 ≠ p6 := by
    have chk : ∀ (q1 q2 : Equiv.Perm (Fin 6)), ((q1 r3).val ≠ (q2 r3).val ∨ (q1 r4).val ≠ (q2 r4).val) → q1 ≠ q2 :=
      fun q1 q2 h e => by rcases h with h | h <;> exact h (by rw [e])
    have hval_chk : ∀ (q : Equiv.Perm (Fin 6)) (s3 s4 s5 : Fin 6),
        s3 ≠ c01 ∧ s3 ≠ c02 ∧ s3 ≠ c12 → s4 ≠ c01 ∧ s4 ≠ c02 ∧ s4 ≠ c12 →
        s5 ≠ c01 ∧ s5 ≠ c02 ∧ s5 ≠ c12 → s3 ≠ s4 → s3 ≠ s5 → s4 ≠ s5 →
        (∀ z : Fin 6, (q z).val = mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val z.val) →
        (q s3).val = 3 ∧ (q s4).val = 4 ∧ (q s5).val = 5 := by
      intro q s3 s4 s5 hs3 hs4 hs5 h34' h35' h45' hq
      exact ⟨by rw [hq s3]; simp [mapCol6, Fin.val_ne_of_ne hs3.1, Fin.val_ne_of_ne hs3.2.1, Fin.val_ne_of_ne hs3.2.2],
             by rw [hq s4]; simp [mapCol6, Fin.val_ne_of_ne hs4.1, Fin.val_ne_of_ne hs4.2.1, Fin.val_ne_of_ne hs4.2.2, Fin.val_ne_of_ne h34'.symm],
             by rw [hq s5]; simp [mapCol6, Fin.val_ne_of_ne hs5.1, Fin.val_ne_of_ne hs5.2.1, Fin.val_ne_of_ne hs5.2.2, Fin.val_ne_of_ne h35'.symm, Fin.val_ne_of_ne h45'.symm]⟩
    have c1 := hval_chk p1 r3 r4 r5 hr3 hr4 hr5 h34 h35 h45 hv1
    have c2 := hval_chk p2 r3 r5 r4 hr3 hr5 hr4 h35 h34 h45.symm hv2
    have c3 := hval_chk p3 r4 r3 r5 hr4 hr3 hr5 h34.symm h45 h35 hv3
    have c4 := hval_chk p4 r4 r5 r3 hr4 hr5 hr3 h45 h34.symm h35.symm hv4
    have c5 := hval_chk p5 r5 r3 r4 hr5 hr3 hr4 h35.symm h45.symm h34 hv5
    have c6 := hval_chk p6 r5 r4 r3 hr5 hr4 hr3 h45.symm h35.symm h34.symm hv6
    refine ⟨chk _ _ (Or.inr (by omega)), chk _ _ (Or.inl (by omega)), chk _ _ (Or.inl (by omega)),
            chk _ _ (Or.inl (by omega)), chk _ _ (Or.inl (by omega)), chk _ _ (Or.inl (by omega)),
            chk _ _ (Or.inl (by omega)), chk _ _ (Or.inl (by omega)), chk _ _ (Or.inl (by omega)),
            chk _ _ (Or.inl (by omega)), chk _ _ (Or.inr (by omega)), chk _ _ (Or.inl (by omega)),
            chk _ _ (Or.inl (by omega)), chk _ _ (Or.inr (by omega)), chk _ _ (Or.inr (by omega))⟩
  have heval_S : ∀ φ : Equiv.Perm (Fin 6), rainMatch6 c01 c02 c12 φ →
      ∀ (s3 s4 s5 : Fin 6), (∀ z : Fin 6, (φ z).val = mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val z.val) →
      fS φ = (dot4 w (Cut6.get pack (mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val x0.val)
                                    (mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val x1.val)
                                    (mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val x2.val))
                     (Cut6.get pack (mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val y0.val)
                                    (mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val y1.val)
                                    (mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val y2.val))).1 := by
    intro φ hφ s3 s4 s5 hv
    simp only [fS, if_pos hφ, Fin.sum_univ_four, vCut6Of4, dot4, ws, hv]
  have heval_D : ∀ φ : Equiv.Perm (Fin 6), rainMatch6 c01 c02 c12 φ →
      ∀ (s3 s4 s5 : Fin 6), (∀ z : Fin 6, (φ z).val = mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val z.val) →
      fD φ = (dot4 w (Cut6.get pack (mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val x0.val)
                                    (mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val x1.val)
                                    (mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val x2.val))
                     (Cut6.get pack (mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val y0.val)
                                    (mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val y1.val)
                                    (mapCol6 c01.val c02.val c12.val s3.val s4.val s5.val y2.val))).2 := by
    intro φ hφ s3 s4 s5 hv
    simp only [fD, if_pos hφ, Fin.sum_univ_four, vCut6Of4, dot4, ws, hv, sq]
  have hS_sum : ∑ φ : Equiv.Perm (Fin 6), fS φ =
      ∑ φ ∈ Finset.univ.filter (rainMatch6 c01 c02 c12), fS φ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun φ _ => ?_
    dsimp only [fS]; split_ifs <;> rfl
  have hD_sum : ∑ φ : Equiv.Perm (Fin 6), fD φ =
      ∑ φ ∈ Finset.univ.filter (rainMatch6 c01 c02 c12), fD φ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun φ _ => ?_
    dsimp only [fD]; split_ifs <;> rfl
  rw [hS_sum, hD_sum, hfilt_eq]
  simp only [Finset.sum_insert, Finset.sum_singleton, mem_insert, mem_singleton, hpd, or_self, not_false_eq_true]
  rw [heval_S p1 hp1 r3 r4 r5 hv1, heval_S p2 hp2 r3 r5 r4 hv2, heval_S p3 hp3 r4 r3 r5 hv3,
      heval_S p4 hp4 r4 r5 r3 hv4, heval_S p5 hp5 r5 r3 r4 hv5, heval_S p6 hp6 r5 r4 r3 hv6,
      heval_D p1 hp1 r3 r4 r5 hv1, heval_D p2 hp2 r3 r5 r4 hv2, heval_D p3 hp3 r4 r3 r5 hv3,
      heval_D p4 hp4 r4 r5 r3 hv4, heval_D p5 hp5 r5 r3 r4 hv5, heval_D p6 hp6 r5 r4 r3 hv6]
  rcases acc with ⟨s0, d0⟩
  unfold rainOrdStep6
  simp only [dot4Acc_eq]
  dsimp only [r3, r4, r5]
  ext <;> ring

private lemma rainTriStep6_eq (w : ℤ × ℤ × ℤ × ℤ) (pack : Cut6 (ℤ × ℤ × ℤ × ℤ))
    {p : Pat5}
    (he_lt : ∀ x y : Fin 5, x ≠ y → p.edge x y < 6)
    (u0 u1 u2 x y : Fin 5)
    (hnd : u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧ x ≠ u0 ∧ x ≠ u1 ∧ x ≠ u2 ∧ y ≠ u0 ∧ y ≠ u1 ∧ y ≠ u2)
    (acc : ℤ × ℤ) :
    let ws : Fin 4 → ℤ := fun k => match k with | 0 => w.1 | 1 => w.2.1 | 2 => w.2.2.1 | 3 => w.2.2.2
    let mkS (a b d s t : Fin 5) (hs : a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ s ≠ a ∧ s ≠ b ∧ s ≠ d ∧ t ≠ a ∧ t ≠ b ∧ t ≠ d) :=
      ∑ φ : Equiv.Perm (Fin 6),
        if rainMatch6 ⟨p.edge a b, he_lt a b hs.1⟩ ⟨p.edge a d, he_lt a d hs.2.1⟩ ⟨p.edge b d, he_lt b d hs.2.2.1⟩ φ then
          ∑ k : Fin 4, ws k * (vCut6Of4 pack k (φ ⟨p.edge s a, he_lt s a hs.2.2.2.1⟩) (φ ⟨p.edge s b, he_lt s b hs.2.2.2.2.1⟩) (φ ⟨p.edge s d, he_lt s d hs.2.2.2.2.2.1⟩) *
                               vCut6Of4 pack k (φ ⟨p.edge t a, he_lt t a hs.2.2.2.2.2.2.1⟩) (φ ⟨p.edge t b, he_lt t b hs.2.2.2.2.2.2.2.1⟩) (φ ⟨p.edge t d, he_lt t d hs.2.2.2.2.2.2.2.2⟩))
        else 0
    let mkD (a b d s t : Fin 5) (hs : a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ s ≠ a ∧ s ≠ b ∧ s ≠ d ∧ t ≠ a ∧ t ≠ b ∧ t ≠ d) :=
      ∑ φ : Equiv.Perm (Fin 6),
        if rainMatch6 ⟨p.edge a b, he_lt a b hs.1⟩ ⟨p.edge a d, he_lt a d hs.2.1⟩ ⟨p.edge b d, he_lt b d hs.2.2.1⟩ φ then
          ∑ k : Fin 4, ws k * (vCut6Of4 pack k (φ ⟨p.edge s a, he_lt s a hs.2.2.2.1⟩) (φ ⟨p.edge s b, he_lt s b hs.2.2.2.2.1⟩) (φ ⟨p.edge s d, he_lt s d hs.2.2.2.2.2.1⟩) ^ 2 +
                               vCut6Of4 pack k (φ ⟨p.edge t a, he_lt t a hs.2.2.2.2.2.2.1⟩) (φ ⟨p.edge t b, he_lt t b hs.2.2.2.2.2.2.2.1⟩) (φ ⟨p.edge t d, he_lt t d hs.2.2.2.2.2.2.2.2⟩) ^ 2)
        else 0
    rainTriStep6 w pack (p.edge u0 u1) (p.edge u0 u2) (p.edge u1 u2)
      (p.edge u0 x) (p.edge u1 x) (p.edge u2 x) (p.edge u0 y) (p.edge u1 y) (p.edge u2 y) acc =
    (acc.1 + 2 * (mkS u0 u1 u2 x y hnd +
                  mkS u0 u2 u1 x y ⟨hnd.2.1, hnd.1, hnd.2.2.1.symm, hnd.2.2.2.1, hnd.2.2.2.2.2.1, hnd.2.2.2.2.1, hnd.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2, hnd.2.2.2.2.2.2.2.1⟩ +
                  mkS u1 u0 u2 x y ⟨hnd.1.symm, hnd.2.2.1, hnd.2.1, hnd.2.2.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2⟩ +
                  mkS u1 u2 u0 x y ⟨hnd.2.2.1, hnd.1.symm, hnd.2.1.symm, hnd.2.2.2.2.1, hnd.2.2.2.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2, hnd.2.2.2.2.2.2.1⟩ +
                  mkS u2 u0 u1 x y ⟨hnd.2.1.symm, hnd.2.2.1.symm, hnd.1, hnd.2.2.2.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2, hnd.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.1⟩ +
                  mkS u2 u1 u0 x y ⟨hnd.2.2.1.symm, hnd.2.1.symm, hnd.1.symm, hnd.2.2.2.2.2.1, hnd.2.2.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.2.2.2.2, hnd.2.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.1⟩),
     acc.2 + (mkD u0 u1 u2 x y hnd +
              mkD u0 u2 u1 x y ⟨hnd.2.1, hnd.1, hnd.2.2.1.symm, hnd.2.2.2.1, hnd.2.2.2.2.2.1, hnd.2.2.2.2.1, hnd.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2, hnd.2.2.2.2.2.2.2.1⟩ +
              mkD u1 u0 u2 x y ⟨hnd.1.symm, hnd.2.2.1, hnd.2.1, hnd.2.2.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2⟩ +
              mkD u1 u2 u0 x y ⟨hnd.2.2.1, hnd.1.symm, hnd.2.1.symm, hnd.2.2.2.2.1, hnd.2.2.2.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2, hnd.2.2.2.2.2.2.1⟩ +
              mkD u2 u0 u1 x y ⟨hnd.2.1.symm, hnd.2.2.1.symm, hnd.1, hnd.2.2.2.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2, hnd.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.1⟩ +
              mkD u2 u1 u0 x y ⟨hnd.2.2.1.symm, hnd.2.1.symm, hnd.1.symm, hnd.2.2.2.2.2.1, hnd.2.2.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.2.2.2.2, hnd.2.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.1⟩)) := by
  intro ws mkS mkD
  have he_symm : ∀ a b : Fin 5, p.edge a b = p.edge b a := fun a b => by fin_cases a <;> fin_cases b <;> rfl
  have nd2 : u0 ≠ u2 ∧ u0 ≠ u1 ∧ u2 ≠ u1 ∧ x ≠ u0 ∧ x ≠ u2 ∧ x ≠ u1 ∧ y ≠ u0 ∧ y ≠ u2 ∧ y ≠ u1 :=
    ⟨hnd.2.1, hnd.1, hnd.2.2.1.symm, hnd.2.2.2.1, hnd.2.2.2.2.2.1, hnd.2.2.2.2.1, hnd.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2, hnd.2.2.2.2.2.2.2.1⟩
  have nd3 : u1 ≠ u0 ∧ u1 ≠ u2 ∧ u0 ≠ u2 ∧ x ≠ u1 ∧ x ≠ u0 ∧ x ≠ u2 ∧ y ≠ u1 ∧ y ≠ u0 ∧ y ≠ u2 :=
    ⟨hnd.1.symm, hnd.2.2.1, hnd.2.1, hnd.2.2.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2⟩
  have nd4 : u1 ≠ u2 ∧ u1 ≠ u0 ∧ u2 ≠ u0 ∧ x ≠ u1 ∧ x ≠ u2 ∧ x ≠ u0 ∧ y ≠ u1 ∧ y ≠ u2 ∧ y ≠ u0 :=
    ⟨hnd.2.2.1, hnd.1.symm, hnd.2.1.symm, hnd.2.2.2.2.1, hnd.2.2.2.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2, hnd.2.2.2.2.2.2.1⟩
  have nd5 : u2 ≠ u0 ∧ u2 ≠ u1 ∧ u0 ≠ u1 ∧ x ≠ u2 ∧ x ≠ u0 ∧ x ≠ u1 ∧ y ≠ u2 ∧ y ≠ u0 ∧ y ≠ u1 :=
    ⟨hnd.2.1.symm, hnd.2.2.1.symm, hnd.1, hnd.2.2.2.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2, hnd.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.1⟩
  have nd6 : u2 ≠ u1 ∧ u2 ≠ u0 ∧ u1 ≠ u0 ∧ x ≠ u2 ∧ x ≠ u1 ∧ x ≠ u0 ∧ y ≠ u2 ∧ y ≠ u1 ∧ y ≠ u0 :=
    ⟨hnd.2.2.1.symm, hnd.2.1.symm, hnd.1.symm, hnd.2.2.2.2.2.1, hnd.2.2.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.2.2.2.2, hnd.2.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.1⟩
  unfold rainTriStep6
  by_cases hdup : (p.edge u0 u1 == p.edge u0 u2 || p.edge u0 u1 == p.edge u1 u2 || p.edge u0 u2 == p.edge u1 u2) = true
  · rw [if_pos hdup]
    have hno_match : ∀ (a b d : Fin 5) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (φ : Equiv.Perm (Fin 6)),
        (p.edge a b = p.edge a d ∨ p.edge a b = p.edge b d ∨ p.edge a d = p.edge b d) →
        ¬ rainMatch6 ⟨p.edge a b, he_lt a b hab⟩ ⟨p.edge a d, he_lt a d had⟩ ⟨p.edge b d, he_lt b d hbd⟩ φ := by
      intro a b d hab had hbd φ hd ⟨h1, h2, h3⟩
      rcases hd with e | e | e
      · have heq : (⟨p.edge a b, he_lt a b hab⟩ : Fin 6) = ⟨p.edge a d, he_lt a d had⟩ := Fin.ext e
        have : (0 : Fin 6) = 1 := h1.symm.trans (by rwa [← heq] at h2)
        exact absurd this (by decide)
      · have heq : (⟨p.edge a b, he_lt a b hab⟩ : Fin 6) = ⟨p.edge b d, he_lt b d hbd⟩ := Fin.ext e
        have : (0 : Fin 6) = 2 := h1.symm.trans (by rwa [← heq] at h3)
        exact absurd this (by decide)
      · have heq : (⟨p.edge a d, he_lt a d had⟩ : Fin 6) = ⟨p.edge b d, he_lt b d hbd⟩ := Fin.ext e
        have : (1 : Fin 6) = 2 := h2.symm.trans (by rwa [← heq] at h3)
        exact absurd this (by decide)
    have hzero_S : ∀ (a b d s t : Fin 5) (hs : a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ s ≠ a ∧ s ≠ b ∧ s ≠ d ∧ t ≠ a ∧ t ≠ b ∧ t ≠ d),
        (p.edge a b = p.edge a d ∨ p.edge a b = p.edge b d ∨ p.edge a d = p.edge b d) → mkS a b d s t hs = 0 := by
      intro a b d s t hs hd
      exact Finset.sum_eq_zero fun φ _ => if_neg (hno_match a b d hs.1 hs.2.1 hs.2.2.1 φ hd)
    have hzero_D : ∀ (a b d s t : Fin 5) (hs : a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ s ≠ a ∧ s ≠ b ∧ s ≠ d ∧ t ≠ a ∧ t ≠ b ∧ t ≠ d),
        (p.edge a b = p.edge a d ∨ p.edge a b = p.edge b d ∨ p.edge a d = p.edge b d) → mkD a b d s t hs = 0 := by
      intro a b d s t hs hd
      exact Finset.sum_eq_zero fun φ _ => if_neg (hno_match a b d hs.1 hs.2.1 hs.2.2.1 φ hd)
    simp only [Bool.or_eq_true, beq_iff_eq] at hdup
    have h1 : p.edge u0 u1 = p.edge u0 u2 ∨ p.edge u0 u1 = p.edge u1 u2 ∨ p.edge u0 u2 = p.edge u1 u2 := by tauto
    have h2 : p.edge u0 u2 = p.edge u0 u1 ∨ p.edge u0 u2 = p.edge u2 u1 ∨ p.edge u0 u1 = p.edge u2 u1 := by
      rw [he_symm u2 u1]; rcases h1 with e|e|e; exact Or.inl e.symm; exact Or.inr (Or.inr e); exact Or.inr (Or.inl e)
    have h3 : p.edge u1 u0 = p.edge u1 u2 ∨ p.edge u1 u0 = p.edge u0 u2 ∨ p.edge u1 u2 = p.edge u0 u2 := by
      rw [he_symm u1 u0]; rcases h1 with e|e|e; exact Or.inr (Or.inl e); exact Or.inl e; exact Or.inr (Or.inr e.symm)
    have h4 : p.edge u1 u2 = p.edge u1 u0 ∨ p.edge u1 u2 = p.edge u2 u0 ∨ p.edge u1 u0 = p.edge u2 u0 := by
      rw [he_symm u1 u0, he_symm u2 u0]; rcases h1 with e|e|e; exact Or.inr (Or.inr e); exact Or.inl e.symm; exact Or.inr (Or.inl e.symm)
    have h5 : p.edge u2 u0 = p.edge u2 u1 ∨ p.edge u2 u0 = p.edge u0 u1 ∨ p.edge u2 u1 = p.edge u0 u1 := by
      rw [he_symm u2 u0, he_symm u2 u1]; rcases h1 with e|e|e; exact Or.inr (Or.inl e.symm); exact Or.inr (Or.inr e.symm); exact Or.inl e
    have h6 : p.edge u2 u1 = p.edge u2 u0 ∨ p.edge u2 u1 = p.edge u1 u0 ∨ p.edge u2 u0 = p.edge u1 u0 := by
      rw [he_symm u2 u1, he_symm u2 u0, he_symm u1 u0]; rcases h1 with e|e|e; exact Or.inr (Or.inr e.symm); exact Or.inr (Or.inl e.symm); exact Or.inl e.symm
    rw [hzero_S u0 u1 u2 x y hnd h1, hzero_S u0 u2 u1 x y nd2 h2, hzero_S u1 u0 u2 x y nd3 h3,
        hzero_S u1 u2 u0 x y nd4 h4, hzero_S u2 u0 u1 x y nd5 h5, hzero_S u2 u1 u0 x y nd6 h6,
        hzero_D u0 u1 u2 x y hnd h1, hzero_D u0 u2 u1 x y nd2 h2, hzero_D u1 u0 u2 x y nd3 h3,
        hzero_D u1 u2 u0 x y nd4 h4, hzero_D u2 u0 u1 x y nd5 h5, hzero_D u2 u1 u0 x y nd6 h6]
    ext <;> simp
  · rw [if_neg hdup]
    have hdup' : p.edge u0 u1 ≠ p.edge u0 u2 ∧ p.edge u0 u1 ≠ p.edge u1 u2 ∧ p.edge u0 u2 ≠ p.edge u1 u2 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hdup; tauto
    have hrem_perm : ∀ a b d : Fin 6,
        rem3Of6 b.val a.val d.val = rem3Of6 a.val b.val d.val ∧
        rem3Of6 a.val d.val b.val = rem3Of6 a.val b.val d.val := by
      decide +kernel
    have hrem_eq : ∀ (a b d : ℕ), (a = p.edge u0 u1 ∧ b = p.edge u0 u2 ∧ d = p.edge u1 u2) ∨
        (a = p.edge u0 u2 ∧ b = p.edge u0 u1 ∧ d = p.edge u1 u2) ∨
        (a = p.edge u0 u1 ∧ b = p.edge u1 u2 ∧ d = p.edge u0 u2) ∨
        (a = p.edge u1 u2 ∧ b = p.edge u0 u1 ∧ d = p.edge u0 u2) ∨
        (a = p.edge u0 u2 ∧ b = p.edge u1 u2 ∧ d = p.edge u0 u1) ∨
        (a = p.edge u1 u2 ∧ b = p.edge u0 u2 ∧ d = p.edge u0 u1) →
        rem3Of6 a b d = rem3Of6 (p.edge u0 u1) (p.edge u0 u2) (p.edge u1 u2) := by
      intro a b d h
      let f0 : Fin 6 := ⟨p.edge u0 u1, he_lt u0 u1 hnd.1⟩
      let f1 : Fin 6 := ⟨p.edge u0 u2, he_lt u0 u2 hnd.2.1⟩
      let f2 : Fin 6 := ⟨p.edge u1 u2, he_lt u1 u2 hnd.2.2.1⟩
      rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · rfl
      · exact (hrem_perm f0 f1 f2).1
      · exact (hrem_perm f0 f1 f2).2
      · exact (hrem_perm f0 f2 f1).1.trans (hrem_perm f0 f1 f2).2
      · exact (hrem_perm f1 f0 f2).2.trans (hrem_perm f0 f1 f2).1
      · exact (hrem_perm f1 f2 f0).1.trans ((hrem_perm f1 f0 f2).2.trans (hrem_perm f0 f1 f2).1)
    have hre1 : ∀ a b : Fin 5, p.edge a b = p.edge b a := he_symm
    set rr := rem3Of6 (p.edge u0 u1) (p.edge u0 u2) (p.edge u1 u2)
    set a1 := rainOrdStep6 w pack (p.edge u0 u1) (p.edge u0 u2) (p.edge u1 u2) rr.1 rr.2.1 rr.2.2
      (p.edge u0 x) (p.edge u1 x) (p.edge u2 x) (p.edge u0 y) (p.edge u1 y) (p.edge u2 y) acc
    set a2 := rainOrdStep6 w pack (p.edge u0 u2) (p.edge u0 u1) (p.edge u1 u2) rr.1 rr.2.1 rr.2.2
      (p.edge u0 x) (p.edge u2 x) (p.edge u1 x) (p.edge u0 y) (p.edge u2 y) (p.edge u1 y) a1
    set a3 := rainOrdStep6 w pack (p.edge u0 u1) (p.edge u1 u2) (p.edge u0 u2) rr.1 rr.2.1 rr.2.2
      (p.edge u1 x) (p.edge u0 x) (p.edge u2 x) (p.edge u1 y) (p.edge u0 y) (p.edge u2 y) a2
    set a4 := rainOrdStep6 w pack (p.edge u1 u2) (p.edge u0 u1) (p.edge u0 u2) rr.1 rr.2.1 rr.2.2
      (p.edge u1 x) (p.edge u2 x) (p.edge u0 x) (p.edge u1 y) (p.edge u2 y) (p.edge u0 y) a3
    set a5 := rainOrdStep6 w pack (p.edge u0 u2) (p.edge u1 u2) (p.edge u0 u1) rr.1 rr.2.1 rr.2.2
      (p.edge u2 x) (p.edge u0 x) (p.edge u1 x) (p.edge u2 y) (p.edge u0 y) (p.edge u1 y) a4
    have step_ord : ∀ (b0 b1 b2 : Fin 5) (hnd' : b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 ∧ x ≠ b0 ∧ x ≠ b1 ∧ x ≠ b2 ∧ y ≠ b0 ∧ y ≠ b1 ∧ y ≠ b2)
        (hdiff' : p.edge b0 b1 ≠ p.edge b0 b2 ∧ p.edge b0 b1 ≠ p.edge b1 b2 ∧ p.edge b0 b2 ≠ p.edge b1 b2)
        (hrr : rem3Of6 (p.edge b0 b1) (p.edge b0 b2) (p.edge b1 b2) = rr) (st : ℤ × ℤ),
        rainOrdStep6 w pack (p.edge b0 b1) (p.edge b0 b2) (p.edge b1 b2) rr.1 rr.2.1 rr.2.2
          (p.edge b0 x) (p.edge b1 x) (p.edge b2 x) (p.edge b0 y) (p.edge b1 y) (p.edge b2 y) st =
        (st.1 + 2 * mkS b0 b1 b2 x y hnd', st.2 + mkD b0 b1 b2 x y hnd') := by
      intro b0 b1 b2 hnd' hdiff' hrr st
      have h0 := rainOrdStep6_eq w pack
        ⟨p.edge b0 b1, he_lt b0 b1 hnd'.1⟩ ⟨p.edge b0 b2, he_lt b0 b2 hnd'.2.1⟩ ⟨p.edge b1 b2, he_lt b1 b2 hnd'.2.2.1⟩
        ⟨p.edge x b0, he_lt x b0 hnd'.2.2.2.1⟩ ⟨p.edge x b1, he_lt x b1 hnd'.2.2.2.2.1⟩ ⟨p.edge x b2, he_lt x b2 hnd'.2.2.2.2.2.1⟩
        ⟨p.edge y b0, he_lt y b0 hnd'.2.2.2.2.2.2.1⟩ ⟨p.edge y b1, he_lt y b1 hnd'.2.2.2.2.2.2.2.1⟩ ⟨p.edge y b2, he_lt y b2 hnd'.2.2.2.2.2.2.2.2⟩
        ⟨Fin.ne_of_val_ne hdiff'.1, Fin.ne_of_val_ne hdiff'.2.1, Fin.ne_of_val_ne hdiff'.2.2⟩ st
      rw [hrr] at h0
      simpa only [hre1 b0 x, hre1 b1 x, hre1 b2 x, hre1 b0 y, hre1 b1 y, hre1 b2 y] using h0
    have h1 := step_ord u0 u1 u2 hnd hdup' rfl acc
    have h2 := step_ord u0 u2 u1 nd2 ⟨hdup'.1.symm, by rw [hre1 u2 u1]; exact hdup'.2.2, by rw [hre1 u2 u1]; exact hdup'.2.1⟩
      (by rw [hre1 u2 u1]; exact hrem_eq _ _ _ (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))) a1
    have h3 := step_ord u1 u0 u2 nd3 ⟨by rw [hre1 u1 u0]; exact hdup'.2.1, by rw [hre1 u1 u0]; exact hdup'.1, hdup'.2.2.symm⟩
      (by rw [hre1 u1 u0]; exact hrem_eq _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))) a2
    have h4 := step_ord u1 u2 u0 nd4 ⟨by rw [hre1 u1 u0]; exact hdup'.2.1.symm, by rw [hre1 u2 u0]; exact hdup'.2.2.symm, by rw [hre1 u1 u0, hre1 u2 u0]; exact hdup'.1⟩
      (by rw [hre1 u1 u0, hre1 u2 u0]; exact hrem_eq _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))) a3
    have h5 := step_ord u2 u0 u1 nd5 ⟨by rw [hre1 u2 u0, hre1 u2 u1]; exact hdup'.2.2, by rw [hre1 u2 u0]; exact hdup'.1.symm, by rw [hre1 u2 u1]; exact hdup'.2.1.symm⟩
      (by rw [hre1 u2 u0, hre1 u2 u1]; exact hrem_eq _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))) a4
    have h6 := step_ord u2 u1 u0 nd6 ⟨by rw [hre1 u2 u1, hre1 u2 u0]; exact hdup'.2.2.symm, by rw [hre1 u2 u1, hre1 u1 u0]; exact hdup'.2.1.symm, by rw [hre1 u2 u0, hre1 u1 u0]; exact hdup'.1.symm⟩
      (by rw [hre1 u2 u1, hre1 u2 u0, hre1 u1 u0]; exact hrem_eq _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)))))) a5
    simp only [hre1 u2 u1] at h2
    simp only [hre1 u1 u0] at h3
    simp only [hre1 u1 u0, hre1 u2 u0] at h4
    simp only [hre1 u2 u0, hre1 u2 u1] at h5
    simp only [hre1 u2 u1, hre1 u2 u0, hre1 u1 u0] at h6
    have e1 : a1 = (acc.1 + 2 * mkS u0 u1 u2 x y hnd, acc.2 + mkD u0 u1 u2 x y hnd) := h1
    have e2 : a2 = (a1.1 + 2 * mkS u0 u2 u1 x y nd2, a1.2 + mkD u0 u2 u1 x y nd2) := h2
    have e3 : a3 = (a2.1 + 2 * mkS u1 u0 u2 x y nd3, a2.2 + mkD u1 u0 u2 x y nd3) := h3
    have e4 : a4 = (a3.1 + 2 * mkS u1 u2 u0 x y nd4, a3.2 + mkD u1 u2 u0 x y nd4) := h4
    have e5 : a5 = (a4.1 + 2 * mkS u2 u0 u1 x y nd5, a4.2 + mkD u2 u0 u1 x y nd5) := h5
    have hmat : ∀ (t : ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ → ℤ × ℤ),
        (match t with | (a, b, c) => f a b c) = f t.1 t.2.1 t.2.2 := fun ⟨_, _, _⟩ _ => rfl
    rw [hmat rr (fun r3 r4 r5 =>
      let b1 := rainOrdStep6 w pack (p.edge u0 u1) (p.edge u0 u2) (p.edge u1 u2) r3 r4 r5 (p.edge u0 x) (p.edge u1 x) (p.edge u2 x) (p.edge u0 y) (p.edge u1 y) (p.edge u2 y) acc
      let b2 := rainOrdStep6 w pack (p.edge u0 u2) (p.edge u0 u1) (p.edge u1 u2) r3 r4 r5 (p.edge u0 x) (p.edge u2 x) (p.edge u1 x) (p.edge u0 y) (p.edge u2 y) (p.edge u1 y) b1
      let b3 := rainOrdStep6 w pack (p.edge u0 u1) (p.edge u1 u2) (p.edge u0 u2) r3 r4 r5 (p.edge u1 x) (p.edge u0 x) (p.edge u2 x) (p.edge u1 y) (p.edge u0 y) (p.edge u2 y) b2
      let b4 := rainOrdStep6 w pack (p.edge u1 u2) (p.edge u0 u1) (p.edge u0 u2) r3 r4 r5 (p.edge u1 x) (p.edge u2 x) (p.edge u0 x) (p.edge u1 y) (p.edge u2 y) (p.edge u0 y) b3
      let b5 := rainOrdStep6 w pack (p.edge u0 u2) (p.edge u1 u2) (p.edge u0 u1) r3 r4 r5 (p.edge u2 x) (p.edge u0 x) (p.edge u1 x) (p.edge u2 y) (p.edge u0 y) (p.edge u1 y) b4
      rainOrdStep6 w pack (p.edge u1 u2) (p.edge u0 u2) (p.edge u0 u1) r3 r4 r5 (p.edge u2 x) (p.edge u1 x) (p.edge u0 x) (p.edge u2 y) (p.edge u1 y) (p.edge u0 y) b5)]
    change rainOrdStep6 w pack (p.edge u1 u2) (p.edge u0 u2) (p.edge u0 u1) rr.1 rr.2.1 rr.2.2
      (p.edge u2 x) (p.edge u1 x) (p.edge u0 x) (p.edge u2 y) (p.edge u1 y) (p.edge u0 y) a5 = _
    rw [h6, e5, e4, e3, e2, e1]
    ext <;> dsimp only <;> ring

private def pairBlock5 (g : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℤ)
    (u0 u1 u2 x y : Fin 5) : ℤ :=
  (g u0 u1 u2 x y + g u0 u1 u2 y x) + (g u0 u2 u1 x y + g u0 u2 u1 y x) +
  (g u1 u0 u2 x y + g u1 u0 u2 y x) + (g u1 u2 u0 x y + g u1 u2 u0 y x) +
  (g u2 u0 u1 x y + g u2 u0 u1 y x) + (g u2 u1 u0 x y + g u2 u1 u0 y x)

private lemma sum_perm5_eq (g : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℤ) :
    (∑ π : Equiv.Perm (Fin 5), g (π 0) (π 1) (π 2) (π 3) (π 4)) =
    pairBlock5 g 0 1 2 3 4 + pairBlock5 g 0 1 3 2 4 + pairBlock5 g 0 1 4 2 3 +
    pairBlock5 g 0 2 3 1 4 + pairBlock5 g 0 2 4 1 3 + pairBlock5 g 0 3 4 1 2 +
    pairBlock5 g 1 2 3 0 4 + pairBlock5 g 1 2 4 0 3 + pairBlock5 g 1 3 4 0 2 +
    pairBlock5 g 2 3 4 0 1 := by
  let s120 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
    [(0,1,2,3,4),(0,2,1,3,4),(1,0,2,3,4),(1,2,0,3,4),(2,0,1,3,4),(2,1,0,3,4),
     (0,1,3,2,4),(0,3,1,2,4),(1,0,3,2,4),(1,3,0,2,4),(3,0,1,2,4),(3,1,0,2,4),
     (0,1,4,2,3),(0,4,1,2,3),(1,0,4,2,3),(1,4,0,2,3),(4,0,1,2,3),(4,1,0,2,3),
     (0,2,3,1,4),(0,3,2,1,4),(2,0,3,1,4),(2,3,0,1,4),(3,0,2,1,4),(3,2,0,1,4),
     (0,2,4,1,3),(0,4,2,1,3),(2,0,4,1,3),(2,4,0,1,3),(4,0,2,1,3),(4,2,0,1,3),
     (0,3,4,1,2),(0,4,3,1,2),(3,0,4,1,2),(3,4,0,1,2),(4,0,3,1,2),(4,3,0,1,2),
     (1,2,3,0,4),(1,3,2,0,4),(2,1,3,0,4),(2,3,1,0,4),(3,1,2,0,4),(3,2,1,0,4),
     (1,2,4,0,3),(1,4,2,0,3),(2,1,4,0,3),(2,4,1,0,3),(4,1,2,0,3),(4,2,1,0,3),
     (1,3,4,0,2),(1,4,3,0,2),(3,1,4,0,2),(3,4,1,0,2),(4,1,3,0,2),(4,3,1,0,2),
     (2,3,4,0,1),(2,4,3,0,1),(3,2,4,0,1),(3,4,2,0,1),(4,2,3,0,1),(4,3,2,0,1)]
  let all120 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
    s120.flatMap fun (a, b, c, x, y) => [(a, b, c, x, y), (a, b, c, y, x)]
  have hnodup : all120.Nodup := by decide +kernel
  have hbij : (∑ π : Equiv.Perm (Fin 5), g (π 0) (π 1) (π 2) (π 3) (π 4)) =
      ∑ t ∈ all120.toFinset, g t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
    have hdist_all : ∀ t ∈ all120.toFinset,
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2.1 ∧ t.1 ≠ t.2.2.2.2 ∧
        t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2.1 ∧ t.2.1 ≠ t.2.2.2.2 ∧
        t.2.2.1 ≠ t.2.2.2.1 ∧ t.2.2.1 ≠ t.2.2.2.2 ∧ t.2.2.2.1 ≠ t.2.2.2.2 := by
      have hall : all120.all (fun s => decide (s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2.1 ∧ s.1 ≠ s.2.2.2.1 ∧ s.1 ≠ s.2.2.2.2 ∧
          s.2.1 ≠ s.2.2.1 ∧ s.2.1 ≠ s.2.2.2.1 ∧ s.2.1 ≠ s.2.2.2.2 ∧
          s.2.2.1 ≠ s.2.2.2.1 ∧ s.2.2.1 ≠ s.2.2.2.2 ∧ s.2.2.2.1 ≠ s.2.2.2.2)) = true := by decide +kernel
      intro t ht; exact of_decide_eq_true (List.all_eq_true.mp hall t (List.mem_toFinset.mp ht))
    let toTup : Equiv.Perm (Fin 5) → Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
      fun π => (π 0, π 1, π 2, π 3, π 4)
    have htoTup_inj : Function.Injective toTup := fun π1 π2 h => by
      simp only [toTup, Prod.mk.injEq] at h
      ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
    have hcard_len : all120.toFinset.card = 120 := by
      rw [List.toFinset_card_of_nodup hnodup]; decide +kernel
    have hsub : all120.toFinset ⊆ Finset.univ.image toTup := by
      intro t ht
      have hd := hdist_all t ht
      rcases hd with ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
      let fn : Fin 5 → Fin 5 := fun i => match i with
        | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2.1 | 4 => t.2.2.2.2
      have hinj : Function.Injective fn := fun i j hij => by
        fin_cases i <;> fin_cases j <;> dsimp only [fn] at hij <;>
          first
          | rfl
          | exact absurd hij h01 | exact absurd hij.symm h01
          | exact absurd hij h02 | exact absurd hij.symm h02
          | exact absurd hij h03 | exact absurd hij.symm h03
          | exact absurd hij h04 | exact absurd hij.symm h04
          | exact absurd hij h12 | exact absurd hij.symm h12
          | exact absurd hij h13 | exact absurd hij.symm h13
          | exact absurd hij h14 | exact absurd hij.symm h14
          | exact absurd hij h23 | exact absurd hij.symm h23
          | exact absurd hij h24 | exact absurd hij.symm h24
          | exact absurd hij h34 | exact absurd hij.symm h34
      exact Finset.mem_image.mpr ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hinj),
        Finset.mem_univ _, by rfl⟩
    have hcard_img : (Finset.univ.image toTup).card = 120 := by
      rw [Finset.card_image_of_injective _ htoTup_inj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      decide
    have heq_img : Finset.univ.image toTup = all120.toFinset :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    rw [← heq_img, Finset.sum_image (fun a _ b _ h => htoTup_inj h)]
  rw [hbij, List.sum_toFinset _ hnodup]
  have hsum_pair : ∀ (l : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)),
      ((l.flatMap fun (a, b, c, x, y) => [(a, b, c, x, y), (a, b, c, y, x)]).map
        (fun t => g t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)).sum =
      (l.map fun (a, b, c, x, y) => g a b c x y + g a b c y x).sum := by
    intro l; induction l with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨a, b, c, x, y⟩
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, ih, add_assoc]
  change ((s120.flatMap fun (a, b, c, x, y) => [(a, b, c, x, y), (a, b, c, y, x)]).map
    (fun t => g t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)).sum = _
  rw [hsum_pair s120]
  let blk (u0 u1 u2 x y : Fin 5) : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
    [(u0,u1,u2,x,y),(u0,u2,u1,x,y),(u1,u0,u2,x,y),(u1,u2,u0,x,y),(u2,u0,u1,x,y),(u2,u1,u0,x,y)]
  have hblk_sum : ∀ u0 u1 u2 x y : Fin 5,
      ((blk u0 u1 u2 x y).map (fun (a, b, c, s, t) => g a b c s t + g a b c t s)).sum =
      pairBlock5 g u0 u1 u2 x y := by
    intro u0 u1 u2 x y; dsimp only [blk, pairBlock5]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
  have hs120_eq : s120 =
      blk 0 1 2 3 4 ++ (blk 0 1 3 2 4 ++ (blk 0 1 4 2 3 ++ (blk 0 2 3 1 4 ++
      (blk 0 2 4 1 3 ++ (blk 0 3 4 1 2 ++ (blk 1 2 3 0 4 ++ (blk 1 2 4 0 3 ++
      (blk 1 3 4 0 2 ++ blk 2 3 4 0 1)))))))) := rfl
  rw [hs120_eq]
  simp only [List.map_append, List.sum_append, hblk_sum, add_assoc]

private lemma rainEvalPack6_eq (w : ℤ × ℤ × ℤ × ℤ) (pack : Cut6 (ℤ × ℤ × ℤ × ℤ))
    {p : Pat5} (hp : p.Valid 6) :
    let ws : Fin 4 → ℤ := fun k => match k with | 0 => w.1 | 1 => w.2.1 | 2 => w.2.2.1 | 3 => w.2.2.2
    (rainEvalPack6 w pack p).1 = ∑ k : Fin 4, ws k * v3S5Raw 6 rainMatch6 (vCut6Of4 pack k) p ∧
    (rainEvalPack6 w pack p).2 = ∑ k : Fin 4, ws k * v3D4Raw 6 rainMatch6 (vCut6Of4 pack k) p := by
  intro ws
  have he_lt : ∀ x y : Fin 5, x ≠ y → p.edge x y < 6 := by
    intro x y hne; rcases hp with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    fin_cases x <;> fin_cases y <;> dsimp only [Pat5.edge] <;>
      first | contradiction | exact h0 | exact h1 | exact h2 | exact h3 |
        exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9
  have htri_eq := rainTriStep6_eq w pack he_lt
  -- Helper matching one ordered 5-tuple (π 0, π 1, π 2, π 3, π 4) to mkS / mkD
  let fS1 (π : Equiv.Perm (Fin 5)) : ℤ :=
    ∑ k : Fin 4, ws k * v3S5One 6 rainMatch6 (vCut6Of4 pack k) (permPat5 π p)
  let fD1 (π : Equiv.Perm (Fin 5)) : ℤ :=
    ∑ k : Fin 4, ws k * v3D4One 6 rainMatch6 (vCut6Of4 pack k) (permPat5 π p)
  have hfS_eq : ∀ (π : Equiv.Perm (Fin 5)),
      fS1 π = ∑ φ : Equiv.Perm (Fin 6),
        if rainMatch6 ⟨p.edge (π 0) (π 1), he_lt _ _ (π.injective.ne (by decide))⟩
                      ⟨p.edge (π 0) (π 2), he_lt _ _ (π.injective.ne (by decide))⟩
                      ⟨p.edge (π 1) (π 2), he_lt _ _ (π.injective.ne (by decide))⟩ φ then
          ∑ k : Fin 4, ws k *
            (vCut6Of4 pack k (φ ⟨p.edge (π 3) (π 0), he_lt _ _ (π.injective.ne (by decide))⟩)
                             (φ ⟨p.edge (π 3) (π 1), he_lt _ _ (π.injective.ne (by decide))⟩)
                             (φ ⟨p.edge (π 3) (π 2), he_lt _ _ (π.injective.ne (by decide))⟩) *
             vCut6Of4 pack k (φ ⟨p.edge (π 4) (π 0), he_lt _ _ (π.injective.ne (by decide))⟩)
                             (φ ⟨p.edge (π 4) (π 1), he_lt _ _ (π.injective.ne (by decide))⟩)
                             (φ ⟨p.edge (π 4) (π 2), he_lt _ _ (π.injective.ne (by decide))⟩))
        else 0 := by
    intro π
    have hvp : (permPat5 π p).Valid 6 := permPat5_valid π hp
    dsimp only [fS1]
    have hs : ∀ k : Fin 4, v3S5One 6 rainMatch6 (vCut6Of4 pack k) (permPat5 π p) =
        ∑ φ : Equiv.Perm (Fin 6),
          if rainMatch6 ⟨p.edge (π 0) (π 1), he_lt _ _ (π.injective.ne (by decide))⟩
                        ⟨p.edge (π 0) (π 2), he_lt _ _ (π.injective.ne (by decide))⟩
                        ⟨p.edge (π 1) (π 2), he_lt _ _ (π.injective.ne (by decide))⟩ φ then
            vCut6Of4 pack k (φ ⟨p.edge (π 3) (π 0), he_lt _ _ (π.injective.ne (by decide))⟩)
                            (φ ⟨p.edge (π 3) (π 1), he_lt _ _ (π.injective.ne (by decide))⟩)
                            (φ ⟨p.edge (π 3) (π 2), he_lt _ _ (π.injective.ne (by decide))⟩) *
            vCut6Of4 pack k (φ ⟨p.edge (π 4) (π 0), he_lt _ _ (π.injective.ne (by decide))⟩)
                            (φ ⟨p.edge (π 4) (π 1), he_lt _ _ (π.injective.ne (by decide))⟩)
                            (φ ⟨p.edge (π 4) (π 2), he_lt _ _ (π.injective.ne (by decide))⟩)
          else 0 := by
      intro k; unfold v3S5One
      rcases hvp with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
      rw [dif_pos ⟨h0,h1,h4,h2,h5,h7,h3,h6,h8⟩]
      refine Finset.sum_congr rfl fun φ _ => ?_
      simp only [show (permPat5 π p).e0 = p.edge (π 0) (π 1) from rfl,
                 show (permPat5 π p).e1 = p.edge (π 0) (π 2) from rfl,
                 show (permPat5 π p).e4 = p.edge (π 1) (π 2) from rfl,
                 show (permPat5 π p).e2 = p.edge (π 3) (π 0) from (p.edge_symm _ _),
                 show (permPat5 π p).e5 = p.edge (π 3) (π 1) from (p.edge_symm _ _),
                 show (permPat5 π p).e7 = p.edge (π 3) (π 2) from (p.edge_symm _ _),
                 show (permPat5 π p).e3 = p.edge (π 4) (π 0) from (p.edge_symm _ _),
                 show (permPat5 π p).e6 = p.edge (π 4) (π 1) from (p.edge_symm _ _),
                 show (permPat5 π p).e8 = p.edge (π 4) (π 2) from (p.edge_symm _ _)]
    simp_rw [hs, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ => ?_
    by_cases hφ : rainMatch6 ⟨p.edge (π 0) (π 1), he_lt _ _ (π.injective.ne (by decide))⟩
                             ⟨p.edge (π 0) (π 2), he_lt _ _ (π.injective.ne (by decide))⟩
                             ⟨p.edge (π 1) (π 2), he_lt _ _ (π.injective.ne (by decide))⟩ φ <;> simp [hφ]
  have hfD_eq : ∀ (π : Equiv.Perm (Fin 5)),
      fD1 π = ∑ φ : Equiv.Perm (Fin 6),
        if rainMatch6 ⟨p.edge (π 0) (π 1), he_lt _ _ (π.injective.ne (by decide))⟩
                      ⟨p.edge (π 0) (π 2), he_lt _ _ (π.injective.ne (by decide))⟩
                      ⟨p.edge (π 1) (π 2), he_lt _ _ (π.injective.ne (by decide))⟩ φ then
          ∑ k : Fin 4, ws k *
            (vCut6Of4 pack k (φ ⟨p.edge (π 3) (π 0), he_lt _ _ (π.injective.ne (by decide))⟩)
                             (φ ⟨p.edge (π 3) (π 1), he_lt _ _ (π.injective.ne (by decide))⟩)
                             (φ ⟨p.edge (π 3) (π 2), he_lt _ _ (π.injective.ne (by decide))⟩) ^ 2)
        else 0 := by
    intro π
    have hvp : (permPat5 π p).Valid 6 := permPat5_valid π hp
    dsimp only [fD1]
    have hd : ∀ k : Fin 4, v3D4One 6 rainMatch6 (vCut6Of4 pack k) (permPat5 π p) =
        ∑ φ : Equiv.Perm (Fin 6),
          if rainMatch6 ⟨p.edge (π 0) (π 1), he_lt _ _ (π.injective.ne (by decide))⟩
                        ⟨p.edge (π 0) (π 2), he_lt _ _ (π.injective.ne (by decide))⟩
                        ⟨p.edge (π 1) (π 2), he_lt _ _ (π.injective.ne (by decide))⟩ φ then
            vCut6Of4 pack k (φ ⟨p.edge (π 3) (π 0), he_lt _ _ (π.injective.ne (by decide))⟩)
                            (φ ⟨p.edge (π 3) (π 1), he_lt _ _ (π.injective.ne (by decide))⟩)
                            (φ ⟨p.edge (π 3) (π 2), he_lt _ _ (π.injective.ne (by decide))⟩) ^ 2
          else 0 := by
      intro k; unfold v3D4One
      rcases hvp with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
      rw [dif_pos ⟨h0,h1,h4,h2,h5,h7⟩]
      refine Finset.sum_congr rfl fun φ _ => ?_
      simp only [show (permPat5 π p).e0 = p.edge (π 0) (π 1) from rfl,
                 show (permPat5 π p).e1 = p.edge (π 0) (π 2) from rfl,
                 show (permPat5 π p).e4 = p.edge (π 1) (π 2) from rfl,
                 show (permPat5 π p).e2 = p.edge (π 3) (π 0) from (p.edge_symm _ _),
                 show (permPat5 π p).e5 = p.edge (π 3) (π 1) from (p.edge_symm _ _),
                 show (permPat5 π p).e7 = p.edge (π 3) (π 2) from (p.edge_symm _ _)]
    simp_rw [hd, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ => ?_
    by_cases hφ : rainMatch6 ⟨p.edge (π 0) (π 1), he_lt _ _ (π.injective.ne (by decide))⟩
                             ⟨p.edge (π 0) (π 2), he_lt _ _ (π.injective.ne (by decide))⟩
                             ⟨p.edge (π 1) (π 2), he_lt _ _ (π.injective.ne (by decide))⟩ φ <;> simp [hφ]
  have hsum_perm5 := sum_perm5_eq
  -- Combine all 10 triples
  unfold rainEvalPack6
  dsimp only
  set t0 := rainTriStep6 w pack (p.edge 0 1) (p.edge 0 2) (p.edge 1 2) (p.edge 0 3) (p.edge 1 3) (p.edge 2 3) (p.edge 0 4) (p.edge 1 4) (p.edge 2 4) (0, 0)
  set t1 := rainTriStep6 w pack (p.edge 0 1) (p.edge 0 3) (p.edge 1 3) (p.edge 0 2) (p.edge 1 2) (p.edge 3 2) (p.edge 0 4) (p.edge 1 4) (p.edge 3 4) t0
  set t2 := rainTriStep6 w pack (p.edge 0 1) (p.edge 0 4) (p.edge 1 4) (p.edge 0 2) (p.edge 1 2) (p.edge 4 2) (p.edge 0 3) (p.edge 1 3) (p.edge 4 3) t1
  set t3 := rainTriStep6 w pack (p.edge 0 2) (p.edge 0 3) (p.edge 2 3) (p.edge 0 1) (p.edge 2 1) (p.edge 3 1) (p.edge 0 4) (p.edge 2 4) (p.edge 3 4) t2
  set t4 := rainTriStep6 w pack (p.edge 0 2) (p.edge 0 4) (p.edge 2 4) (p.edge 0 1) (p.edge 2 1) (p.edge 4 1) (p.edge 0 3) (p.edge 2 3) (p.edge 4 3) t3
  set t5 := rainTriStep6 w pack (p.edge 0 3) (p.edge 0 4) (p.edge 3 4) (p.edge 0 1) (p.edge 3 1) (p.edge 4 1) (p.edge 0 2) (p.edge 3 2) (p.edge 4 2) t4
  set t6 := rainTriStep6 w pack (p.edge 1 2) (p.edge 1 3) (p.edge 2 3) (p.edge 1 0) (p.edge 2 0) (p.edge 3 0) (p.edge 1 4) (p.edge 2 4) (p.edge 3 4) t5
  set t7 := rainTriStep6 w pack (p.edge 1 2) (p.edge 1 4) (p.edge 2 4) (p.edge 1 0) (p.edge 2 0) (p.edge 4 0) (p.edge 1 3) (p.edge 2 3) (p.edge 4 3) t6
  set t8 := rainTriStep6 w pack (p.edge 1 3) (p.edge 1 4) (p.edge 3 4) (p.edge 1 0) (p.edge 3 0) (p.edge 4 0) (p.edge 1 2) (p.edge 3 2) (p.edge 4 2) t7
  set t9 := rainTriStep6 w pack (p.edge 2 3) (p.edge 2 4) (p.edge 3 4) (p.edge 2 0) (p.edge 3 0) (p.edge 4 0) (p.edge 2 1) (p.edge 3 1) (p.edge 4 1) t8
  have hS_rhs : ∑ k : Fin 4, ws k * v3S5Raw 6 rainMatch6 (vCut6Of4 pack k) p = ∑ π : Equiv.Perm (Fin 5), fS1 π := by
    simp only [v3S5Raw, Finset.mul_sum, fS1]; exact Finset.sum_comm
  have hD_rhs : ∑ k : Fin 4, ws k * v3D4Raw 6 rainMatch6 (vCut6Of4 pack k) p = ∑ π : Equiv.Perm (Fin 5), fD1 π := by
    simp only [v3D4Raw, Finset.mul_sum, fD1]; exact Finset.sum_comm
  rw [hS_rhs, hD_rhs]
  let gS (u0 u1 u2 x y : Fin 5) : ℤ :=
    if hnd : u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧ x ≠ u0 ∧ x ≠ u1 ∧ x ≠ u2 ∧ y ≠ u0 ∧ y ≠ u1 ∧ y ≠ u2 then
      ∑ φ : Equiv.Perm (Fin 6),
        if rainMatch6 ⟨p.edge u0 u1, he_lt _ _ hnd.1⟩ ⟨p.edge u0 u2, he_lt _ _ hnd.2.1⟩ ⟨p.edge u1 u2, he_lt _ _ hnd.2.2.1⟩ φ then
          ∑ k : Fin 4, ws k *
            (vCut6Of4 pack k (φ ⟨p.edge x u0, he_lt _ _ hnd.2.2.2.1⟩) (φ ⟨p.edge x u1, he_lt _ _ hnd.2.2.2.2.1⟩) (φ ⟨p.edge x u2, he_lt _ _ hnd.2.2.2.2.2.1⟩) *
             vCut6Of4 pack k (φ ⟨p.edge y u0, he_lt _ _ hnd.2.2.2.2.2.2.1⟩) (φ ⟨p.edge y u1, he_lt _ _ hnd.2.2.2.2.2.2.2.1⟩) (φ ⟨p.edge y u2, he_lt _ _ hnd.2.2.2.2.2.2.2.2⟩))
        else 0
    else 0
  let gD (u0 u1 u2 x y : Fin 5) : ℤ :=
    if hnd : u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧ x ≠ u0 ∧ x ≠ u1 ∧ x ≠ u2 ∧ y ≠ u0 ∧ y ≠ u1 ∧ y ≠ u2 then
      ∑ φ : Equiv.Perm (Fin 6),
        if rainMatch6 ⟨p.edge u0 u1, he_lt _ _ hnd.1⟩ ⟨p.edge u0 u2, he_lt _ _ hnd.2.1⟩ ⟨p.edge u1 u2, he_lt _ _ hnd.2.2.1⟩ φ then
          ∑ k : Fin 4, ws k *
            (vCut6Of4 pack k (φ ⟨p.edge x u0, he_lt _ _ hnd.2.2.2.1⟩) (φ ⟨p.edge x u1, he_lt _ _ hnd.2.2.2.2.1⟩) (φ ⟨p.edge x u2, he_lt _ _ hnd.2.2.2.2.2.1⟩) ^ 2)
        else 0
    else 0
  have hgS_symm : ∀ u0 u1 u2 x y, gS u0 u1 u2 y x = gS u0 u1 u2 x y := fun u0 u1 u2 x y => by
    dsimp only [gS]; by_cases hnd : u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧ x ≠ u0 ∧ x ≠ u1 ∧ x ≠ u2 ∧ y ≠ u0 ∧ y ≠ u1 ∧ y ≠ u2
    · rw [dif_pos (by tauto), dif_pos hnd]; refine Finset.sum_congr rfl fun φ _ => ?_
      split_ifs; · refine Finset.sum_congr rfl fun k _ => by ring
      · rfl
    · rw [dif_neg (by tauto), dif_neg hnd]
  have hS_sum : ∑ π : Equiv.Perm (Fin 5), fS1 π = ∑ π : Equiv.Perm (Fin 5), gS (π 0) (π 1) (π 2) (π 3) (π 4) :=
    Finset.sum_congr rfl fun π _ => by
      rw [hfS_eq π]; dsimp only [gS]
      rw [dif_pos ⟨π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide),
                   π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide),
                   π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide)⟩]
  have hD_sum : ∑ π : Equiv.Perm (Fin 5), fD1 π = ∑ π : Equiv.Perm (Fin 5), gD (π 0) (π 1) (π 2) (π 3) (π 4) :=
    Finset.sum_congr rfl fun π _ => by
      rw [hfD_eq π]; dsimp only [gD]
      rw [dif_pos ⟨π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide),
                   π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide),
                   π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide)⟩]
  have hDg : ∀ u0 u1 u2 x y (hnd : u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧ x ≠ u0 ∧ x ≠ u1 ∧ x ≠ u2 ∧ y ≠ u0 ∧ y ≠ u1 ∧ y ≠ u2),
      gD u0 u1 u2 x y + gD u0 u1 u2 y x = ∑ φ : Equiv.Perm (Fin 6),
        if rainMatch6 ⟨p.edge u0 u1, he_lt _ _ hnd.1⟩ ⟨p.edge u0 u2, he_lt _ _ hnd.2.1⟩ ⟨p.edge u1 u2, he_lt _ _ hnd.2.2.1⟩ φ then
          ∑ k : Fin 4, ws k *
            (vCut6Of4 pack k (φ ⟨p.edge x u0, he_lt _ _ hnd.2.2.2.1⟩) (φ ⟨p.edge x u1, he_lt _ _ hnd.2.2.2.2.1⟩) (φ ⟨p.edge x u2, he_lt _ _ hnd.2.2.2.2.2.1⟩) ^ 2 +
             vCut6Of4 pack k (φ ⟨p.edge y u0, he_lt _ _ hnd.2.2.2.2.2.2.1⟩) (φ ⟨p.edge y u1, he_lt _ _ hnd.2.2.2.2.2.2.2.1⟩) (φ ⟨p.edge y u2, he_lt _ _ hnd.2.2.2.2.2.2.2.2⟩) ^ 2)
        else 0 := by
    intro u0 u1 u2 x y hnd; dsimp only [gD]; rw [dif_pos hnd, dif_pos (by tauto), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ _ => ?_
    split_ifs; · rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    · rfl
  rw [hS_sum, hD_sum, hsum_perm5 gS, hsum_perm5 gD]
  have hmkS_eq : ∀ (a b d x y : Fin 5)
      (hnd : a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ x ≠ a ∧ x ≠ b ∧ x ≠ d ∧ y ≠ a ∧ y ≠ b ∧ y ≠ d),
      ∑ φ : Equiv.Perm (Fin 6),
        (if rainMatch6 ⟨p.edge a b, he_lt a b hnd.1⟩ ⟨p.edge a d, he_lt a d hnd.2.1⟩ ⟨p.edge b d, he_lt b d hnd.2.2.1⟩ φ then
          ∑ k : Fin 4, ws k *
            (vCut6Of4 pack k (φ ⟨p.edge x a, he_lt x a hnd.2.2.2.1⟩) (φ ⟨p.edge x b, he_lt x b hnd.2.2.2.2.1⟩) (φ ⟨p.edge x d, he_lt x d hnd.2.2.2.2.2.1⟩) *
             vCut6Of4 pack k (φ ⟨p.edge y a, he_lt y a hnd.2.2.2.2.2.2.1⟩) (φ ⟨p.edge y b, he_lt y b hnd.2.2.2.2.2.2.2.1⟩) (φ ⟨p.edge y d, he_lt y d hnd.2.2.2.2.2.2.2.2⟩))
         else 0) = gS a b d x y := by
    intro a b d x y hnd; dsimp only [gS]; rw [dif_pos hnd]
  have hblkS : ∀ (u0 u1 u2 x y : Fin 5)
      (hnd : u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧ x ≠ u0 ∧ x ≠ u1 ∧ x ≠ u2 ∧ y ≠ u0 ∧ y ≠ u1 ∧ y ≠ u2)
      (acc : ℤ × ℤ),
      (rainTriStep6 w pack (p.edge u0 u1) (p.edge u0 u2) (p.edge u1 u2)
        (p.edge u0 x) (p.edge u1 x) (p.edge u2 x) (p.edge u0 y) (p.edge u1 y) (p.edge u2 y) acc).1 =
      acc.1 + pairBlock5 gS u0 u1 u2 x y := by
    intro u0 u1 u2 x y hnd acc
    have h := congrArg Prod.fst (htri_eq u0 u1 u2 x y hnd acc)
    rw [h]
    dsimp only [pairBlock5]
    rw [hmkS_eq u0 u1 u2 x y hnd,
        hmkS_eq u0 u2 u1 x y ⟨hnd.2.1, hnd.1, hnd.2.2.1.symm, hnd.2.2.2.1, hnd.2.2.2.2.2.1, hnd.2.2.2.2.1, hnd.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2, hnd.2.2.2.2.2.2.2.1⟩,
        hmkS_eq u1 u0 u2 x y ⟨hnd.1.symm, hnd.2.2.1, hnd.2.1, hnd.2.2.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2⟩,
        hmkS_eq u1 u2 u0 x y ⟨hnd.2.2.1, hnd.1.symm, hnd.2.1.symm, hnd.2.2.2.2.1, hnd.2.2.2.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2, hnd.2.2.2.2.2.2.1⟩,
        hmkS_eq u2 u0 u1 x y ⟨hnd.2.1.symm, hnd.2.2.1.symm, hnd.1, hnd.2.2.2.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.1, hnd.2.2.2.2.2.2.2.2, hnd.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.2.1⟩,
        hmkS_eq u2 u1 u0 x y ⟨hnd.2.2.1.symm, hnd.2.1.symm, hnd.1.symm, hnd.2.2.2.2.2.1, hnd.2.2.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.2.2.2.2, hnd.2.2.2.2.2.2.2.1, hnd.2.2.2.2.2.2.1⟩,
        hgS_symm u0 u1 u2 x y, hgS_symm u0 u2 u1 x y, hgS_symm u1 u0 u2 x y,
        hgS_symm u1 u2 u0 x y, hgS_symm u2 u0 u1 x y, hgS_symm u2 u1 u0 x y]
    ring
  have hblkD : ∀ (u0 u1 u2 x y : Fin 5)
      (hnd : u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧ x ≠ u0 ∧ x ≠ u1 ∧ x ≠ u2 ∧ y ≠ u0 ∧ y ≠ u1 ∧ y ≠ u2)
      (acc : ℤ × ℤ),
      (rainTriStep6 w pack (p.edge u0 u1) (p.edge u0 u2) (p.edge u1 u2)
        (p.edge u0 x) (p.edge u1 x) (p.edge u2 x) (p.edge u0 y) (p.edge u1 y) (p.edge u2 y) acc).2 =
      acc.2 + pairBlock5 gD u0 u1 u2 x y := by
    intro u0 u1 u2 x y hnd acc
    have h := congrArg Prod.snd (htri_eq u0 u1 u2 x y hnd acc)
    rw [h]
    dsimp only [pairBlock5]
    rw [← hDg u0 u1 u2 x y hnd, ← hDg u0 u2 u1 x y (by tauto),
        ← hDg u1 u0 u2 x y (by tauto), ← hDg u1 u2 u0 x y (by tauto),
        ← hDg u2 u0 u1 x y (by tauto), ← hDg u2 u1 u0 x y (by tauto)]
  constructor
  · change t9.1 = _
    rw [hblkS 2 3 4 0 1 (by decide) t8, hblkS 1 3 4 0 2 (by decide) t7,
        hblkS 1 2 4 0 3 (by decide) t6, hblkS 1 2 3 0 4 (by decide) t5,
        hblkS 0 3 4 1 2 (by decide) t4, hblkS 0 2 4 1 3 (by decide) t3,
        hblkS 0 2 3 1 4 (by decide) t2, hblkS 0 1 4 2 3 (by decide) t1,
        hblkS 0 1 3 2 4 (by decide) t0, hblkS 0 1 2 3 4 (by decide) (0, 0),
        show ((0, 0) : ℤ × ℤ).1 = 0 from rfl, zero_add]
  · change t9.2 = _
    rw [hblkD 2 3 4 0 1 (by decide) t8, hblkD 1 3 4 0 2 (by decide) t7,
        hblkD 1 2 4 0 3 (by decide) t6, hblkD 1 2 3 0 4 (by decide) t5,
        hblkD 0 3 4 1 2 (by decide) t4, hblkD 0 2 4 1 3 (by decide) t3,
        hblkD 0 2 3 1 4 (by decide) t2, hblkD 0 1 4 2 3 (by decide) t1,
        hblkD 0 1 3 2 4 (by decide) t0, hblkD 0 1 2 3 4 (by decide) (0, 0),
        show ((0, 0) : ℤ × ℤ).2 = 0 from rfl, zero_add]

/-- **MAIN TIER A THEOREM 1 — Quantitative `W_cut(3,3)` Stability for `Bowtie` (`m = 6`, ALL `t ≥ 1`)**:
In every balanced 6-coloring of `K_{6t+1}` (`t ≥ 1`, zero exceptions!) avoiding rainbow `Bowtie`,
at least `19 / 28819` (`> 3 / 5000 = 0.0006`) of all ordered 5-tuples belong to `W_cut(3,3)`. -/
theorem bowtie_w33_stability_lb {n t : ℕ} (c : BalancedColoring n 6 t)
    (hn : n = 6 * t + 1) (ht : 1 ≤ t) (hno : ¬ HasRainbow c graphBowtie) :
    19 * (U5 n).card ≤ 28819 * ((U5 n).filter (fun u => isW33Tuple c u = true)).card := by
  have hn7 : 7 ≤ n := by omega
  have hn5 : 5 ≤ n := by omega
  let yW := yWOfRow yRow_Bowtie_m6
  let ws : Fin 4 → ℤ := fun k =>
    match k with | 0 => ws_Bowtie_m6.1 | 1 => ws_Bowtie_m6.2.1 | 2 => ws_Bowtie_m6.2.2.1 | 3 => ws_Bowtie_m6.2.2.2
  let psdSum (p : Pat5) : ℤ :=
    ∑ k : Fin 4, ws k * ((n - 4 : ℤ) * v3S5Raw 6 rainMatch6 (vCut6Of4 pack_Bowtie_m6 k) p +
                         v3D4Raw 6 rainMatch6 (vCut6Of4 pack_Bowtie_m6 k) p)
  have hpsd_nonneg : 0 ≤ ∑ u ∈ U5 n, psdSum (extractPat5 c u) := by
    have hswap : ∑ u ∈ U5 n, psdSum (extractPat5 c u) =
        ∑ k : Fin 4, ws k * ∑ u ∈ U5 n,
          ((n - 4 : ℤ) * v3S5Raw 6 rainMatch6 (vCut6Of4 pack_Bowtie_m6 k) (extractPat5 c u) +
           v3D4Raw 6 rainMatch6 (vCut6Of4 pack_Bowtie_m6 k) (extractPat5 c u)) := by
      simp only [psdSum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (sum_v3_psd_nonneg c hn5 rainMatch6 (vCut6Of4 pack_Bowtie_m6 k))
    fin_cases k <;> decide
  have htotal_le : ∑ u ∈ U5 n,
      (((n - 4 : ℤ) * balA120 6 yW (extractPat5 c u) - balB120 6 yW (extractPat5 c u)) -
       psdSum (extractPat5 c u)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, sum_balance_eq_zero c hn hn5 yW]
    omega
  have hpw : ∀ u ∈ U5 n,
      3 * (((n - 4 : ℤ) * balA120 6 yW (extractPat5 c u) - balB120 6 yW (extractPat5 c u)) -
           psdSum (extractPat5 c u)) ≥
      ((n - 4 : ℤ) * (if isW33Tuple c u then -(3 * (6 * 57600 : ℤ)) else (3 * (6 * 38 : ℤ)))) := by
    intro u hu
    have hu_inj : Function.Injective u := (mem_filter.mp hu).2
    let p := extractPat5 c u
    have hp_val : p.Valid 6 := extractPat5_valid c u
    rcases exists_canon5 p hp_val with ⟨π, σ, hval, hrgs, hmin⟩
    let q := (permPat5 π p).map (permFun σ)
    have hq_mem : orbitsTree6.Mem q := mem_of_checkRGSWitness orbits6_complete q hval hrgs hmin
    have hq_noB : patHasBowtieFast q = false := by
      by_contra h
      have ht' : patHasBowtieFast q = true := by cases h1 : patHasBowtieFast q <;> simp_all
      have hrq := patHasBowtieFast_sound ht'
      have hrp := Pat5.hasRainbow_perm π (Pat5.hasRainbow_recolor (permFun_injective σ) hrq)
      exact hno (hasRainbow_of_extractPat5 hu_inj hrp)
    have hball := Pat5Tree.all_sound bowtie_m6_check q hq_mem
    dsimp only [bowtie_m6_ok] at hball
    rw [hq_noB] at hball
    simp only [Bool.false_eq_true, ↓reduceIte] at hball
    rw [balAB20Fast_eq 6 yRow_Bowtie_m6 cert_Bowtie_m6_yS3 q] at hball
    rcases hsd : rainEvalPack6 ws_Bowtie_m6 pack_Bowtie_m6 q with ⟨sd1, sd2⟩
    rw [hsd] at hball
    have hA : balA120 6 yW p = 6 * balA20Fast 6 yW q := by
      rw [← balA120_perm 6 yW π p, ← balA120_recolor yW σ (permPat5 π p), balA120_eq_six_mul_fast]
    have hB : balB120 6 yW p = 6 * balB20Fast 6 yW q := by
      rw [← balB120_perm 6 yW π p, ← balB120_recolor yW σ (permPat5 π p), balB120_eq_six_mul_fast]
    have hW_eq : patIsW33Fast q = isW33Tuple c u := by
      apply Bool.eq_iff_iff.mpr
      rw [patIsW33Fast_iff_prop hval, show isW33Tuple c u = patIsW33Fast p from rfl,
          patIsW33Fast_iff_prop hp_val]
      exact (patIsW33Prop_recolor σ (permPat5 π p)).trans (patIsW33Prop_perm π p)
    have hpack := rainEvalPack6_eq ws_Bowtie_m6 pack_Bowtie_m6 hval
    have hpsd_eq : psdSum p =
        (n - 4 : ℤ) * (rainEvalPack6 ws_Bowtie_m6 pack_Bowtie_m6 q).1 +
        (rainEvalPack6 ws_Bowtie_m6 pack_Bowtie_m6 q).2 := by
      rw [hpack.1, hpack.2]
      dsimp only [psdSum]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hS : v3S5Raw 6 rainMatch6 (vCut6Of4 pack_Bowtie_m6 k) p =
          v3S5Raw 6 rainMatch6 (vCut6Of4 pack_Bowtie_m6 k) q := by
        dsimp only [q]
        rw [v3S5Raw_recolor6 _ σ (permPat5_valid π hp_val), v3S5Raw_perm6]
      have hD : v3D4Raw 6 rainMatch6 (vCut6Of4 pack_Bowtie_m6 k) p =
          v3D4Raw 6 rainMatch6 (vCut6Of4 pack_Bowtie_m6 k) q := by
        dsimp only [q]
        rw [v3D4Raw_recolor6 _ σ (permPat5_valid π hp_val), v3D4Raw_perm6]
      rw [hS, hD]; ring
    rw [hA, hB, hpsd_eq, hsd]
    rw [hW_eq] at hball
    have hx_ge : (3 : ℤ) ≤ (n - 4 : ℤ) := by omega
    generalize (n - 4 : ℤ) = x at hx_ge ⊢
    generalize balA20Fast 6 yW q = a20 at hball ⊢
    generalize balB20Fast 6 yW q = b20 at hball ⊢
    by_cases hW : isW33Tuple c u = true
    · rw [if_pos hW] at hball ⊢
      simp only [decide_eq_true_eq] at hball
      change -(3 * (6 * 57600 : ℤ)) ≤ 3 * (6 * a20 - sd1) - (if 6 * b20 + sd2 > 0 then 6 * b20 + sd2 else 0) at hball
      by_cases he4 : 6 * b20 + sd2 > 0
      · rw [if_pos he4] at hball; nlinarith [hx_ge, hball]
      · rw [if_neg he4] at hball; nlinarith [hx_ge, hball, he4]
    · rw [if_neg hW] at hball ⊢
      simp only [decide_eq_true_eq] at hball
      change (3 * (6 * 38 : ℤ)) ≤ 3 * (6 * a20 - sd1) - (if 6 * b20 + sd2 > 0 then 6 * b20 + sd2 else 0) at hball
      by_cases he4 : 6 * b20 + sd2 > 0
      · rw [if_pos he4] at hball; nlinarith [hx_ge, hball]
      · rw [if_neg he4] at hball; nlinarith [hx_ge, hball, he4]
  let W := (U5 n).filter (fun u => isW33Tuple c u = true)
  let NW := (U5 n).filter (fun u => ¬ (isW33Tuple c u = true))
  have hpart : W.card + NW.card = (U5 n).card := by
    simpa [W, NW] using Finset.card_filter_add_card_filter_not (s := U5 n) (fun u => isW33Tuple c u = true)
  have hsum_lb : ∑ u ∈ U5 n, ((n - 4 : ℤ) * (if isW33Tuple c u then -(3 * (6 * 57600 : ℤ)) else (3 * (6 * 38 : ℤ)))) ≤ 0 := by
    have h1 := Finset.sum_le_sum hpw
    have h2 : ∑ u ∈ U5 n, 3 * (((n - 4 : ℤ) * balA120 6 yW (extractPat5 c u) - balB120 6 yW (extractPat5 c u)) - psdSum (extractPat5 c u)) ≤ 0 := by
      rw [← Finset.mul_sum]; omega
    exact le_trans h1 h2
  have hsum_eval : ∑ u ∈ U5 n, ((n - 4 : ℤ) * (if isW33Tuple c u then -(3 * (6 * 57600 : ℤ)) else (3 * (6 * 38 : ℤ)))) =
      (n - 4 : ℤ) * (18 : ℤ) * (38 * (NW.card : ℤ) - 57600 * (W.card : ℤ)) := by
    rw [← Finset.mul_sum]
    have hs : ∑ u ∈ U5 n, (if isW33Tuple c u then -(3 * (6 * 57600 : ℤ)) else (3 * (6 * 38 : ℤ))) =
        (W.card : ℤ) * (-(3 * (6 * 57600 : ℤ))) + (NW.card : ℤ) * (3 * (6 * 38 : ℤ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (U5 n) (fun u => isW33Tuple c u = true)]
      have s1 : ∑ u ∈ W, (if isW33Tuple c u then -(3 * (6 * 57600 : ℤ)) else (3 * (6 * 38 : ℤ))) =
          (W.card : ℤ) * (-(3 * (6 * 57600 : ℤ))) := by
        trans ∑ _u ∈ W, (-(3 * (6 * 57600 : ℤ)))
        · exact Finset.sum_congr rfl fun u hu => by rw [if_pos (mem_filter.mp hu).2]
        · simp [Finset.sum_const]
      have s2 : ∑ u ∈ NW, (if isW33Tuple c u then -(3 * (6 * 57600 : ℤ)) else (3 * (6 * 38 : ℤ))) =
          (NW.card : ℤ) * (3 * (6 * 38 : ℤ)) := by
        trans ∑ _u ∈ NW, (3 * (6 * 38 : ℤ))
        · exact Finset.sum_congr rfl fun u hu => by rw [if_neg (mem_filter.mp hu).2]
        · simp [Finset.sum_const]
      exact congrArg₂ (· + ·) s1 s2
    rw [hs]; ring
  rw [hsum_eval] at hsum_lb
  have hpos : (0 : ℤ) < (n - 4 : ℤ) * 18 := by omega
  have hineq : 38 * (NW.card : ℤ) - 57600 * (W.card : ℤ) ≤ 0 := by nlinarith
  have hNW : (NW.card : ℤ) = ((U5 n).card : ℤ) - (W.card : ℤ) := by omega
  rw [hNW] at hineq
  have : 19 * ((U5 n).card : ℤ) ≤ 28819 * (W.card : ℤ) := by omega
  exact_mod_cast this

/-- Corollary with clean decimal fraction `3 / 5000 = 0.0006`. -/
theorem bowtie_w33_stability_3_5000 {n t : ℕ} (c : BalancedColoring n 6 t)
    (hn : n = 6 * t + 1) (ht : 1 ≤ t) (hno : ¬ HasRainbow c graphBowtie) :
    3 * (U5 n).card ≤ 5000 * ((U5 n).filter (fun u => isW33Tuple c u = true)).card := by
  have h := bowtie_w33_stability_lb c hn ht hno
  omega

/-- **MAIN TIER A THEOREM 2 — Zero-Exception `Bowtie` for Non-`W_cut(3,3)` Balanced 6-Colorings (`t ≥ 1`)**. -/
theorem hasRainbow_Bowtie_of_no_W33 {n t : ℕ} (c : BalancedColoring n 6 t)
    (hn : n = 6 * t + 1) (ht : 1 ≤ t)
    (hnoW : ∀ u ∈ U5 n, isW33Tuple c u = false) :
    HasRainbow c graphBowtie := by
  by_contra hno
  have hlb := bowtie_w33_stability_lb c hn ht hno
  have hW0 : ((U5 n).filter (fun u => isW33Tuple c u = true)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu; rw [hnoW u hu]; decide
  rw [hW0, mul_zero] at hlb
  have hpos := (card_U5_pos (by omega : 5 ≤ n)).card_pos
  omega

/-- **Google DeepMind `FormalConjectures` `TopEdgeLabeling` Bridge** for `hasRainbow_Bowtie_of_no_W33`. -/
theorem fc_hasRainbow_Bowtie_of_no_W33 {n t : ℕ} (ht : 1 ≤ t) (hn : n = 6 * t + 1)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 6))
    (hbal : Erdos811.EndToEnd.FCIsBalanced C)
    (hnoW : ∀ u ∈ U5 n,
      isW33Tuple (Erdos811.EndToEnd.balancedColoringOfFC (by decide : 0 < 6) hn C hbal) u = false) :
    ∃ f : graphBowtie.Copy ⊤, Erdos811.EndToEnd.FCIsRainbow f.toHom C := by
  have hr := hasRainbow_Bowtie_of_no_W33
    (Erdos811.EndToEnd.balancedColoringOfFC (by decide : 0 < 6) hn C hbal) hn ht hnoW
  exact (Erdos811.EndToEnd.hasRainbow_iff_fc_copy (by decide : 0 < 6) hn C hbal graphBowtie).mp hr

end Erdos811.BowtieStability
