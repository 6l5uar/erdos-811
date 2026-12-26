import Erdos811.K4Ge9Core
import Erdos811.K5MinusP4Bridge
import Erdos811.SlackTheorems
import Erdos811.SlackEndToEnd

/-!
# `K_5 - (P_3 ⊔ K_2)` (`K5_minus_P4`) Core Lemmas & Elementary `m ≥ 11` Theorem

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `native_decide`, 0 `maxHeartbeats`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. `k5MinusP4Free_card_colors_le_seven`: every `K5_minus_P4`-free `Pat5` uses `≤ 7` colors,
   using the 1-line finite covering lemma `omittedP3K2_covers_pair` (any 2 edges of `K_5` lie in
   some `P_3 ⊔ K_2` copy).
2. `k5MinusP4Free_exists_canon7`: canonicalizes any `K5_minus_P4`-free `Pat5` directly into
   `orbitsTree7`.
3. `hasRainbow_K5MinusP4_of_rain5_cert`: generic contradiction driver reusing
   `Erdos811.K4Ge9`'s `rain5` kernel and `Erdos811.FastKernel`'s `balAB20Fast` verbatim.
4. `hasRainbow_K5MinusP4_ge11`: zero-exception elementary proof for **all** `m ≥ 11, t ≥ 1`.
-/

namespace Erdos811.K5MinusP4Ge8

open Finset
open scoped BigOperators
open Erdos811
open Erdos811.K4Ge9

/-! ### Section 1: `≤ 7` Colors & Canonicalization into `orbitsTree7` -/

private def pairOfFin10 : Fin 10 → Fin 5 × Fin 5
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4)
  | 4 => (1, 2) | 5 => (1, 3) | 6 => (1, 4)
  | 7 => (2, 3) | 8 => (2, 4) | 9 => (3, 4)

private def isSameUndir (a b : Fin 5) (u v : Fin 5) : Bool :=
  (a == u && b == v) || (a == v && b == u)

/-- Every pair of edges in `K_5` is covered by some copy of the complement `P_3 ⊔ K_2`
(represented as the 5-tuple `(v0, v1, v2, v3, v4)` whose omitted edges are
`{v0,v4}, {v1,v4}, {v2,v3}`). -/
private lemma isSameUndir_swap (a b u v : Fin 5) :
    isSameUndir b a u v = isSameUndir a b u v := by
  simp only [isSameUndir]
  cases a == u <;> cases b == v <;> cases b == u <;> cases a == v <;> rfl

private def coversPair (vp : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) (i j : Fin 10) : Bool :=
  let (v0, v1, v2, v3, v4) := vp
  let (a1, b1) := pairOfFin10 i
  let (a2, b2) := pairOfFin10 j
  (isSameUndir a1 b1 v0 v4 || isSameUndir a1 b1 v1 v4 || isSameUndir a1 b1 v2 v3) &&
  (isSameUndir a2 b2 v0 v4 || isSameUndir a2 b2 v1 v4 || isSameUndir a2 b2 v2 v3)

private lemma exists_omittedP3K2_covering (i j : Fin 10) :
    ∃ vp ∈ allVPerms5,
      let (v0, v1, v2, v3, v4) := vp
      let (a1, b1) := pairOfFin10 i
      let (a2, b2) := pairOfFin10 j
      (isSameUndir a1 b1 v0 v4 || isSameUndir a1 b1 v1 v4 || isSameUndir a1 b1 v2 v3) = true ∧
      (isSameUndir a2 b2 v0 v4 || isSameUndir a2 b2 v1 v4 || isSameUndir a2 b2 v2 v3) = true := by
  have hall : (List.finRange 10).all (fun a => (List.finRange 10).all (fun b =>
      allVPerms5.any (fun vp => coversPair vp a b))) = true := by decide +kernel
  have h1 := List.all_eq_true.mp hall i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  rcases List.any_eq_true.mp h2 with ⟨vp, hvp, hc⟩
  rcases vp with ⟨v0, v1, v2, v3, v4⟩
  simp only [coversPair, Bool.and_eq_true] at hc
  exact ⟨(v0, v1, v2, v3, v4), hvp, hc.1, hc.2⟩

private lemma hit_pair_rw {p : Fin 10} {e : Fin 5 × Fin 5} {v0 v1 v2 v3 v4 : Fin 5}
    (hp : pairOfFin10 p = e)
    (hh : (isSameUndir (pairOfFin10 p).1 (pairOfFin10 p).2 v0 v4 ||
           isSameUndir (pairOfFin10 p).1 (pairOfFin10 p).2 v1 v4 ||
           isSameUndir (pairOfFin10 p).1 (pairOfFin10 p).2 v2 v3) = true) :
    (isSameUndir e.1 e.2 v0 v4 || isSameUndir e.1 e.2 v1 v4 || isSameUndir e.1 e.2 v2 v3) = true := by
  rw [hp] at hh; exact hh

private lemma pairOfFin10_to_edge (e : Fin 5 × Fin 5) (hlt : e.1.val < e.2.val) :
    ∃ i : Fin 10, pairOfFin10 i = e := by
  rcases e with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd hlt (by decide)
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
    | exact ⟨7, rfl⟩ | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩

private lemma k5p4_hit_false {p : Pat5} (hno : ¬ p.HasRainbow graphK5MinusP4)
    (E : Finset (Fin 5 × Fin 5)) (hE : E = Finset.univ.filter (fun e => e.1.val < e.2.val))
    (e1 e2 : Fin 5 × Fin 5)
    (hbad : ∀ f1 ∈ E, ∀ f2 ∈ E, f1 ≠ f2 → p.edge f1.1 f1.2 = p.edge f2.1 f2.2 →
      (f1 = e1 ∨ f1 = e2) ∧ (f2 = e1 ∨ f2 = e2)) : False := by
  -- Find indices covering e1, e2 (default 0 if not ordered)
  have hcover : ∃ vp ∈ allVPerms5,
      let (v0, v1, v2, v3, v4) := vp
      let hit (f : Fin 5 × Fin 5) : Bool :=
        isSameUndir f.1 f.2 v0 v4 || isSameUndir f.1 f.2 v1 v4 || isSameUndir f.1 f.2 v2 v3
      (e1.1.val < e1.2.val → hit e1 = true) ∧ (e2.1.val < e2.2.val → hit e2 = true) := by
    by_cases h1 : e1.1.val < e1.2.val
    · rcases pairOfFin10_to_edge e1 h1 with ⟨i, hi⟩
      by_cases h2 : e2.1.val < e2.2.val
      · rcases pairOfFin10_to_edge e2 h2 with ⟨j, hj⟩
        rcases exists_omittedP3K2_covering i j with ⟨vp, hvp, hc1, hc2⟩
        exact ⟨vp, hvp, fun _ => hit_pair_rw hi hc1, fun _ => hit_pair_rw hj hc2⟩
      · rcases exists_omittedP3K2_covering i i with ⟨vp, hvp, hc1, _⟩
        exact ⟨vp, hvp, fun _ => hit_pair_rw hi hc1, fun h => absurd h h2⟩
    · by_cases h2 : e2.1.val < e2.2.val
      · rcases pairOfFin10_to_edge e2 h2 with ⟨j, hj⟩
        rcases exists_omittedP3K2_covering j j with ⟨vp, hvp, hc2, _⟩
        exact ⟨vp, hvp, fun h => absurd h h1, fun _ => hit_pair_rw hj hc2⟩
      · exact ⟨(0, 1, 2, 3, 4), by decide, fun h => absurd h h1, fun h => absurd h h2⟩
  rcases hcover with ⟨vp, hvp, hh1, hh2⟩
  rcases vp with ⟨v0, v1, v2, v3, v4⟩
  have hnd := allVPerms5_nodup (v0, v1, v2, v3, v4) hvp
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  rcases hnd with ⟨⟨n01, n02, n03, n04⟩, ⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩
  let fn : Fin 5 → Fin 5 | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
  have hinj : Function.Injective fn := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp only [fn] at hij
    all_goals first | rfl | exact (n01 hij).elim | exact (n01 hij.symm).elim |
      exact (n02 hij).elim | exact (n02 hij.symm).elim | exact (n03 hij).elim | exact (n03 hij.symm).elim |
      exact (n04 hij).elim | exact (n04 hij.symm).elim | exact (n12 hij).elim | exact (n12 hij.symm).elim |
      exact (n13 hij).elim | exact (n13 hij.symm).elim | exact (n14 hij).elim | exact (n14 hij.symm).elim |
      exact (n23 hij).elim | exact (n23 hij.symm).elim | exact (n24 hij).elim | exact (n24 hij.symm).elim |
      exact (n34 hij).elim | exact (n34 hij.symm).elim
  have hnorm : ∀ a b : Fin 5, a ≠ b →
      ∃ f ∈ E, p.edge f.1 f.2 = p.edge a b ∧ (f = (a, b) ∨ f = (b, a)) := by
    intro a b hab
    by_cases hlt : a.val < b.val
    · exact ⟨(a, b), by rw [hE]; exact mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl, Or.inl rfl⟩
    · have hlt' : b.val < a.val := by omega
      exact ⟨(b, a), by rw [hE]; exact mem_filter.mpr ⟨mem_univ _, hlt'⟩, p.edge_symm b a, Or.inr rfl⟩
  have hmiss : ∀ a b : Fin 5, graphK5MinusP4.Adj a b →
      isSameUndir (fn a) (fn b) v0 v4 = false ∧
      isSameUndir (fn a) (fn b) v1 v4 = false ∧
      isSameUndir (fn a) (fn b) v2 v3 = false := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [graphK5MinusP4, graphOfEdges, mkGraph, adjOfEdges] at hab
    all_goals
      simp [isSameUndir, fn, n01, n02, n03, n04, n12, n13, n14, n23, n24, n34,
        Ne.symm n01, Ne.symm n02, Ne.symm n03, Ne.symm n04, Ne.symm n12, Ne.symm n13,
        Ne.symm n14, Ne.symm n23, Ne.symm n24, Ne.symm n34]
  apply hno
  refine ⟨⟨fn, hinj⟩, fun a b d e hab hde hcol => ?_⟩
  by_contra hsn
  have hfa_ne : fn a ≠ fn b := fun h => graphK5MinusP4.ne_of_adj hab (hinj h)
  have hfd_ne : fn d ≠ fn e := fun h => graphK5MinusP4.ne_of_adj hde (hinj h)
  rcases hnorm (fn a) (fn b) hfa_ne with ⟨f1, hf1, hf1c, hf1e⟩
  rcases hnorm (fn d) (fn e) hfd_ne with ⟨f2, hf2, hf2c, hf2e⟩
  have hf_ne : f1 ≠ f2 := by
    intro heq
    apply hsn
    rcases hf1e with rfl | rfl <;> rcases hf2e with rfl | rfl
    · have := Prod.mk.inj heq; rw [hinj this.1, hinj this.2]
    · have := Prod.mk.inj heq; rw [hinj this.1, hinj this.2, Sym2.eq_swap]
    · have := Prod.mk.inj heq; rw [hinj this.1, hinj this.2, Sym2.eq_swap]
    · have := Prod.mk.inj heq; rw [hinj this.1, hinj this.2]
  have hf_col : p.edge f1.1 f1.2 = p.edge f2.1 f2.2 := hf1c.trans (hcol.trans hf2c.symm)
  have hhit := (hbad f1 hf1 f2 hf2 hf_ne hf_col).1
  have hf1_lt : f1.1.val < f1.2.val :=
    (mem_filter.mp (show f1 ∈ Finset.univ.filter (fun e : Fin 5 × Fin 5 => e.1.val < e.2.val) from hE ▸ hf1)).2
  have hm := hmiss a b hab
  have hsym_f : ∀ u v : Fin 5, isSameUndir f1.1 f1.2 u v = isSameUndir (fn a) (fn b) u v := by
    intro u v; rcases hf1e with rfl | rfl
    · rfl
    · exact isSameUndir_swap _ _ _ _
  rcases hhit with rfl | rfl
  · have ht := hh1 hf1_lt; simp only [hsym_f, hm.1, hm.2.1, hm.2.2, Bool.or_self] at ht; cases ht
  · have ht := hh2 hf1_lt; simp only [hsym_f, hm.1, hm.2.1, hm.2.2, Bool.or_self] at ht; cases ht

/-- Every `K_5 - (P_3 ⊔ K_2)`-free `Pat5` uses at most 7 distinct colors. -/
lemma k5MinusP4Free_card_colors_le_seven {p : Pat5} (hno : ¬ p.HasRainbow graphK5MinusP4) :
    p.toList.toFinset.card ≤ 7 := by
  by_contra hgt; push Not at hgt
  let E : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun e => e.1.val < e.2.val)
  have hE_card : E.card = 10 := by decide
  have hE_img : E.image (fun e => p.edge e.1 e.2) = p.toList.toFinset := by
    ext x
    simp only [mem_image, E, mem_filter, mem_univ, true_and, List.mem_toFinset, Pat5.toList,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨i, j⟩, hij, rfl⟩
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [Pat5.edge]
    · intro hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(0, 1), by decide, rfl⟩
      · exact ⟨(0, 2), by decide, rfl⟩
      · exact ⟨(0, 3), by decide, rfl⟩
      · exact ⟨(0, 4), by decide, rfl⟩
      · exact ⟨(1, 2), by decide, rfl⟩
      · exact ⟨(1, 3), by decide, rfl⟩
      · exact ⟨(1, 4), by decide, rfl⟩
      · exact ⟨(2, 3), by decide, rfl⟩
      · exact ⟨(2, 4), by decide, rfl⟩
      · exact ⟨(3, 4), by decide, rfl⟩
  let colFib (c : ℕ) := E.filter (fun e => p.edge e.1 e.2 = c)
  let C := p.toList.toFinset
  have hsum_fib : ∑ c ∈ C, (colFib c).card = 10 := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun e : Fin 5 × Fin 5 => p.edge e.1 e.2)
      (s := E) (t := C) (by intro e he; dsimp only [C]; rw [← hE_img]; exact mem_image_of_mem _ he)
    simpa [colFib, hE_card] using h1.symm
  have hpos : ∀ c ∈ C, 1 ≤ (colFib c).card := by
    intro c hc; dsimp only [C] at hc; rw [← hE_img] at hc; rcases mem_image.mp hc with ⟨e, he, rfl⟩
    exact Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
  have hsum_exc : ∑ c ∈ C, ((colFib c).card - 1) ≤ 2 := by
    have hC_gt : 7 < C.card := hgt
    have hadd : ∑ c ∈ C, ((colFib c).card - 1) + C.card = ∑ c ∈ C, (colFib c).card := by
      have hc1 : C.card = ∑ _c ∈ C, 1 := by simp
      rw [hc1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c hc => by have := hpos c hc; omega
    omega
  let badCols := C.filter (fun c => 2 ≤ (colFib c).card)
  have hmem_bad : ∀ f1 ∈ E, ∀ f2 ∈ E, f1 ≠ f2 → p.edge f1.1 f1.2 = p.edge f2.1 f2.2 →
      p.edge f1.1 f1.2 ∈ badCols := by
    intro f1 hf1 f2 hf2 hfne hfeq
    refine mem_filter.mpr ⟨by dsimp only [C]; rw [← hE_img]; exact mem_image_of_mem _ hf1, ?_⟩
    have hsub : ({f1, f2} : Finset _) ⊆ colFib (p.edge f1.1 f1.2) := by
      intro e he; rcases mem_insert.mp he with rfl | he'
      · exact mem_filter.mpr ⟨hf1, rfl⟩
      · rw [mem_singleton.mp he']; exact mem_filter.mpr ⟨hf2, hfeq.symm⟩
    calc 2 = ({f1, f2} : Finset _).card := by rw [Finset.card_pair hfne]
      _ ≤ _ := Finset.card_le_card hsub
  have hbad_cols_le : badCols.card ≤ 2 := by
    calc badCols.card = ∑ _c ∈ badCols, 1 := by simp
      _ ≤ ∑ c ∈ badCols, ((colFib c).card - 1) := Finset.sum_le_sum fun c hc => by
          have := (mem_filter.mp hc).2; omega
      _ ≤ ∑ c ∈ C, ((colFib c).card - 1) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ 2 := hsum_exc
  have hbad_card : ∀ c ∈ badCols, (colFib c).card = 2 ∨ (colFib c).card = 3 := by
    intro c hc
    have hge := (mem_filter.mp hc).2
    have hle : (colFib c).card - 1 ≤ 2 :=
      le_trans (Finset.single_le_sum (f := fun x => (colFib x).card - 1)
        (fun _ _ => Nat.zero_le _) (mem_filter.mp hc).1) hsum_exc
    omega
  by_cases hbc0 : badCols.card = 0
  · refine k5p4_hit_false hno E rfl (0, 1) (0, 2) fun f1 hf1 f2 hf2 hfne hfeq => ?_
    have hc := Finset.card_pos.mpr ⟨_, hmem_bad f1 hf1 f2 hf2 hfne hfeq⟩; omega
  · by_cases hbc1 : badCols.card = 1
    · rcases Finset.card_eq_one.mp hbc1 with ⟨c1, hc1⟩
      have hc1_mem : c1 ∈ badCols := hc1 ▸ mem_singleton_self c1
      rcases hbad_card c1 hc1_mem with hcard2 | hcard3
      · rcases Finset.card_eq_two.mp hcard2 with ⟨e1, e2, _, hset⟩
        refine k5p4_hit_false hno E rfl e1 e2 fun f1 hf1 f2 hf2 hfne hfeq => ?_
        have hfc : p.edge f1.1 f1.2 = c1 := by
          have hm := hmem_bad f1 hf1 f2 hf2 hfne hfeq; rw [hc1, mem_singleton] at hm; exact hm
        have hf1m : f1 ∈ ({e1, e2} : Finset _) := hset ▸ mem_filter.mpr ⟨hf1, hfc⟩
        have hf2m : f2 ∈ ({e1, e2} : Finset _) := hset ▸ mem_filter.mpr ⟨hf2, hfeq.symm.trans hfc⟩
        exact ⟨by simpa [mem_insert, mem_singleton] using hf1m,
               by simpa [mem_insert, mem_singleton] using hf2m⟩
      · -- Exactly 1 color appears 3 times: omit ANY 2 of those 3 edges, leaving 1 edge of color c1!
        rcases Finset.card_eq_three.mp hcard3 with ⟨e1, e2, e3, h12, h13, h23, hset⟩
        -- Build explicit P_3 ⊔ K_2 covering e1, e2 (wait: need ALL pairs of {e1,e2,e3} not in remaining 7!)
        -- Wait: if we omit e1 and e2, e3 remains with a UNIQUE color c1 among the 7 remaining edges!
        have he1m : e1 ∈ E := (mem_filter.mp (hset ▸ mem_insert_self e1 _)).1
        have he2m : e2 ∈ E := (mem_filter.mp (hset ▸ mem_insert_of_mem (mem_insert_self e2 _))).1
        have hcov : ∃ vp ∈ allVPerms5,
            let (v0, v1, v2, v3, v4) := vp
            let hit (f : Fin 5 × Fin 5) : Bool :=
              isSameUndir f.1 f.2 v0 v4 || isSameUndir f.1 f.2 v1 v4 || isSameUndir f.1 f.2 v2 v3
            hit e1 = true ∧ hit e2 = true := by
          rcases pairOfFin10_to_edge e1 (mem_filter.mp he1m).2 with ⟨i, hi⟩
          rcases pairOfFin10_to_edge e2 (mem_filter.mp he2m).2 with ⟨j, hj⟩
          rcases exists_omittedP3K2_covering i j with ⟨vp, hvp, hc1', hc2'⟩
          exact ⟨vp, hvp, hit_pair_rw hi hc1', hit_pair_rw hj hc2'⟩
        rcases hcov with ⟨⟨v0, v1, v2, v3, v4⟩, hvp, hh1, hh2⟩
        have hnd := allVPerms5_nodup (v0, v1, v2, v3, v4) hvp
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true] at hnd
        rcases hnd with ⟨⟨n01, n02, n03, n04⟩, ⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩
        let fn : Fin 5 → Fin 5 | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
        have hinj : Function.Injective fn := by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp only [fn] at hij
          all_goals first | rfl | exact (n01 hij).elim | exact (n01 hij.symm).elim |
            exact (n02 hij).elim | exact (n02 hij.symm).elim | exact (n03 hij).elim | exact (n03 hij.symm).elim |
            exact (n04 hij).elim | exact (n04 hij.symm).elim | exact (n12 hij).elim | exact (n12 hij.symm).elim |
            exact (n13 hij).elim | exact (n13 hij.symm).elim | exact (n14 hij).elim | exact (n14 hij.symm).elim |
            exact (n23 hij).elim | exact (n23 hij.symm).elim | exact (n24 hij).elim | exact (n24 hij.symm).elim |
            exact (n34 hij).elim | exact (n34 hij.symm).elim
        have hmiss : ∀ a b : Fin 5, graphK5MinusP4.Adj a b →
            isSameUndir (fn a) (fn b) v0 v4 = false ∧
            isSameUndir (fn a) (fn b) v1 v4 = false ∧
            isSameUndir (fn a) (fn b) v2 v3 = false := by
          intro a b hab
          fin_cases a <;> fin_cases b <;>
            simp [graphK5MinusP4, graphOfEdges, mkGraph, adjOfEdges] at hab
          all_goals
            simp [isSameUndir, fn, n01, n02, n03, n04, n12, n13, n14, n23, n24, n34,
              Ne.symm n01, Ne.symm n02, Ne.symm n03, Ne.symm n04, Ne.symm n12, Ne.symm n13,
              Ne.symm n14, Ne.symm n23, Ne.symm n24, Ne.symm n34]
        have hnorm : ∀ a b : Fin 5, a ≠ b →
            ∃ f ∈ E, p.edge f.1 f.2 = p.edge a b ∧ (f = (a, b) ∨ f = (b, a)) := by
          intro a b hab
          by_cases hlt : a.val < b.val
          · exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl, Or.inl rfl⟩
          · have hlt' : b.val < a.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hab (Fin.ext h.symm))
            exact ⟨(b, a), mem_filter.mpr ⟨mem_univ _, hlt'⟩, p.edge_symm b a, Or.inr rfl⟩
        apply hno
        refine ⟨⟨fn, hinj⟩, fun a b d e hab hde hcol => ?_⟩
        by_contra hsn
        rcases hnorm (fn a) (fn b) (fun h => graphK5MinusP4.ne_of_adj hab (hinj h)) with ⟨f1, hf1, hf1c, hf1e⟩
        rcases hnorm (fn d) (fn e) (fun h => graphK5MinusP4.ne_of_adj hde (hinj h)) with ⟨f2, hf2, hf2c, hf2e⟩
        have hf_ne : f1 ≠ f2 := fun heq => hsn (by
          rcases hf1e with rfl | rfl <;> rcases hf2e with rfl | rfl <;>
          · have := Prod.mk.inj heq; simp [hinj this.1, hinj this.2, Sym2.eq_swap])
        have hfc : p.edge f1.1 f1.2 = c1 := by
          have hm := hmem_bad f1 hf1 f2 hf2 hf_ne (hf1c.trans (hcol.trans hf2c.symm))
          rw [hc1, mem_singleton] at hm; exact hm
        have hne12 : ∀ (x y : Fin 5) (f : Fin 5 × Fin 5), graphK5MinusP4.Adj x y →
            (f = (fn x, fn y) ∨ f = (fn y, fn x)) → f ≠ e1 ∧ f ≠ e2 := by
          intro x y f hxy hfe
          have hm := hmiss x y hxy
          have hsf : ∀ u v, isSameUndir f.1 f.2 u v = isSameUndir (fn x) (fn y) u v := fun u v => by
            rcases hfe with rfl | rfl
            · rfl
            · exact isSameUndir_swap _ _ _ _
          constructor <;> intro h <;> subst h
          · simp only [hsf, hm.1, hm.2.1, hm.2.2, Bool.or_self] at hh1; cases hh1
          · simp only [hsf, hm.1, hm.2.1, hm.2.2, Bool.or_self] at hh2; cases hh2
        have h1' := hne12 a b f1 hab hf1e
        have h2' := hne12 d e f2 hde hf2e
        have hf1m : f1 ∈ ({e1, e2, e3} : Finset _) := hset ▸ mem_filter.mpr ⟨hf1, hfc⟩
        have hf2m : f2 ∈ ({e1, e2, e3} : Finset _) := hset ▸ mem_filter.mpr ⟨hf2, (hf1c.trans (hcol.trans hf2c.symm)).symm.trans hfc⟩
        simp only [mem_insert, mem_singleton] at hf1m hf2m
        have fe1 : f1 = e3 := by rcases hf1m with h | h | h; exact (h1'.1 h).elim; exact (h1'.2 h).elim; exact h
        have fe2 : f2 = e3 := by rcases hf2m with h | h | h; exact (h2'.1 h).elim; exact (h2'.2 h).elim; exact h
        exact hf_ne (fe1.trans fe2.symm)
    · -- Exactly 2 colors each appear twice: omit 1 edge from EACH color!
      have hbc2 : badCols.card = 2 := by omega
      rcases Finset.card_eq_two.mp hbc2 with ⟨c1, c2, h12c, hsetc⟩
      have hc1_mem : c1 ∈ badCols := hsetc ▸ mem_insert_self c1 _
      have hc2_mem : c2 ∈ badCols := hsetc ▸ mem_insert_of_mem (mem_singleton_self c2)
      have hcard_each : (colFib c1).card = 2 ∧ (colFib c2).card = 2 := by
        have hsum2 : ((colFib c1).card - 1) + ((colFib c2).card - 1) ≤ 2 := by
          have hsub : badCols ⊆ C := fun x hx => (mem_filter.mp hx).1
          have := Finset.sum_le_sum_of_subset (f := fun c => (colFib c).card - 1) hsub
          rw [hsetc, Finset.sum_pair h12c] at this; omega
        have g1 := (mem_filter.mp hc1_mem).2; have g2 := (mem_filter.mp hc2_mem).2; omega
      rcases Finset.card_eq_two.mp hcard_each.1 with ⟨e1, e2, he12, hs1⟩
      rcases Finset.card_eq_two.mp hcard_each.2 with ⟨f1, f2, hf12, hs2⟩
      have he1E : e1 ∈ E := by
        have h : e1 ∈ colFib c1 := by rw [hs1]; exact mem_insert_self e1 _
        exact (mem_filter.mp h).1
      have hf1E : f1 ∈ E := by
        have h : f1 ∈ colFib c2 := by rw [hs2]; exact mem_insert_self f1 _
        exact (mem_filter.mp h).1
      have hcov : ∃ vp ∈ allVPerms5,
          let (v0, v1, v2, v3, v4) := vp
          let hit (f : Fin 5 × Fin 5) : Bool :=
            isSameUndir f.1 f.2 v0 v4 || isSameUndir f.1 f.2 v1 v4 || isSameUndir f.1 f.2 v2 v3
          hit e1 = true ∧ hit f1 = true := by
        rcases pairOfFin10_to_edge e1 (mem_filter.mp he1E).2 with ⟨i, hi⟩
        rcases pairOfFin10_to_edge f1 (mem_filter.mp hf1E).2 with ⟨j, hj⟩
        rcases exists_omittedP3K2_covering i j with ⟨vp, hvp, hc1', hc2'⟩
        exact ⟨vp, hvp, hit_pair_rw hi hc1', hit_pair_rw hj hc2'⟩
      rcases hcov with ⟨⟨v0, v1, v2, v3, v4⟩, hvp, hh1, hh2⟩
      have hnd := allVPerms5_nodup (v0, v1, v2, v3, v4) hvp
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hnd
      rcases hnd with ⟨⟨n01, n02, n03, n04⟩, ⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩
      let fn : Fin 5 → Fin 5 | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
      have hinj : Function.Injective fn := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp only [fn] at hij
        all_goals first | rfl | exact (n01 hij).elim | exact (n01 hij.symm).elim |
          exact (n02 hij).elim | exact (n02 hij.symm).elim | exact (n03 hij).elim | exact (n03 hij.symm).elim |
          exact (n04 hij).elim | exact (n04 hij.symm).elim | exact (n12 hij).elim | exact (n12 hij.symm).elim |
          exact (n13 hij).elim | exact (n13 hij.symm).elim | exact (n14 hij).elim | exact (n14 hij.symm).elim |
          exact (n23 hij).elim | exact (n23 hij.symm).elim | exact (n24 hij).elim | exact (n24 hij.symm).elim |
          exact (n34 hij).elim | exact (n34 hij.symm).elim
      have hmiss : ∀ a b : Fin 5, graphK5MinusP4.Adj a b →
          isSameUndir (fn a) (fn b) v0 v4 = false ∧
          isSameUndir (fn a) (fn b) v1 v4 = false ∧
          isSameUndir (fn a) (fn b) v2 v3 = false := by
        intro a b hab
        fin_cases a <;> fin_cases b <;>
          simp [graphK5MinusP4, graphOfEdges, mkGraph, adjOfEdges] at hab
        all_goals
          simp [isSameUndir, fn, n01, n02, n03, n04, n12, n13, n14, n23, n24, n34,
            Ne.symm n01, Ne.symm n02, Ne.symm n03, Ne.symm n04, Ne.symm n12, Ne.symm n13,
            Ne.symm n14, Ne.symm n23, Ne.symm n24, Ne.symm n34]
      have hnorm : ∀ a b : Fin 5, a ≠ b →
          ∃ f ∈ E, p.edge f.1 f.2 = p.edge a b ∧ (f = (a, b) ∨ f = (b, a)) := by
        intro a b hab
        by_cases hlt : a.val < b.val
        · exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl, Or.inl rfl⟩
        · exact ⟨(b, a), mem_filter.mpr ⟨mem_univ _, Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hab (Fin.ext h.symm))⟩, p.edge_symm b a, Or.inr rfl⟩
      apply hno
      refine ⟨⟨fn, hinj⟩, fun a b d e hab hde hcol => ?_⟩
      by_contra hsn
      rcases hnorm (fn a) (fn b) (fun h => graphK5MinusP4.ne_of_adj hab (hinj h)) with ⟨g1, hg1, hg1c, hg1e⟩
      rcases hnorm (fn d) (fn e) (fun h => graphK5MinusP4.ne_of_adj hde (hinj h)) with ⟨g2, hg2, hg2c, hg2e⟩
      have hg_ne : g1 ≠ g2 := fun heq => hsn (by
        rcases hg1e with rfl | rfl <;> rcases hg2e with rfl | rfl <;>
        · have := Prod.mk.inj heq; simp [hinj this.1, hinj this.2, Sym2.eq_swap])
      have hg_col : p.edge g1.1 g1.2 = p.edge g2.1 g2.2 := hg1c.trans (hcol.trans hg2c.symm)
      have hne12 : ∀ (x y : Fin 5) (f : Fin 5 × Fin 5), graphK5MinusP4.Adj x y →
          (f = (fn x, fn y) ∨ f = (fn y, fn x)) → f ≠ e1 ∧ f ≠ f1 := by
        intro x y f hxy hfe
        have hm := hmiss x y hxy
        have hsf : ∀ u v, isSameUndir f.1 f.2 u v = isSameUndir (fn x) (fn y) u v := fun u v => by
          rcases hfe with rfl | rfl
          · rfl
          · exact isSameUndir_swap _ _ _ _
        constructor <;> intro h <;> subst h
        · simp only [hsf, hm.1, hm.2.1, hm.2.2, Bool.or_self] at hh1; cases hh1
        · simp only [hsf, hm.1, hm.2.1, hm.2.2, Bool.or_self] at hh2; cases hh2
      have h1' := hne12 a b g1 hab hg1e
      have h2' := hne12 d e g2 hde hg2e
      have hgc : p.edge g1.1 g1.2 = c1 ∨ p.edge g1.1 g1.2 = c2 := by
        have hm := hmem_bad g1 hg1 g2 hg2 hg_ne hg_col
        rw [hsetc, mem_insert, mem_singleton] at hm; exact hm
      rcases hgc with hc | hc
      · have m1 : g1 ∈ ({e1, e2} : Finset _) := hs1 ▸ mem_filter.mpr ⟨hg1, hc⟩
        have m2 : g2 ∈ ({e1, e2} : Finset _) := hs1 ▸ mem_filter.mpr ⟨hg2, hg_col.symm.trans hc⟩
        simp only [mem_insert, mem_singleton] at m1 m2
        exact hg_ne ((m1.resolve_left h1'.1).trans (m2.resolve_left h2'.1).symm)
      · have m1 : g1 ∈ ({f1, f2} : Finset _) := hs2 ▸ mem_filter.mpr ⟨hg1, hc⟩
        have m2 : g2 ∈ ({f1, f2} : Finset _) := hs2 ▸ mem_filter.mpr ⟨hg2, hg_col.symm.trans hc⟩
        simp only [mem_insert, mem_singleton] at m1 m2
        exact hg_ne ((m1.resolve_left h1'.2).trans (m2.resolve_left h2'.2).symm)

private lemma isRGS_valid7_of_card_le' {q : Pat5} (hrgs : q.IsRGS) (hcard : q.toList.toFinset.card ≤ 7) :
    q.Valid 7 := by
  rcases hrgs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hcov : ∀ (s : Finset ℕ) (x : ℕ), (∀ k, k ∈ s ↔ k < s.card) →
      x ≤ s.card → ∀ k, k ∈ insert x s ↔ k < (insert x s).card := by
    intro s x hs hx k
    by_cases hmem : x ∈ s
    · rw [Finset.insert_eq_of_mem hmem]; exact hs k
    · have hx_eq : x = s.card := by have := (hs x).not.mp hmem; omega
      rw [Finset.card_insert_of_notMem hmem, Finset.mem_insert, hs k]; omega
  let s0 : Finset ℕ := {q.e0}
  have c0 : ∀ k, k ∈ s0 ↔ k < s0.card := fun k => by simp [s0, h0]
  let s1 := insert q.e1 s0
  have c1 : ∀ k, k ∈ s1 ↔ k < s1.card := hcov s0 q.e1 c0 (by
    change q.e1 ≤ ({q.e0} : Finset ℕ).card; simp; exact h1)
  have hmax_mem : ∀ (a b : ℕ), max a b = a ∨ max a b = b := fun a b => by
    by_cases h : a ≤ b <;> [exact Or.inr (max_eq_right h); exact Or.inl (max_eq_left (by omega))]
  have hstep : ∀ (s : Finset ℕ) (x m : ℕ), (∀ k, k ∈ s ↔ k < s.card) →
      m ∈ s → x ≤ m + 1 → ∀ k, k ∈ insert x s ↔ k < (insert x s).card := fun s x m hs hm hx =>
    hcov s x hs (by have := (hs m).mp hm; omega)
  have hm0 : 0 ∈ s0 := by simp [s0, h0]
  have hm1_mx : max 0 q.e1 ∈ s1 := by
    rcases hmax_mem 0 q.e1 with he | he <;> rw [he]
    · exact mem_insert_of_mem hm0
    · exact mem_insert_self _ _
  let s2 := insert q.e2 s1
  have c2 := hstep s1 q.e2 _ c1 hm1_mx h2
  have hm2_mx : max (max 0 q.e1) q.e2 ∈ s2 := by
    rcases hmax_mem _ q.e2 with he | he <;> rw [he]; exact mem_insert_of_mem hm1_mx; exact mem_insert_self _ _
  let s3 := insert q.e3 s2
  have c3 := hstep s2 q.e3 _ c2 hm2_mx h3
  have hm3_mx : max (max (max 0 q.e1) q.e2) q.e3 ∈ s3 := by
    rcases hmax_mem _ q.e3 with he | he <;> rw [he]; exact mem_insert_of_mem hm2_mx; exact mem_insert_self _ _
  let s4 := insert q.e4 s3
  have c4 := hstep s3 q.e4 _ c3 hm3_mx h4
  have hm4_mx : max (max (max (max 0 q.e1) q.e2) q.e3) q.e4 ∈ s4 := by
    rcases hmax_mem _ q.e4 with he | he <;> rw [he]; exact mem_insert_of_mem hm3_mx; exact mem_insert_self _ _
  let s5 := insert q.e5 s4
  have c5 := hstep s4 q.e5 _ c4 hm4_mx h5
  have hm5_mx : max (max (max (max (max 0 q.e1) q.e2) q.e3) q.e4) q.e5 ∈ s5 := by
    rcases hmax_mem _ q.e5 with he | he <;> rw [he]; exact mem_insert_of_mem hm4_mx; exact mem_insert_self _ _
  let s6 := insert q.e6 s5
  have c6 := hstep s5 q.e6 _ c5 hm5_mx h6
  have hm6_mx : max (max (max (max (max (max 0 q.e1) q.e2) q.e3) q.e4) q.e5) q.e6 ∈ s6 := by
    rcases hmax_mem _ q.e6 with he | he <;> rw [he]; exact mem_insert_of_mem hm5_mx; exact mem_insert_self _ _
  let s7 := insert q.e7 s6
  have c7 := hstep s6 q.e7 _ c6 hm6_mx h7
  have hm7_mx : max (max (max (max (max (max (max 0 q.e1) q.e2) q.e3) q.e4) q.e5) q.e6) q.e7 ∈ s7 := by
    rcases hmax_mem _ q.e7 with he | he <;> rw [he]; exact mem_insert_of_mem hm6_mx; exact mem_insert_self _ _
  let s8 := insert q.e8 s7
  have c8 := hstep s7 q.e8 _ c7 hm7_mx h8
  have hm8_mx : max (max (max (max (max (max (max (max 0 q.e1) q.e2) q.e3) q.e4) q.e5) q.e6) q.e7) q.e8 ∈ s8 := by
    rcases hmax_mem _ q.e8 with he | he <;> rw [he]; exact mem_insert_of_mem hm7_mx; exact mem_insert_self _ _
  let s9 := insert q.e9 s8
  have c9 := hstep s8 q.e9 _ c8 hm8_mx h9
  have hsub9 : s9 ⊆ q.toList.toFinset := by
    intro z hz
    simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, mem_insert, mem_singleton] at hz
    simp only [List.mem_toFinset, Pat5.toList, List.mem_cons, List.not_mem_nil, or_false]
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hlt7 : ∀ z ∈ s9, z < 7 := fun z hz =>
    lt_of_lt_of_le ((c9 z).mp hz) (le_trans (Finset.card_le_card hsub9) hcard)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact hlt7 _ (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0])

/-- Canonicalize any `K_5 - (P_3 ⊔ K_2)`-free `Pat5` directly into `orbitsTree7`. -/
lemma k5MinusP4Free_exists_canon7 {m : ℕ} {p : Pat5} (hp : p.Valid m)
    (hno : ¬ p.HasRainbow graphK5MinusP4) :
    ∃ (π : Equiv.Perm (Fin 5)) (σ : Equiv.Perm (Fin m)),
      let q := (permPat5 π p).map (permFun σ)
      q.Valid 7 ∧ orbitsTree7.Mem q := by
  rcases exists_canon5 p hp with ⟨π, σ, _, hrgs, hmin⟩
  refine ⟨π, σ, ?_⟩
  let q := (permPat5 π p).map (permFun σ)
  have hq_no : ¬ q.HasRainbow graphK5MinusP4 := fun hrq =>
    hno (Pat5.hasRainbow_perm π (Pat5.hasRainbow_recolor (permFun_injective σ) hrq))
  have hq_val7 : q.Valid 7 := isRGS_valid7_of_card_le' hrgs (k5MinusP4Free_card_colors_le_seven hq_no)
  exact ⟨hq_val7, mem_of_checkRGSWitness orbits7_complete q hq_val7 hrgs hmin⟩

/-! ### Section 2: Generic 5-Value `rain5` Contradiction Driver -/

private lemma list_getD_mem_of_lt {α : Type*} (l : List α) (d : α) {k : ℕ}
    (hk : k < l.length) : l.getD k d ∈ l := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero => exact List.mem_cons_self
    | succ k' => exact List.mem_cons_of_mem a (ih (Nat.lt_of_succ_lt_succ hk))

private lemma intPos_sound {z : ℤ} (h : intPos z = true) : (1 : ℤ) ≤ z := by
  cases z with
  | ofNat n => cases n with
    | zero => cases h
    | succ k => exact Int.ofNat_le.mpr (Nat.succ_pos k)
  | negSucc _ => cases h

/-- Generic end-to-end contradiction driver for `K_5 - (P_3 ⊔ K_2)` from a verified `rain5` cert. -/
theorem hasRainbow_K5MinusP4_of_rain5_cert {n m t t0 : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (hm7 : 7 ≤ m) (ht : t0 ≤ t) (hn5 : 5 ≤ m * t0 + 1)
    (yRow : YRowFn) (hS3 : checkYRowS3 yRow = true)
    (ws : List ℤ) (pack : Pack5)
    (hws : ∀ w ∈ ws, (0 : ℤ) ≤ w)
    (hpwf : packWf ws pack = true)
    (hcheck : orbitsTree7.all (fun p =>
      if patHasK5MinusP4Bool p then true
      else
        match balAB20Fast m yRow p, rain5EvalPack m ws pack p with
        | (a20, b20), (s5, d4) =>
          let gv := a20 - s5
          let dv := b20 + d4
          intPos gv && intPos (((m * t0 + 1 : ℤ) - 4) * gv - dv)) = true) :
    HasRainbow c graphK5MinusP4 := by
  by_contra hno
  let yW := yWOfRow yRow
  have hn5_act : 5 ≤ n := by have : m * t0 ≤ m * t := Nat.mul_le_mul_left m ht; omega
  let psdSum (p : Pat5) : ℤ :=
    6 * ∑ k ∈ Finset.range ws.length,
      ws.getD k 0 * ((n - 4 : ℤ) * v5S5Raw m (cutValAt pack k) p + v5D4Raw m (cutValAt pack k) p)
  have hpsd_nonneg : (0 : ℤ) ≤ ∑ u ∈ U5 n, psdSum (extractPat5 c u) := by
    dsimp only [psdSum]
    rw [← Finset.mul_sum]
    refine mul_nonneg (by decide) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_
    have hwk : (0 : ℤ) ≤ ws.getD k 0 := hws _ (list_getD_mem_of_lt ws 0 (Finset.mem_range.mp hk))
    rw [← Finset.mul_sum]
    exact mul_nonneg hwk (sum_rain5_psd_nonneg c hn5_act (cutValAt pack k))
  have hbal0 := sum_balance_eq_zero c hn hn5_act yW
  have htot_le : ∑ u ∈ U5 n,
      (((n - 4 : ℤ) * balA120 m yW (extractPat5 c u) - balB120 m yW (extractPat5 c u)) -
       psdSum (extractPat5 c u)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, hbal0]; omega
  have hpw : ∀ u ∈ U5 n,
      (0 : ℤ) < ((n - 4 : ℤ) * balA120 m yW (extractPat5 c u) - balB120 m yW (extractPat5 c u)) -
                psdSum (extractPat5 c u) := by
    intro u hu
    have hu_inj : Function.Injective u := (mem_filter.mp hu).2
    let p := extractPat5 c u
    have hp_val : p.Valid m := extractPat5_valid c u
    have hp_no : ¬ p.HasRainbow graphK5MinusP4 := fun hrp =>
      hno (hasRainbow_of_extractPat5 hu_inj hrp)
    rcases k5MinusP4Free_exists_canon7 hp_val hp_no with ⟨π, σ, hq_val7, hq_mem⟩
    let q := (permPat5 π p).map (permFun σ)
    have hq_bool : patHasK5MinusP4Bool q = false := by
      cases hb : patHasK5MinusP4Bool q with
      | false => rfl
      | true =>
        exact (hp_no (Pat5.hasRainbow_perm π
          (Pat5.hasRainbow_recolor (permFun_injective σ) (patHasK5MinusP4_of_bool hb)))).elim
    have hok := Pat5Tree.all_sound hcheck q hq_mem
    dsimp only at hok
    rw [hq_bool] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
    rw [balAB20Fast_eq m yRow hS3 q] at hok
    have hpack := rain5EvalPack_eq hm7 ws pack hpwf hq_val7
    rw [hpack] at hok
    simp only [Bool.and_eq_true] at hok
    have hge1 : (1 : ℤ) ≤ balA20Fast m yW q -
        ∑ k ∈ Finset.range ws.length, ws.getD k 0 * v5S5Raw m (cutValAt pack k) q :=
      intPos_sound hok.1
    have hge2 : (1 : ℤ) ≤ ((m * t0 + 1 : ℤ) - 4) *
        (balA20Fast m yW q - ∑ k ∈ Finset.range ws.length, ws.getD k 0 * v5S5Raw m (cutValAt pack k) q) -
        (balB20Fast m yW q + ∑ k ∈ Finset.range ws.length, ws.getD k 0 * v5D4Raw m (cutValAt pack k) q) :=
      intPos_sound hok.2
    have hA : balA120 m yW p = 6 * balA20Fast m yW q := by
      rw [← balA120_perm m yW π p, ← balA120_recolor yW σ (permPat5 π p), balA120_eq_six_mul_fast]
    have hB : balB120 m yW p = 6 * balB20Fast m yW q := by
      rw [← balB120_perm m yW π p, ← balB120_recolor yW σ (permPat5 π p), balB120_eq_six_mul_fast]
    have hpsd_eq : psdSum p =
        6 * ((n - 4 : ℤ) * (∑ k ∈ Finset.range ws.length, ws.getD k 0 * v5S5Raw m (cutValAt pack k) q) +
             (∑ k ∈ Finset.range ws.length, ws.getD k 0 * v5D4Raw m (cutValAt pack k) q)) := by
      dsimp only [psdSum]; congr 1
      have hterm : ∀ k ∈ Finset.range ws.length,
          ws.getD k 0 * ((n - 4 : ℤ) * v5S5Raw m (cutValAt pack k) p + v5D4Raw m (cutValAt pack k) p) =
          (n - 4 : ℤ) * (ws.getD k 0 * v5S5Raw m (cutValAt pack k) q) +
          ws.getD k 0 * v5D4Raw m (cutValAt pack k) q := by
        intro k _
        have hS : v5S5Raw m (cutValAt pack k) p = v5S5Raw m (cutValAt pack k) q := by
          dsimp only [q]; rw [v5S5Raw_recolor, v5S5Raw_perm]
        have hD : v5D4Raw m (cutValAt pack k) p = v5D4Raw m (cutValAt pack k) q := by
          dsimp only [q]; rw [v5D4Raw_recolor, v5D4Raw_perm]
        rw [hS, hD]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hA, hB, hpsd_eq]
    have hx_ge : ((m * t0 + 1 : ℤ) - 4) ≤ (n - 4 : ℤ) := by
      have : m * t0 ≤ m * t := Nat.mul_le_mul_left m ht; omega
    have hmul := mul_le_mul_of_nonneg_right hx_ge (by linarith [hge1] : (0 : ℤ) ≤
        balA20Fast m yW q - ∑ k ∈ Finset.range ws.length, ws.getD k 0 * v5S5Raw m (cutValAt pack k) q)
    linarith [hmul, hge2]
  have hU5_ne : (U5 n).Nonempty :=
    ⟨fun i : Fin 5 => ⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩⟩
  have hpos := Finset.sum_pos hpw hU5_ne
  omega

/-! ### Section 3: Zero-Exception Elementary Proof for ALL `m ≥ 11, t ≥ 1` -/

private def sameCnt {n m t : ℕ} (c : BalancedColoring n m t) (u v : Fin n) : ℕ :=
  (Finset.univ.filter fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w).card

private lemma sameCnt_symm {n m t : ℕ} (c : BalancedColoring n m t) (u v : Fin n) :
    sameCnt c u v = sameCnt c v u := by
  unfold sameCnt; congr 1; ext w
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨h1, h2, hc⟩ => ⟨h2, h1, hc.symm⟩, fun ⟨h1, h2, hc⟩ => ⟨h2, h1, hc.symm⟩⟩

private lemma card_color_nbrs {n m t : ℕ} (c : BalancedColoring n m t) (u : Fin n) (col : Fin m) :
    (Finset.univ.filter fun v : Fin n => v ≠ u ∧ c.color u v = col).card = t := by
  exact c.deg_eq u col

private lemma sum_sameCnt_eq {n m t : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (u : Fin n) :
    ∑ v ∈ Finset.univ.erase u, sameCnt c u v = m * t * (t - 1) := by
  have hswap :
      ∑ v ∈ Finset.univ.erase u, sameCnt c u v =
      ∑ w ∈ Finset.univ.erase u,
        ((Finset.univ.filter fun v : Fin n => v ≠ w ∧ c.color w v = c.color w u).erase u).card := by
    simp only [sameCnt, Finset.card_filter]
    rw [Finset.sum_comm]
    have h1 : ∀ w : Fin n,
        (∑ v ∈ Finset.univ.erase u, if w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w then (1 : ℕ) else 0) =
        if w ≠ u then
          ((Finset.univ.filter fun v : Fin n => v ≠ w ∧ c.color w v = c.color w u).erase u).card
        else 0 := by
      intro w
      by_cases hwu : w = u
      · simp [hwu]
      · simp only [hwu, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
        rw [← Finset.card_filter]
        congr 1; ext v
        simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
        constructor
        · rintro ⟨hvu, hvw, hc⟩
          exact ⟨hvu, Ne.symm hvw, by rw [c.symm w v, c.symm w u]; exact hc.symm⟩
        · rintro ⟨hvu, hvw, hc⟩
          exact ⟨hvu, Ne.symm hvw, by rw [c.symm u w, c.symm v w]; exact hc.symm⟩
    simp_rw [h1]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext w; simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
  rw [hswap]
  have hconst : ∀ w ∈ Finset.univ.erase u,
      ((Finset.univ.filter fun v : Fin n => v ≠ w ∧ c.color w v = c.color w u).erase u).card = t - 1 := by
    intro w hw
    have hwu : w ≠ u := (mem_erase.mp hw).1
    have hmem : u ∈ Finset.univ.filter (fun v : Fin n => v ≠ w ∧ c.color w v = c.color w u) :=
      mem_filter.mpr ⟨mem_univ _, Ne.symm hwu, rfl⟩
    rw [Finset.card_erase_of_mem hmem, card_color_nbrs c w (c.color w u)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]
  have : n - 1 = m * t := by omega
  rw [this]

private lemma sum_five_two_sub {α : Type*} [DecidableEq α]
    (a b c d e : α) (t : ℕ) (ht : 1 ≤ t)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e)
    (h5 : b ≠ c) (h6 : b ≠ d) (h7 : b ≠ e)
    (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) :
    ∑ x ∈ ({a, b, c, d, e} : Finset α), (if x = b ∨ x = d then t - 1 else t) = 5 * t - 2 := by
  rw [Finset.sum_insert (by simp [h1, h2, h3, h4])]
  rw [Finset.sum_insert (by simp [h5, h6, h7])]
  rw [Finset.sum_insert (by simp [h8, h9])]
  rw [Finset.sum_insert (by simp [h10])]
  rw [Finset.sum_singleton]
  rw [if_neg (by rintro (h | h); exact h1 h; exact h3 h)]
  rw [if_pos (Or.inl rfl)]
  rw [if_neg (by rintro (h | h); exact h5.symm h; exact h8 h)]
  rw [if_pos (Or.inr rfl)]
  rw [if_neg (by rintro (h | h); exact h7.symm h; exact h10.symm h)]
  omega

private lemma sum_five_two_sub' {α : Type*} [DecidableEq α]
    (a b c d e : α) (t : ℕ) (ht : 1 ≤ t)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e)
    (h5 : b ≠ c) (h6 : b ≠ d) (h7 : b ≠ e)
    (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) :
    ∑ x ∈ ({a, b, c, d, e} : Finset α), (if x = c ∨ x = e then t - 1 else t) = 5 * t - 2 := by
  rw [Finset.sum_insert (by simp [h1, h2, h3, h4])]
  rw [Finset.sum_insert (by simp [h5, h6, h7])]
  rw [Finset.sum_insert (by simp [h8, h9])]
  rw [Finset.sum_insert (by simp [h10])]
  rw [Finset.sum_singleton]
  rw [if_neg (by rintro (h | h); exact h2 h; exact h4 h)]
  rw [if_neg (by rintro (h | h); exact h5 h; exact h7 h)]
  rw [if_pos (Or.inl rfl)]
  rw [if_neg (by rintro (h | h); exact h8.symm h; exact h10 h)]
  rw [if_pos (Or.inr rfl)]
  omega

private lemma hasRainbow_K5MinusP4_of_k4minus {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 11 ≤ m) (ht : 1 ≤ t)
    (x y a b : Fin n)
    (hyx : y ≠ x) (hax_ne : a ≠ x) (hay_ne : a ≠ y)
    (hba : b ≠ a) (hbx : b ≠ x) (hby : b ≠ y)
    (hxy_same : sameCnt c x y ≤ t - 1)
    (haxy_col : c.color x a ≠ c.color y a)
    (hbxy_col : c.color x b ≠ c.color y b)
    (col_xba : c.color x b ≠ c.color x a)
    (col_xby : c.color x b ≠ c.color y a)
    (col_ybx : c.color y b ≠ c.color x a)
    (col_yba : c.color y b ≠ c.color y a)
    (col_abx : c.color a b ≠ c.color x a)
    (col_aby : c.color a b ≠ c.color y a)
    (col_abxb : c.color a b ≠ c.color x b)
    (col_abyb : c.color a b ≠ c.color y b) :
    HasRainbow c graphK5MinusP4 := by
  let V4 := (((Finset.univ.erase x).erase y).erase a).erase b
  have ha_Vxy : a ∈ (Finset.univ.erase x).erase y :=
    mem_erase.mpr ⟨hay_ne, mem_erase.mpr ⟨hax_ne, mem_univ _⟩⟩
  have hb_Vxy : b ∈ (Finset.univ.erase x).erase y :=
    mem_erase.mpr ⟨hby, mem_erase.mpr ⟨hbx, mem_univ _⟩⟩
  have hV4_card : V4.card = m * t - 3 := by
    have h4mt : 4 ≤ m * t := by
      calc 4 ≤ 11 * 1 := by decide
        _ ≤ m * t := Nat.mul_le_mul (by omega) (by omega)
    have hEx_card : (Finset.univ.erase x).card = m * t := by
      rw [Finset.card_erase_of_mem (mem_univ x), Finset.card_univ, Fintype.card_fin]; omega
    have hVxy_card : ((Finset.univ.erase x).erase y).card = m * t - 1 := by
      rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hyx, mem_univ _⟩), hEx_card]
    rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hba, hb_Vxy⟩),
        Finset.card_erase_of_mem ha_Vxy, hVxy_card]
    omega
  let used5 : Finset (Fin m) := {c.color a b, c.color x a, c.color y a, c.color x b, c.color y b}
  let badZ_x := V4.filter fun z => c.color x z ∈ used5
  let badZ_y := V4.filter fun z => c.color y z ∈ used5
  let badZ_s := V4.filter fun z => c.color x z = c.color y z
  have hz_ne : ∀ z ∈ V4, z ≠ x ∧ z ≠ y ∧ z ≠ a ∧ z ≠ b := fun z hz => by
    have h1 := mem_erase.mp hz; have h2 := mem_erase.mp h1.2
    have h3 := mem_erase.mp h2.2; have h4 := mem_erase.mp h3.2
    exact ⟨h4.1, h3.1, h2.1, h1.1⟩
  have card_col_sub : ∀ (u w : Fin n) (col : Fin m), w ≠ u → c.color u w = col →
      ((Finset.univ.filter fun z : Fin n => z ≠ u ∧ c.color u z = col).erase w).card = t - 1 := by
    intro u w col hwu hc
    rw [Finset.card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hwu, hc⟩), card_color_nbrs c u col]
  have hbadZ_x_le : badZ_x.card ≤ 5 * t - 2 := by
    have hpart : ∀ (col : Fin m), (V4.filter fun z => c.color x z = col).card ≤
        if col = c.color x a ∨ col = c.color x b then t - 1 else t := by
      intro col
      split_ifs with hc
      · rcases hc with rfl | rfl
        · exact le_trans (Finset.card_le_card fun z hz => by
            rcases mem_filter.mp hz with ⟨hz4, hcz⟩; rcases hz_ne z hz4 with ⟨hzx, _, hza, _⟩
            exact mem_erase.mpr ⟨hza, mem_filter.mpr ⟨mem_univ _, hzx, hcz⟩⟩)
            (le_of_eq (card_col_sub x a _ hax_ne rfl))
        · exact le_trans (Finset.card_le_card fun z hz => by
            rcases mem_filter.mp hz with ⟨hz4, hcz⟩; rcases hz_ne z hz4 with ⟨hzx, _, _, hzb⟩
            exact mem_erase.mpr ⟨hzb, mem_filter.mpr ⟨mem_univ _, hzx, hcz⟩⟩)
            (le_of_eq (card_col_sub x b _ hbx rfl))
      · exact le_trans (Finset.card_le_card fun z hz => by
          rcases mem_filter.mp hz with ⟨hz4, hcz⟩
          exact mem_filter.mpr ⟨mem_univ _, (hz_ne z hz4).1, hcz⟩)
          (le_of_eq (card_color_nbrs c x col))
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun z : Fin n => c.color x z)
      (s := badZ_x) (t := used5) (fun z hz => (mem_filter.mp hz).2)
    have hfib_eq : ∑ col ∈ used5, (badZ_x.filter fun z => c.color x z = col).card =
        ∑ col ∈ used5, (V4.filter fun z => c.color x z = col).card := by
      refine Finset.sum_congr rfl fun col hcol => ?_
      congr 1; ext z; simp only [badZ_x, mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3 ▸ hcol⟩, h3⟩⟩
    rw [hfib, hfib_eq]
    have hs1 : ∑ col ∈ used5, (V4.filter fun z => c.color x z = col).card ≤
        ∑ col ∈ used5, (if col = c.color x a ∨ col = c.color x b then t - 1 else t) :=
      Finset.sum_le_sum fun col _ => hpart col
    have h_used5_eq := sum_five_two_sub
      (c.color a b) (c.color x a) (c.color y a) (c.color x b) (c.color y b) t ht
      col_abx col_aby col_abxb col_abyb haxy_col col_xba.symm col_ybx.symm
      col_xby.symm col_yba.symm hbxy_col
    rw [h_used5_eq] at hs1
    exact hs1
  have hbadZ_y_le : badZ_y.card ≤ 5 * t - 2 := by
    have hpart : ∀ (col : Fin m), (V4.filter fun z => c.color y z = col).card ≤
        if col = c.color y a ∨ col = c.color y b then t - 1 else t := by
      intro col
      split_ifs with hc
      · rcases hc with rfl | rfl
        · exact le_trans (Finset.card_le_card fun z hz => by
            rcases mem_filter.mp hz with ⟨hz4, hcz⟩; rcases hz_ne z hz4 with ⟨_, hzy, hza, _⟩
            exact mem_erase.mpr ⟨hza, mem_filter.mpr ⟨mem_univ _, hzy, hcz⟩⟩)
            (le_of_eq (card_col_sub y a _ hay_ne rfl))
        · exact le_trans (Finset.card_le_card fun z hz => by
            rcases mem_filter.mp hz with ⟨hz4, hcz⟩; rcases hz_ne z hz4 with ⟨_, hzy, _, hzb⟩
            exact mem_erase.mpr ⟨hzb, mem_filter.mpr ⟨mem_univ _, hzy, hcz⟩⟩)
            (le_of_eq (card_col_sub y b _ hby rfl))
      · exact le_trans (Finset.card_le_card fun z hz => by
          rcases mem_filter.mp hz with ⟨hz4, hcz⟩
          exact mem_filter.mpr ⟨mem_univ _, (hz_ne z hz4).2.1, hcz⟩)
          (le_of_eq (card_color_nbrs c y col))
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun z : Fin n => c.color y z)
      (s := badZ_y) (t := used5) (fun z hz => (mem_filter.mp hz).2)
    have hfib_eq : ∑ col ∈ used5, (badZ_y.filter fun z => c.color y z = col).card =
        ∑ col ∈ used5, (V4.filter fun z => c.color y z = col).card := by
      refine Finset.sum_congr rfl fun col hcol => ?_
      congr 1; ext z; simp only [badZ_y, mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3 ▸ hcol⟩, h3⟩⟩
    rw [hfib, hfib_eq]
    have hs1 : ∑ col ∈ used5, (V4.filter fun z => c.color y z = col).card ≤
        ∑ col ∈ used5, (if col = c.color y a ∨ col = c.color y b then t - 1 else t) :=
      Finset.sum_le_sum fun col _ => hpart col
    have h_used5_eq := sum_five_two_sub'
      (c.color a b) (c.color x a) (c.color y a) (c.color x b) (c.color y b) t ht
      col_abx col_aby col_abxb col_abyb haxy_col col_xba.symm col_ybx.symm
      col_xby.symm col_yba.symm hbxy_col
    rw [h_used5_eq] at hs1
    exact hs1
  have hbadZ_s_le : badZ_s.card ≤ t - 1 :=
    le_trans (Finset.card_le_card fun z hz => by
      rcases mem_filter.mp hz with ⟨hz4, hcz⟩; rcases hz_ne z hz4 with ⟨hzx, hzy, _, _⟩
      exact mem_filter.mpr ⟨mem_univ _, hzx, hzy, hcz⟩) hxy_same
  let badZ := badZ_x ∪ badZ_y ∪ badZ_s
  have hbadZ_lt : badZ.card < V4.card := by
    have u1 := Finset.card_union_le (badZ_x ∪ badZ_y) badZ_s
    have u2 := Finset.card_union_le badZ_x badZ_y
    have h11 : 11 * t ≤ m * t := Nat.mul_le_mul_right t hm
    dsimp only [badZ]; rw [hV4_card]; omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hbadZ_lt with ⟨z, hz4, hz_good⟩
  rcases hz_ne z hz4 with ⟨hzx, hzy, hza, hzb⟩
  have hzx_out : c.color x z ∉ used5 := fun h =>
    hz_good (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hz4, h⟩)))))
  have hzy_out : c.color y z ∉ used5 := fun h =>
    hz_good (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hz4, h⟩)))))
  have hz_ne_col : c.color x z ≠ c.color y z := fun h =>
    hz_good (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hz4, h⟩)))
  let f : Fin 5 → Fin n | 0 => a | 1 => b | 2 => x | 3 => y | 4 => z
  have hf_inj : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp only [f] at hij
    all_goals first | rfl | exact (hba hij.symm).elim | exact (hba hij).elim |
      exact (hax_ne hij).elim | exact (hax_ne hij.symm).elim |
      exact (hay_ne hij).elim | exact (hay_ne hij.symm).elim |
      exact (hza hij.symm).elim | exact (hza hij).elim |
      exact (hbx hij).elim | exact (hbx hij.symm).elim |
      exact (hby hij).elim | exact (hby hij.symm).elim |
      exact (hzb hij.symm).elim | exact (hzb hij).elim |
      exact (hyx hij.symm).elim | exact (hyx hij).elim |
      exact (hzx hij.symm).elim | exact (hzx hij).elim |
      exact (hzy hij.symm).elim | exact (hzy hij).elim
  have hxz_ne : ∀ w ∈ used5, c.color x z ≠ w := fun w hw h => hzx_out (h ▸ hw)
  have hyz_ne : ∀ w ∈ used5, c.color y z ≠ w := fun w hw h => hzy_out (h ▸ hw)
  have hcls : ∀ u v : Fin 5, graphK5MinusP4.Adj u v →
      (s(u, v) = s(0, 1) ∧ c.color (f u) (f v) = c.color a b) ∨
      (s(u, v) = s(0, 2) ∧ c.color (f u) (f v) = c.color x a) ∨
      (s(u, v) = s(0, 3) ∧ c.color (f u) (f v) = c.color y a) ∨
      (s(u, v) = s(1, 2) ∧ c.color (f u) (f v) = c.color x b) ∨
      (s(u, v) = s(1, 3) ∧ c.color (f u) (f v) = c.color y b) ∨
      (s(u, v) = s(2, 4) ∧ c.color (f u) (f v) = c.color x z) ∨
      (s(u, v) = s(3, 4) ∧ c.color (f u) (f v) = c.color y z) := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp [graphK5MinusP4, graphOfEdges, mkGraph, adjOfEdges] at huv
    all_goals simp [f, c.symm, Sym2.eq_swap]
  refine ⟨⟨f, hf_inj⟩, fun u1 v1 u2 v2 h1 h2 hc => ?_⟩
  dsimp only [Function.Embedding.coeFn_mk] at hc
  rcases hcls u1 v1 h1 with ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ <;>
  rcases hcls u2 v2 h2 with ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩
  all_goals
    first
      | exact s1.trans s2.symm
      | (have hce := e1.symm.trans (hc.trans e2)
         first
           | exact (col_abx hce).elim | exact (col_abx hce.symm).elim
           | exact (col_aby hce).elim | exact (col_aby hce.symm).elim
           | exact (col_abxb hce).elim | exact (col_abxb hce.symm).elim
           | exact (col_abyb hce).elim | exact (col_abyb hce.symm).elim
           | exact (haxy_col hce).elim | exact (haxy_col hce.symm).elim
           | exact (col_xba hce).elim | exact (col_xba hce.symm).elim
           | exact (col_xby hce).elim | exact (col_xby hce.symm).elim
           | exact (col_ybx hce).elim | exact (col_ybx hce.symm).elim
           | exact (col_yba hce).elim | exact (col_yba hce.symm).elim
           | exact (hbxy_col hce).elim | exact (hbxy_col hce.symm).elim
           | exact (hz_ne_col hce).elim | exact (hz_ne_col hce.symm).elim
           | exact (hxz_ne _ (by simp [used5]) hce).elim | exact (hxz_ne _ (by simp [used5]) hce.symm).elim
           | exact (hyz_ne _ (by simp [used5]) hce).elim | exact (hyz_ne _ (by simp [used5]) hce.symm).elim)

/-- **Elementary Zero-Exception Theorem:** Every balanced `m`-coloring of `K_{mt+1}`
with `m ≥ 11` and `t ≥ 1` contains a rainbow `K_5 - (P_3 ⊔ K_2)`. -/
theorem hasRainbow_K5MinusP4_ge11 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 11 ≤ m) (ht : 1 ≤ t) :
    HasRainbow c graphK5MinusP4 := by
  let x : Fin n := ⟨0, by omega⟩
  have hEx_card : (Finset.univ.erase x).card = m * t := by
    rw [Finset.card_erase_of_mem (mem_univ x), Finset.card_univ, Fintype.card_fin]; omega
  -- Step 1: pick y ≠ x with sameCnt x y ≤ t - 1
  have hsum_x : ∑ v ∈ Finset.univ.erase x, sameCnt c x v = ∑ _v ∈ Finset.univ.erase x, (t - 1) := by
    rw [sum_sameCnt_eq c hn x, Finset.sum_const, smul_eq_mul, hEx_card]
  have hex_y : ∃ y ∈ Finset.univ.erase x, sameCnt c x y ≤ t - 1 :=
    Finset.exists_le_of_sum_le
      (Finset.card_pos.mp (by rw [hEx_card]; exact Nat.mul_pos (by omega) (by omega)))
      (le_of_eq hsum_x)
  rcases hex_y with ⟨y, hy_mem, hxy_same⟩
  have hyx : y ≠ x := (mem_erase.mp hy_mem).1
  -- Step 2: U = {w ≠ x, y : c(x, w) ≠ c(y, w)} has |U| ≥ (m - 1) * t
  let Vxy := (Finset.univ.erase x).erase y
  have hVxy_card : Vxy.card = m * t - 1 := by
    rw [Finset.card_erase_of_mem hy_mem, hEx_card]
  let U := Vxy.filter fun w => c.color x w ≠ c.color y w
  have hU_card : (m - 1) * t ≤ U.card := by
    have hsplit : U.card + (Vxy.filter fun w => c.color x w = c.color y w).card = Vxy.card := by
      have := Finset.card_filter_add_card_filter_not (s := Vxy) (p := fun w => c.color x w ≠ c.color y w)
      simpa [U, not_not] using this
    have hcomp_eq : (Vxy.filter fun w => c.color x w = c.color y w).card = sameCnt c x y := by
      unfold sameCnt; congr 1; ext w
      simp [Vxy, mem_filter, mem_erase, and_assoc, and_comm, and_left_comm]
    rw [hcomp_eq, hVxy_card] at hsplit
    have hmt : (m - 1) * t + t = m * t := by
      calc (m - 1) * t + t = (m - 1 + 1) * t := by ring
        _ = m * t := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hU_pos : 0 < U.card := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hU_card
  -- Step 3: pick a ∈ U with (m - 1) * (sameCnt a x + sameCnt a y) ≤ 2 * m * (t - 1)
  have hsum_U : ∑ a ∈ U, (sameCnt c a x + sameCnt c a y) ≤ 2 * m * t * (t - 1) := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ a ∈ U, sameCnt c a x ≤ m * t * (t - 1) := by
      have hsub : U ⊆ Finset.univ.erase x := fun w hw =>
        mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp hw).1).2).1, mem_univ _⟩
      calc ∑ a ∈ U, sameCnt c a x = ∑ a ∈ U, sameCnt c x a :=
            Finset.sum_congr rfl fun a _ => sameCnt_symm c a x
        _ ≤ ∑ a ∈ Finset.univ.erase x, sameCnt c x a := Finset.sum_le_sum_of_subset hsub
        _ = m * t * (t - 1) := sum_sameCnt_eq c hn x
    have h2 : ∑ a ∈ U, sameCnt c a y ≤ m * t * (t - 1) := by
      have hsub : U ⊆ Finset.univ.erase y := fun w hw =>
        mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hw).1).1, mem_univ _⟩
      calc ∑ a ∈ U, sameCnt c a y = ∑ a ∈ U, sameCnt c y a :=
            Finset.sum_congr rfl fun a _ => sameCnt_symm c a y
        _ ≤ ∑ a ∈ Finset.univ.erase y, sameCnt c y a := Finset.sum_le_sum_of_subset hsub
        _ = m * t * (t - 1) := sum_sameCnt_eq c hn y
    calc ∑ a ∈ U, sameCnt c a x + ∑ a ∈ U, sameCnt c a y
        ≤ m * t * (t - 1) + m * t * (t - 1) := Nat.add_le_add h1 h2
      _ = 2 * m * t * (t - 1) := by ring
  have hex_a : ∃ a ∈ U, U.card * (sameCnt c a x + sameCnt c a y) ≤ 2 * m * t * (t - 1) := by
    by_contra hall; push Not at hall
    have hgt : U.card * (2 * m * t * (t - 1)) < U.card * ∑ a ∈ U, (sameCnt c a x + sameCnt c a y) := by
      calc U.card * (2 * m * t * (t - 1))
          = ∑ _a ∈ U, (2 * m * t * (t - 1)) := by rw [Finset.sum_const, smul_eq_mul]
        _ < ∑ a ∈ U, U.card * (sameCnt c a x + sameCnt c a y) :=
            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hU_pos) (fun a ha => hall a ha)
        _ = U.card * ∑ a ∈ U, (sameCnt c a x + sameCnt c a y) := by rw [← Finset.mul_sum]
    have hle := Nat.mul_le_mul_left U.card hsum_U
    omega
  rcases hex_a with ⟨a, haU, ha_bound⟩
  have hax_ne : a ≠ x := (mem_erase.mp (mem_erase.mp (mem_filter.mp haU).1).2).1
  have hay_ne : a ≠ y := (mem_erase.mp (mem_filter.mp haU).1).1
  have haxy_col : c.color x a ≠ c.color y a := (mem_filter.mp haU).2
  have ha_mul : (m - 1) * (sameCnt c a x + sameCnt c a y) ≤ 2 * m * (t - 1) := by
    have h1 := Nat.mul_le_mul_right (sameCnt c a x + sameCnt c a y) hU_card
    have h2 : (m - 1) * t * (sameCnt c a x + sameCnt c a y) ≤ (m - 1) * t * 0 + t * (2 * m * (t - 1)) := by
      have := le_trans h1 ha_bound; linarith
    exact Nat.le_of_mul_le_mul_left (by linarith) (by omega : 0 < t)
  -- Helper: cardinality of {b ≠ u : b ≠ v ∧ c(u, b) = col} ≤ t - 1 when c(u, v) = col
  have card_col_sub : ∀ (u v : Fin n) (col : Fin m), v ≠ u → c.color u v = col →
      ((Finset.univ.filter fun b : Fin n => b ≠ u ∧ c.color u b = col).erase v).card ≤ t - 1 := by
    intro u v col hvu hcol
    rw [Finset.card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hvu, hcol⟩), card_color_nbrs c u col]
  -- Step 4: pick b ∈ U.erase a avoiding all 8 bad conditions
  let Ua := U.erase a
  let badB1 := Ua.filter fun b => c.color x b = c.color x a
  let badB2 := Ua.filter fun b => c.color x b = c.color y a
  let badB3 := Ua.filter fun b => c.color y b = c.color x a
  let badB4 := Ua.filter fun b => c.color y b = c.color y a
  let badB5 := Ua.filter fun b => c.color a b = c.color x a
  let badB6 := Ua.filter fun b => c.color a b = c.color y a
  let badB7 := Ua.filter fun b => c.color a b = c.color x b
  let badB8 := Ua.filter fun b => c.color a b = c.color y b
  have hb_sub : ∀ (b : Fin n), b ∈ Ua → b ≠ a ∧ b ≠ x ∧ b ≠ y := fun b hb => by
    have h1 := mem_erase.mp hb
    have h2 := mem_filter.mp h1.2
    have h3 := mem_erase.mp h2.1
    exact ⟨h1.1, (mem_erase.mp h3.2).1, h3.1⟩
  have cB1 : badB1.card ≤ t - 1 := le_trans (Finset.card_le_card fun b hb => by
    rcases mem_filter.mp hb with ⟨hbU, hc⟩; rcases hb_sub b hbU with ⟨hba, hbx, _⟩
    exact mem_erase.mpr ⟨hba, mem_filter.mpr ⟨mem_univ _, hbx, hc⟩⟩) (card_col_sub x a _ hax_ne rfl)
  have cB2 : badB2.card ≤ t := le_trans (Finset.card_le_card fun b hb => by
    rcases mem_filter.mp hb with ⟨hbU, hc⟩; exact mem_filter.mpr ⟨mem_univ _, (hb_sub b hbU).2.1, hc⟩)
    (le_of_eq (card_color_nbrs c x _))
  have cB3 : badB3.card ≤ t := le_trans (Finset.card_le_card fun b hb => by
    rcases mem_filter.mp hb with ⟨hbU, hc⟩; exact mem_filter.mpr ⟨mem_univ _, (hb_sub b hbU).2.2, hc⟩)
    (le_of_eq (card_color_nbrs c y _))
  have cB4 : badB4.card ≤ t - 1 := le_trans (Finset.card_le_card fun b hb => by
    rcases mem_filter.mp hb with ⟨hbU, hc⟩; rcases hb_sub b hbU with ⟨hba, _, hby⟩
    exact mem_erase.mpr ⟨hba, mem_filter.mpr ⟨mem_univ _, hby, hc⟩⟩) (card_col_sub y a _ hay_ne rfl)
  have cB5 : badB5.card ≤ t - 1 := le_trans (Finset.card_le_card fun b hb => by
    rcases mem_filter.mp hb with ⟨hbU, hc⟩; rcases hb_sub b hbU with ⟨hba, hbx, _⟩
    exact mem_erase.mpr ⟨hbx, mem_filter.mpr ⟨mem_univ _, hba, hc⟩⟩)
    (card_col_sub a x _ (Ne.symm hax_ne) (c.symm a x))
  have cB6 : badB6.card ≤ t - 1 := le_trans (Finset.card_le_card fun b hb => by
    rcases mem_filter.mp hb with ⟨hbU, hc⟩; rcases hb_sub b hbU with ⟨hba, _, hby⟩
    exact mem_erase.mpr ⟨hby, mem_filter.mpr ⟨mem_univ _, hba, hc⟩⟩)
    (card_col_sub a y _ (Ne.symm hay_ne) (c.symm a y))
  have cB7 : badB7.card ≤ sameCnt c a x := Finset.card_le_card fun b hb => by
    rcases mem_filter.mp hb with ⟨hbU, hc⟩; rcases hb_sub b hbU with ⟨hba, hbx, _⟩
    exact mem_filter.mpr ⟨mem_univ _, hba, hbx, hc⟩
  have cB8 : badB8.card ≤ sameCnt c a y := Finset.card_le_card fun b hb => by
    rcases mem_filter.mp hb with ⟨hbU, hc⟩; rcases hb_sub b hbU with ⟨hba, _, hby⟩
    exact mem_filter.mpr ⟨mem_univ _, hba, hby, hc⟩
  let badB := badB1 ∪ badB2 ∪ badB3 ∪ badB4 ∪ badB5 ∪ badB6 ∪ badB7 ∪ badB8
  have hbadB_le : badB.card ≤ 6 * t - 4 + (sameCnt c a x + sameCnt c a y) := by
    have u8 := Finset.card_union_le (badB1 ∪ badB2 ∪ badB3 ∪ badB4 ∪ badB5 ∪ badB6 ∪ badB7) badB8
    have u7 := Finset.card_union_le (badB1 ∪ badB2 ∪ badB3 ∪ badB4 ∪ badB5 ∪ badB6) badB7
    have u6 := Finset.card_union_le (badB1 ∪ badB2 ∪ badB3 ∪ badB4 ∪ badB5) badB6
    have u5 := Finset.card_union_le (badB1 ∪ badB2 ∪ badB3 ∪ badB4) badB5
    have u4 := Finset.card_union_le (badB1 ∪ badB2 ∪ badB3) badB4
    have u3 := Finset.card_union_le (badB1 ∪ badB2) badB3
    have u2 := Finset.card_union_le badB1 badB2
    have hsum : badB.card ≤ badB1.card + badB2.card + badB3.card + badB4.card +
        badB5.card + badB6.card + badB7.card + badB8.card := by
      dsimp only [badB]; omega
    omega
  have hbadB_lt : badB.card < Ua.card := by
    have hUa_card : (m - 1) * t - 1 ≤ Ua.card := by rw [Finset.card_erase_of_mem haU]; omega
    have hm1 : 1 ≤ m := by omega
    have hmt1 : 1 ≤ (m - 1) * t := Nat.mul_pos (by omega) (by omega)
    have h6t : 4 ≤ 6 * t := by omega
    have hmul_z : ((m - 1 : ℕ) : ℤ) * ((6 * t - 4 + (sameCnt c a x + sameCnt c a y) : ℕ) : ℤ) <
        ((m - 1 : ℕ) : ℤ) * (((m - 1) * t - 1 : ℕ) : ℤ) := by
      have hm_z : (11 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      have ht_z : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
      have h1_z : ((m : ℤ) - 1) * ((sameCnt c a x : ℤ) + (sameCnt c a y : ℤ)) ≤
          2 * (m : ℤ) * ((t : ℤ) - 1) := by
        have hz := Int.ofNat_le.mpr ha_mul
        rw [Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ht] at hz
        simpa using hz
      rw [Nat.cast_add, Nat.cast_sub h6t, Nat.cast_sub hmt1]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hm1]
      push_cast
      nlinarith
    have hlt : 6 * t - 4 + (sameCnt c a x + sameCnt c a y) < (m - 1) * t - 1 := by
      have := Int.lt_of_mul_lt_mul_left hmul_z (by positivity : (0 : ℤ) ≤ ((m - 1 : ℕ) : ℤ))
      exact_mod_cast this
    omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hbadB_lt with ⟨b, hbUa, hb_good⟩
  rcases hb_sub b hbUa with ⟨hba, hbx, hby⟩
  have hbxy_col : c.color x b ≠ c.color y b := (mem_filter.mp (mem_erase.mp hbUa).2).2
  have hnb1 : b ∉ badB1 := fun h => hb_good (by dsimp only [badB]; simp [h])
  have hnb2 : b ∉ badB2 := fun h => hb_good (by dsimp only [badB]; simp [h])
  have hnb3 : b ∉ badB3 := fun h => hb_good (by dsimp only [badB]; simp [h])
  have hnb4 : b ∉ badB4 := fun h => hb_good (by dsimp only [badB]; simp [h])
  have hnb5 : b ∉ badB5 := fun h => hb_good (by dsimp only [badB]; simp [h])
  have hnb6 : b ∉ badB6 := fun h => hb_good (by dsimp only [badB]; simp [h])
  have hnb7 : b ∉ badB7 := fun h => hb_good (by dsimp only [badB]; simp [h])
  have hnb8 : b ∉ badB8 := fun h => hb_good (by dsimp only [badB]; simp [h])
  have col_xba : c.color x b ≠ c.color x a := fun h => hnb1 (mem_filter.mpr ⟨hbUa, h⟩)
  have col_xby : c.color x b ≠ c.color y a := fun h => hnb2 (mem_filter.mpr ⟨hbUa, h⟩)
  have col_ybx : c.color y b ≠ c.color x a := fun h => hnb3 (mem_filter.mpr ⟨hbUa, h⟩)
  have col_yba : c.color y b ≠ c.color y a := fun h => hnb4 (mem_filter.mpr ⟨hbUa, h⟩)
  have col_abx : c.color a b ≠ c.color x a := fun h => hnb5 (mem_filter.mpr ⟨hbUa, h⟩)
  have col_aby : c.color a b ≠ c.color y a := fun h => hnb6 (mem_filter.mpr ⟨hbUa, h⟩)
  have col_abxb : c.color a b ≠ c.color x b := fun h => hnb7 (mem_filter.mpr ⟨hbUa, h⟩)
  have col_abyb : c.color a b ≠ c.color y b := fun h => hnb8 (mem_filter.mpr ⟨hbUa, h⟩)
  exact hasRainbow_K5MinusP4_of_k4minus c hn hm ht x y a b
    hyx hax_ne hay_ne hba hbx hby hxy_same haxy_col hbxy_col
    col_xba col_xby col_ybx col_yba col_abx col_aby col_abxb col_abyb

end Erdos811.K5MinusP4Ge8
