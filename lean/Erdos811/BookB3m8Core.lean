import Erdos811.K5MinusP4OrbitsBridge
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4FastLookup
import Erdos811.Orbits7
import Erdos811.SlackEndToEnd

/-!
# Book `B_3 = K_2 + \overline{K_3}` at `m = 8`: Core Pure-Kernel Infrastructure

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `native_decide`, 0 `maxHeartbeats`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. `patHasB3Bool` & `patHasB3_of_bool`: fast rainbow `graphBook 3` detector.
2. `b3Free_card_colors_le_seven` & `b3Free_exists_canon7`: every `B_3`-free `Pat5` uses `≤ 7`
   colors (complement of `B_3` in `K_5` is a triangle) and canonicalizes into `orbitsTree7`.
3. `tbAllowed7` & `exists_tbTemplate7_of_no_B3`: exact 7-vertex Tutte–Berge classification
   (`ν(H) ≤ 2` on `Fin 7`) derived directly from `EndToEnd.tutte_berge_of_no_large_matching`.
4. `canon5EdgeKeyIdx`, `lamSum120`, `checkTBTemplate`, and `sum_U5_lamSum120_le`:
   pure-quadratic finite-graph Tutte–Berge bound coupling `P_k5` to `TB(7v, ν ≤ 2)`.
5. `hasRainbow_B3_m8_of_cert`: main contradiction driver combining `balance`, `mono/bi/rain`
   sharded `v3` PSD certificates (`L_all = 60480`), and all 4 TB templates at scale `840`.
-/

namespace Erdos811.BookB3Ge8

open Finset
open scoped BigOperators
open Erdos811

/-! ### Section 1: Rainbow Book `B_3` Detector & `≤ 7` Colors Lemma -/

/-- Fast boolean detector for a rainbow copy of `EndToEnd.graphBook 3` in `Pat5`.
Vertices `(v0, v1)` form the spine; `(v2, v3, v4)` are the 3 book leaves. -/
def patHasB3Bool (p : Pat5) : Bool :=
  if !(6 ≤ p.e6 || 6 ≤ p.e7 || 6 ≤ p.e8 || 6 ≤ p.e9) then false
  else
    allVPerms5.any fun (v0, v1, v2, v3, v4) =>
      let c01 := p.edge v0 v1; let c02 := p.edge v0 v2; let c12 := p.edge v1 v2
      let c03 := p.edge v0 v3; let c13 := p.edge v1 v3
      let c04 := p.edge v0 v4; let c14 := p.edge v1 v4
      c01 != c02 && c01 != c12 && c01 != c03 && c01 != c13 && c01 != c04 && c01 != c14 &&
      c02 != c12 && c02 != c03 && c02 != c13 && c02 != c04 && c02 != c14 &&
      c12 != c03 && c12 != c13 && c12 != c04 && c12 != c14 &&
      c03 != c13 && c03 != c04 && c03 != c14 &&
      c13 != c04 && c13 != c14 &&
      c04 != c14

lemma patHasB3_of_bool {p : Pat5} (h : patHasB3Bool p = true) :
    p.HasRainbow (EndToEnd.graphBook 3) := by
  unfold patHasB3Bool at h
  by_cases hg : (6 ≤ p.e6 || 6 ≤ p.e7 || 6 ≤ p.e8 || 6 ≤ p.e9) = true
  · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rw [List.any_eq_true] at h
    rcases h with ⟨vp, hvp, hcond⟩
    have hnd := allVPerms5_nodup vp hvp
    rcases vp with ⟨v0, v1, v2, v3, v4⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩, c14⟩, c15⟩, c16⟩, c17⟩, c18⟩, c19⟩, c20⟩, c21⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    rcases hnd with ⟨⟨n01, n02, n03, n04⟩, ⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩
    let fn : Fin 5 → Fin 5 | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
    have hinj : Function.Injective fn := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp only [fn] at hij
      all_goals
        first
          | rfl
          | exact (n01 hij).elim | exact (n01 hij.symm).elim
          | exact (n02 hij).elim | exact (n02 hij.symm).elim
          | exact (n03 hij).elim | exact (n03 hij.symm).elim
          | exact (n04 hij).elim | exact (n04 hij.symm).elim
          | exact (n12 hij).elim | exact (n12 hij.symm).elim
          | exact (n13 hij).elim | exact (n13 hij.symm).elim
          | exact (n14 hij).elim | exact (n14 hij.symm).elim
          | exact (n23 hij).elim | exact (n23 hij.symm).elim
          | exact (n24 hij).elim | exact (n24 hij.symm).elim
          | exact (n34 hij).elim | exact (n34 hij.symm).elim
    have hcls : ∀ a b : Fin 5, (EndToEnd.graphBook 3).Adj a b →
        (s(a, b) = s(0, 1) ∧ p.edge (fn a) (fn b) = p.edge v0 v1) ∨
        (s(a, b) = s(0, 2) ∧ p.edge (fn a) (fn b) = p.edge v0 v2) ∨
        (s(a, b) = s(1, 2) ∧ p.edge (fn a) (fn b) = p.edge v1 v2) ∨
        (s(a, b) = s(0, 3) ∧ p.edge (fn a) (fn b) = p.edge v0 v3) ∨
        (s(a, b) = s(1, 3) ∧ p.edge (fn a) (fn b) = p.edge v1 v3) ∨
        (s(a, b) = s(0, 4) ∧ p.edge (fn a) (fn b) = p.edge v0 v4) ∨
        (s(a, b) = s(1, 4) ∧ p.edge (fn a) (fn b) = p.edge v1 v4) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [EndToEnd.graphBook] at hab
      all_goals simp [fn, Pat5.edge_symm, Sym2.eq_swap]
    refine ⟨⟨fn, hinj⟩, fun a b d e hab hde hcol => ?_⟩
    rcases hcls a b hab with ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ <;>
    rcases hcls d e hde with ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩
    all_goals
      first
        | exact s1.trans s2.symm
        | (have heq := e1.symm.trans (hcol.trans e2)
           first
             | exact (c1 heq).elim | exact (c1 heq.symm).elim
             | exact (c2 heq).elim | exact (c2 heq.symm).elim
             | exact (c3 heq).elim | exact (c3 heq.symm).elim
             | exact (c4 heq).elim | exact (c4 heq.symm).elim
             | exact (c5 heq).elim | exact (c5 heq.symm).elim
             | exact (c6 heq).elim | exact (c6 heq.symm).elim
             | exact (c7 heq).elim | exact (c7 heq.symm).elim
             | exact (c8 heq).elim | exact (c8 heq.symm).elim
             | exact (c9 heq).elim | exact (c9 heq.symm).elim
             | exact (c10 heq).elim | exact (c10 heq.symm).elim
             | exact (c11 heq).elim | exact (c11 heq.symm).elim
             | exact (c12 heq).elim | exact (c12 heq.symm).elim
             | exact (c13 heq).elim | exact (c13 heq.symm).elim
             | exact (c14 heq).elim | exact (c14 heq.symm).elim
             | exact (c15 heq).elim | exact (c15 heq.symm).elim
             | exact (c16 heq).elim | exact (c16 heq.symm).elim
             | exact (c17 heq).elim | exact (c17 heq.symm).elim
             | exact (c18 heq).elim | exact (c18 heq.symm).elim
             | exact (c19 heq).elim | exact (c19 heq.symm).elim
             | exact (c20 heq).elim | exact (c20 heq.symm).elim
             | exact (c21 heq).elim | exact (c21 heq.symm).elim)
  · simp [hg] at h

private def pairOfFin10 : Fin 10 → Fin 5 × Fin 5
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4)
  | 4 => (1, 2) | 5 => (1, 3) | 6 => (1, 4)
  | 7 => (2, 3) | 8 => (2, 4) | 9 => (3, 4)

private def isSameUndir (a b u v : Fin 5) : Bool :=
  (a == u && b == v) || (a == v && b == u)

private lemma exists_b3_avoiding_tri {p : Pat5} (hno : ¬ p.HasRainbow (EndToEnd.graphBook 3))
    {E : Finset (Fin 5 × Fin 5)} (hE : E = Finset.univ.filter (fun e => e.1.val < e.2.val))
    {x y z : Fin 5} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcover : ∀ f1 ∈ E, ∀ f2 ∈ E, f1 ≠ f2 → p.edge f1.1 f1.2 = p.edge f2.1 f2.2 →
      ({f1.1, f1.2} : Finset (Fin 5)) ⊆ {x, y, z} ∨ ({f2.1, f2.2} : Finset (Fin 5)) ⊆ {x, y, z}) :
    False := by
  let S : Finset (Fin 5) := {x, y, z}
  have hScard : S.card = 3 := by simp [S, hxy, hxz, hyz]
  have hRcard : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hScard]
  rcases Finset.card_eq_two.mp hRcard with ⟨v0, v1, h01, hR_eq⟩
  have hv0_not : v0 ∉ S := (mem_sdiff.mp (hR_eq ▸ mem_insert_self v0 _)).2
  have hv1_not : v1 ∉ S := (mem_sdiff.mp (hR_eq ▸ mem_insert_of_mem (mem_singleton_self v1))).2
  simp only [S, mem_insert, mem_singleton, not_or] at hv0_not hv1_not
  let fn : Fin 5 → Fin 5 | 0 => v0 | 1 => v1 | 2 => x | 3 => y | 4 => z
  have hinj : Function.Injective fn := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp only [fn] at hij
    all_goals first | rfl | exact (h01 hij).elim | exact (h01 hij.symm).elim |
      exact (hv0_not.1 hij).elim | exact (hv0_not.1 hij.symm).elim |
      exact (hv0_not.2.1 hij).elim | exact (hv0_not.2.1 hij.symm).elim |
      exact (hv0_not.2.2 hij).elim | exact (hv0_not.2.2 hij.symm).elim |
      exact (hv1_not.1 hij).elim | exact (hv1_not.1 hij.symm).elim |
      exact (hv1_not.2.1 hij).elim | exact (hv1_not.2.1 hij.symm).elim |
      exact (hv1_not.2.2 hij).elim | exact (hv1_not.2.2 hij.symm).elim |
      exact (hxy hij).elim | exact (hxy hij.symm).elim |
      exact (hxz hij).elim | exact (hxz hij.symm).elim |
      exact (hyz hij).elim | exact (hyz hij.symm).elim
  have hnorm : ∀ a b : Fin 5, a ≠ b →
      ∃ f ∈ E, p.edge f.1 f.2 = p.edge a b ∧ (f = (a, b) ∨ f = (b, a)) := fun a b hab => by
    subst hE
    by_cases hlt : a.val < b.val
    · exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl, Or.inl rfl⟩
    · exact ⟨(b, a), mem_filter.mpr ⟨mem_univ _, Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
        (fun h => hab (Fin.ext h.symm))⟩, p.edge_symm b a, Or.inr rfl⟩
  have hnot_sub : ∀ (a b : Fin 5) (f : Fin 5 × Fin 5), (EndToEnd.graphBook 3).Adj a b →
      (f = (fn a, fn b) ∨ f = (fn b, fn a)) → ¬ (({f.1, f.2} : Finset (Fin 5)) ⊆ S) := by
    intro a b f hab hfe hsub
    have hmem : ∀ w ∈ ({fn a, fn b} : Finset (Fin 5)), w ∈ S := fun w hw => by
      apply hsub
      rcases hfe with rfl | rfl
      · exact hw
      · simpa [Finset.pair_comm] using hw
    have haS := hmem (fn a) (by simp)
    have hbS := hmem (fn b) (by simp)
    fin_cases a <;> fin_cases b <;> simp [EndToEnd.graphBook] at hab
    all_goals
      simp only [fn, S, mem_insert, mem_singleton] at haS hbS
      first
        | (rcases haS with h | h | h; exact hv0_not.1 h; exact hv0_not.2.1 h; exact hv0_not.2.2 h)
        | (rcases hbS with h | h | h; exact hv0_not.1 h; exact hv0_not.2.1 h; exact hv0_not.2.2 h)
        | (rcases haS with h | h | h; exact hv1_not.1 h; exact hv1_not.2.1 h; exact hv1_not.2.2 h)
        | (rcases hbS with h | h | h; exact hv1_not.1 h; exact hv1_not.2.1 h; exact hv1_not.2.2 h)
  apply hno
  refine ⟨⟨fn, hinj⟩, fun a b d e hab hde hcol => ?_⟩
  by_contra hsn
  rcases hnorm (fn a) (fn b) (fun h => (EndToEnd.graphBook 3).ne_of_adj hab (hinj h)) with ⟨f1, hf1, h1c, h1e⟩
  rcases hnorm (fn d) (fn e) (fun h => (EndToEnd.graphBook 3).ne_of_adj hde (hinj h)) with ⟨f2, hf2, h2c, h2e⟩
  have hne : f1 ≠ f2 := fun heq => hsn (by
    rcases h1e with rfl | rfl <;> rcases h2e with rfl | rfl <;>
    · have := Prod.mk.inj heq; simp [hinj this.1, hinj this.2, Sym2.eq_swap])
  rcases hcover f1 hf1 f2 hf2 hne (h1c.trans (hcol.trans h2c.symm)) with hs1 | hs2
  · exact hnot_sub a b f1 hab h1e hs1
  · exact hnot_sub d e f2 hde h2e hs2

private lemma exists_tri_superset {T : Finset (Fin 5)} (hT : T.card ≤ 3) :
    ∃ x y z : Fin 5, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ T ⊆ {x, y, z} := by
  have hex : ∀ (U : Finset (Fin 5)), U.card ≤ 3 → ∃ S : Finset (Fin 5), S.card = 3 ∧ U ⊆ S := by
    intro U hU
    have hrem : 3 - U.card ≤ (Finset.univ \ U).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.exists_subset_card_eq hrem with ⟨D, hDsub, hDcard⟩
    have hdisj : Disjoint U D := Finset.disjoint_left.mpr fun a ha hD =>
      (mem_sdiff.mp (hDsub hD)).2 ha
    refine ⟨U ∪ D, ?_, Finset.subset_union_left⟩
    rw [Finset.card_union_of_disjoint hdisj, hDcard]; omega
  rcases hex T hT with ⟨S, hScard, hsub⟩
  rcases Finset.card_eq_three.mp hScard with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  exact ⟨x, y, z, hxy, hxz, hyz, hsub⟩

private lemma exists_tri_of_share {e1 e2 : Fin 5 × Fin 5}
    (hsh : ¬ Disjoint ({e1.1, e1.2} : Finset (Fin 5)) {e2.1, e2.2}) :
    ∃ x y z : Fin 5, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ({e1.1, e1.2} : Finset (Fin 5)) ⊆ {x, y, z} ∧
      ({e2.1, e2.2} : Finset (Fin 5)) ⊆ {x, y, z} := by
  have h1 : ({e1.1, e1.2} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
  have h2 : ({e2.1, e2.2} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
  have hi : 1 ≤ (({e1.1, e1.2} : Finset (Fin 5)) ∩ {e2.1, e2.2}).card := by
    rw [Finset.not_disjoint_iff] at hsh
    rcases hsh with ⟨w, hw1, hw2⟩
    exact Finset.card_pos.mpr ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩
  have hu : (({e1.1, e1.2} : Finset (Fin 5)) ∪ {e2.1, e2.2}).card ≤ 3 := by
    have := Finset.card_union_add_card_inter ({e1.1, e1.2} : Finset (Fin 5)) {e2.1, e2.2}
    omega
  rcases exists_tri_superset hu with ⟨x, y, z, hxy, hxz, hyz, hsub⟩
  exact ⟨x, y, z, hxy, hxz, hyz,
    Finset.subset_union_left.trans hsub, Finset.subset_union_right.trans hsub⟩

private lemma edge_pair_card_eq_two {e : Fin 5 × Fin 5} (hlt : e.1.val < e.2.val) :
    ({e.1, e.2} : Finset (Fin 5)).card = 2 :=
  Finset.card_pair (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt)

private lemma two_edges_union_card_ge_three {e1 e2 : Fin 5 × Fin 5}
    (h1 : e1.1.val < e1.2.val) (h2 : e2.1.val < e2.2.val) (hne : e1 ≠ e2) :
    3 ≤ (({e1.1, e1.2} : Finset (Fin 5)) ∪ {e2.1, e2.2}).card := by
  by_contra hlt
  push Not at hlt
  have hsub : ({e1.1, e1.2} : Finset (Fin 5)) = {e2.1, e2.2} := by
    have h1c := edge_pair_card_eq_two h1
    have h2c := edge_pair_card_eq_two h2
    have hle1 : ({e1.1, e1.2} : Finset (Fin 5)).card =
        (({e1.1, e1.2} : Finset (Fin 5)) ∪ {e2.1, e2.2}).card := by
      have := Finset.card_le_card (Finset.subset_union_left (s₁ := ({e1.1, e1.2} : Finset (Fin 5))) (s₂ := {e2.1, e2.2})); omega
    have hle2 : ({e2.1, e2.2} : Finset (Fin 5)).card =
        (({e1.1, e1.2} : Finset (Fin 5)) ∪ {e2.1, e2.2}).card := by
      have := Finset.card_le_card (Finset.subset_union_right (s₁ := ({e1.1, e1.2} : Finset (Fin 5))) (s₂ := {e2.1, e2.2})); omega
    exact (Finset.eq_of_subset_of_card_le Finset.subset_union_left (le_of_eq hle1.symm)).trans
          (Finset.eq_of_subset_of_card_le Finset.subset_union_right (le_of_eq hle2.symm)).symm
  have m1 : e1.1 ∈ ({e2.1, e2.2} : Finset (Fin 5)) := hsub ▸ mem_insert_self _ _
  have m2 : e1.2 ∈ ({e2.1, e2.2} : Finset (Fin 5)) := hsub ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at m1 m2
  apply hne; apply Prod.ext
  · rcases m1 with h | h; exact h
    rcases m2 with h' | h'
    · exfalso; rw [h, h'] at h1; omega
    · exfalso; rw [h, h'] at h1; exact lt_irrefl _ h1
  · rcases m2 with h | h
    · rcases m1 with h' | h'
      · exfalso; rw [h, h'] at h1; exact lt_irrefl _ h1
      · exfalso; rw [h, h'] at h1; omega
    · exact h

private lemma three_edges_not_all_disjoint {e1 e2 e3 : Fin 5 × Fin 5}
    (h1 : e1.1.val < e1.2.val) (h2 : e2.1.val < e2.2.val) (h3 : e3.1.val < e3.2.val) :
    ¬ Disjoint ({e1.1, e1.2} : Finset (Fin 5)) {e2.1, e2.2} ∨
    ¬ Disjoint ({e1.1, e1.2} : Finset (Fin 5)) {e3.1, e3.2} ∨
    ¬ Disjoint ({e2.1, e2.2} : Finset (Fin 5)) {e3.1, e3.2} := by
  by_contra hall; push Not at hall
  have c1 := edge_pair_card_eq_two h1
  have c2 := edge_pair_card_eq_two h2
  have c3 := edge_pair_card_eq_two h3
  have hdisj123 : Disjoint (({e1.1, e1.2} : Finset (Fin 5)) ∪ {e2.1, e2.2}) {e3.1, e3.2} :=
    Finset.disjoint_union_left.mpr ⟨hall.2.1, hall.2.2⟩
  have hbig : (({e1.1, e1.2} : Finset (Fin 5)) ∪ {e2.1, e2.2} ∪ {e3.1, e3.2}).card = 6 := by
    rw [Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hall.1, c1, c2, c3]
  have hle5 : (({e1.1, e1.2} : Finset (Fin 5)) ∪ {e2.1, e2.2} ∪ {e3.1, e3.2}).card ≤ 5 :=
    le_trans (Finset.card_le_univ _) (by simp)
  omega

private lemma four_edges_two_pairs_share {e1 e2 f1 f2 : Fin 5 × Fin 5}
    (he1 : e1.1.val < e1.2.val) (he2 : e2.1.val < e2.2.val) (he12 : e1 ≠ e2)
    (hf1 : f1.1.val < f1.2.val) (hf2 : f2.1.val < f2.2.val) (hf12 : f1 ≠ f2) :
    ¬ Disjoint ({e1.1, e1.2} : Finset (Fin 5)) {f1.1, f1.2} ∨
    ¬ Disjoint ({e1.1, e1.2} : Finset (Fin 5)) {f2.1, f2.2} ∨
    ¬ Disjoint ({e2.1, e2.2} : Finset (Fin 5)) {f1.1, f1.2} ∨
    ¬ Disjoint ({e2.1, e2.2} : Finset (Fin 5)) {f2.1, f2.2} := by
  by_contra hall; push Not at hall
  have hUE : 3 ≤ (({e1.1, e1.2} : Finset (Fin 5)) ∪ {e2.1, e2.2}).card :=
    two_edges_union_card_ge_three he1 he2 he12
  have hUF : 3 ≤ (({f1.1, f1.2} : Finset (Fin 5)) ∪ {f2.1, f2.2}).card :=
    two_edges_union_card_ge_three hf1 hf2 hf12
  have hdisj : Disjoint (({e1.1, e1.2} : Finset (Fin 5)) ∪ {e2.1, e2.2})
                        (({f1.1, f1.2} : Finset (Fin 5)) ∪ {f2.1, f2.2}) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hall.1, hall.2.1⟩,
       Finset.disjoint_union_right.mpr ⟨hall.2.2.1, hall.2.2.2⟩⟩
  have hle5 : ((({e1.1, e1.2} : Finset (Fin 5)) ∪ {e2.1, e2.2}) ∪
               (({f1.1, f1.2} : Finset (Fin 5)) ∪ {f2.1, f2.2})).card ≤ 5 :=
    le_trans (Finset.card_le_univ _) (by simp)
  rw [Finset.card_union_of_disjoint hdisj] at hle5; omega

private lemma b3Free_badCols_card_eq_one_three {p : Pat5} {E : Finset (Fin 5 × Fin 5)}
    (hno : ¬ p.HasRainbow (EndToEnd.graphBook 3))
    (hE_def : E = Finset.univ.filter (fun e => e.1.val < e.2.val))
    {badCols : Finset ℕ} {cb : ℕ}
    (hcb_eq : badCols = {cb})
    (hmem_bad : ∀ f1 ∈ E, ∀ f2 ∈ E, f1 ≠ f2 → p.edge f1.1 f1.2 = p.edge f2.1 f2.2 → p.edge f1.1 f1.2 ∈ badCols)
    (hc3 : (E.filter (fun e => p.edge e.1 e.2 = cb)).card = 3) : False := by
  rcases Finset.card_eq_three.mp hc3 with ⟨e1, e2, e3, _, _, _, hs⟩
  have hlt : ∀ e ∈ ({e1, e2, e3} : Finset (Fin 5 × Fin 5)), e.1.val < e.2.val := fun e he => by
    have hE := (mem_filter.mp (hs.symm ▸ he)).1
    rw [hE_def] at hE; exact (mem_filter.mp hE).2
  have hsh := three_edges_not_all_disjoint
    (hlt e1 (by simp)) (hlt e2 (by simp)) (hlt e3 (by simp))
  have htri_of : ∀ (a b c0 : Fin 5 × Fin 5), ({e1, e2, e3} : Finset _) = {a, b, c0} →
      ¬ Disjoint ({a.1, a.2} : Finset (Fin 5)) {b.1, b.2} → False := by
    intro a b c0 heq hnd
    rcases exists_tri_of_share hnd with ⟨x, y, z, hxy, hxz, hyz, hsa, hsb⟩
    refine exists_b3_avoiding_tri hno hE_def hxy hxz hyz fun f1 hf1 f2 hf2 hne hcol => ?_
    have hfc : p.edge f1.1 f1.2 = cb := by
      have hm := hmem_bad f1 hf1 f2 hf2 hne hcol; rwa [hcb_eq, mem_singleton] at hm
    have m1 : f1 ∈ ({a, b, c0} : Finset _) := by rw [← heq, ← hs]; exact mem_filter.mpr ⟨hf1, hfc⟩
    have m2 : f2 ∈ ({a, b, c0} : Finset _) := by rw [← heq, ← hs]; exact mem_filter.mpr ⟨hf2, hcol.symm.trans hfc⟩
    simp only [mem_insert, mem_singleton] at m1 m2
    rcases m1 with rfl | rfl | rfl
    · exact Or.inl hsa
    · exact Or.inl hsb
    · rcases m2 with rfl | rfl | rfl
      · exact Or.inr hsa
      · exact Or.inr hsb
      · exact (hne rfl).elim
  rcases hsh with h | h | h
  · exact htri_of e1 e2 e3 rfl h
  · exact htri_of e1 e3 e2 (by ext u; simp; tauto) h
  · exact htri_of e2 e3 e1 (by ext u; simp; tauto) h

private lemma b3Free_badCols_card_eq_two {p : Pat5} {E : Finset (Fin 5 × Fin 5)}
    (hno : ¬ p.HasRainbow (EndToEnd.graphBook 3))
    (hE_def : E = Finset.univ.filter (fun e => e.1.val < e.2.val))
    {badCols : Finset ℕ} {c1 c2 : ℕ}
    (hsetc : badCols = {c1, c2})
    (hmem_bad : ∀ f1 ∈ E, ∀ f2 ∈ E, f1 ≠ f2 → p.edge f1.1 f1.2 = p.edge f2.1 f2.2 → p.edge f1.1 f1.2 ∈ badCols)
    (hc1 : (E.filter (fun e => p.edge e.1 e.2 = c1)).card = 2)
    (hc2 : (E.filter (fun e => p.edge e.1 e.2 = c2)).card = 2) : False := by
  rcases Finset.card_eq_two.mp hc1 with ⟨e1, e2, he12, hs1⟩
  rcases Finset.card_eq_two.mp hc2 with ⟨f1, f2, hf12, hs2⟩
  have hlt1 : ∀ e ∈ ({e1, e2} : Finset (Fin 5 × Fin 5)), e.1.val < e.2.val := fun e he => by
    have hE := (mem_filter.mp (hs1.symm ▸ he)).1
    rw [hE_def] at hE; exact (mem_filter.mp hE).2
  have hlt2 : ∀ e ∈ ({f1, f2} : Finset (Fin 5 × Fin 5)), e.1.val < e.2.val := fun e he => by
    have hE := (mem_filter.mp (hs2.symm ▸ he)).1
    rw [hE_def] at hE; exact (mem_filter.mp hE).2
  have hsh := four_edges_two_pairs_share
    (hlt1 e1 (by simp)) (hlt1 e2 (by simp)) he12
    (hlt2 f1 (by simp)) (hlt2 f2 (by simp)) hf12
  have hfin_pair : ∀ (a a' b b' : Fin 5 × Fin 5),
      E.filter (fun e => p.edge e.1 e.2 = c1) = {a, a'} →
      E.filter (fun e => p.edge e.1 e.2 = c2) = {b, b'} →
      ¬ Disjoint ({a.1, a.2} : Finset (Fin 5)) {b.1, b.2} → False := by
    intro a a' b b' hsa hsb hnd
    rcases exists_tri_of_share hnd with ⟨x, y, z, hxy, hxz, hyz, hsubA, hsubB⟩
    refine exists_b3_avoiding_tri hno hE_def hxy hxz hyz fun g1 hg1 g2 hg2 hne hcol => ?_
    have hgc : p.edge g1.1 g1.2 = c1 ∨ p.edge g1.1 g1.2 = c2 := by
      have hm := hmem_bad g1 hg1 g2 hg2 hne hcol
      rwa [hsetc, mem_insert, mem_singleton] at hm
    rcases hgc with hc | hc
    · have m1 : g1 ∈ ({a, a'} : Finset _) := by rw [← hsa]; exact mem_filter.mpr ⟨hg1, hc⟩
      have m2 : g2 ∈ ({a, a'} : Finset _) := by rw [← hsa]; exact mem_filter.mpr ⟨hg2, hcol.symm.trans hc⟩
      simp only [mem_insert, mem_singleton] at m1 m2
      rcases m1 with rfl | rfl
      · exact Or.inl hsubA
      · rcases m2 with rfl | rfl; exact Or.inr hsubA; exact (hne rfl).elim
    · have m1 : g1 ∈ ({b, b'} : Finset _) := by rw [← hsb]; exact mem_filter.mpr ⟨hg1, hc⟩
      have m2 : g2 ∈ ({b, b'} : Finset _) := by rw [← hsb]; exact mem_filter.mpr ⟨hg2, hcol.symm.trans hc⟩
      simp only [mem_insert, mem_singleton] at m1 m2
      rcases m1 with rfl | rfl
      · exact Or.inl hsubB
      · rcases m2 with rfl | rfl; exact Or.inr hsubB; exact (hne rfl).elim
  rcases hsh with h | h | h | h
  · exact hfin_pair e1 e2 f1 f2 hs1 hs2 h
  · exact hfin_pair e1 e2 f2 f1 hs1 (by rw [hs2, Finset.pair_comm]) h
  · exact hfin_pair e2 e1 f1 f2 (by rw [hs1, Finset.pair_comm]) hs2 h
  · exact hfin_pair e2 e1 f2 f1 (by rw [hs1, Finset.pair_comm]) (by rw [hs2, Finset.pair_comm]) h

/-- Every `B_3`-free coloring of `K_5` uses at most `7` distinct colors. -/
lemma b3Free_card_colors_le_seven {p : Pat5} (hno : ¬ p.HasRainbow (EndToEnd.graphBook 3)) :
    p.toList.toFinset.card ≤ 7 := by
  by_contra hgt
  push Not at hgt
  set E : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun e => e.1.val < e.2.val) with hE_def
  have hE_card : E.card = 10 := by decide
  have hE_img : E.image (fun e => p.edge e.1 e.2) = p.toList.toFinset := by
    ext c
    simp only [hE_def, mem_image, mem_filter, mem_univ, true_and, List.mem_toFinset, Pat5.toList,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨a, b⟩, hlt, rfl⟩
      fin_cases a <;> fin_cases b <;> simp at hlt <;> simp [Pat5.edge]
    · intro hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  let colFib (c : ℕ) : Finset (Fin 5 × Fin 5) := E.filter (fun e => p.edge e.1 e.2 = c)
  set C : Finset ℕ := p.toList.toFinset with hC_def
  have hsum_fib : ∑ c ∈ C, (colFib c).card = 10 := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun e : Fin 5 × Fin 5 => p.edge e.1 e.2)
      (s := E) (t := C) (fun e he => by
        change p.edge e.1 e.2 ∈ C; rw [← hE_img]; exact mem_image_of_mem _ he)
    rw [hE_card] at h; exact h.symm
  have hpos : ∀ c ∈ C, 1 ≤ (colFib c).card := fun c hc => by
    have : c ∈ E.image (fun e => p.edge e.1 e.2) := by rw [hE_img]; exact hc
    rcases mem_image.mp this with ⟨e, he, hce⟩
    exact Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hce⟩⟩
  have hsum_exc : ∑ c ∈ C, ((colFib c).card - 1) ≤ 2 := by
    have hadd : ∑ c ∈ C, ((colFib c).card - 1 + 1) = ∑ c ∈ C, (colFib c).card :=
      Finset.sum_congr rfl fun c hc => Nat.sub_add_cancel (hpos c hc)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hsum_fib] at hadd
    omega
  let badCols : Finset ℕ := C.filter (fun c => 2 ≤ (colFib c).card)
  have hmem_bad : ∀ f1 ∈ E, ∀ f2 ∈ E, f1 ≠ f2 → p.edge f1.1 f1.2 = p.edge f2.1 f2.2 →
      p.edge f1.1 f1.2 ∈ badCols := fun f1 hf1 f2 hf2 hne hc =>
    mem_filter.mpr ⟨by rw [← hE_img]; exact mem_image_of_mem _ hf1,
      Finset.one_lt_card.mpr ⟨f1, mem_filter.mpr ⟨hf1, rfl⟩, f2, mem_filter.mpr ⟨hf2, hc.symm⟩, hne⟩⟩
  have hbad_cols_le : badCols.card ≤ 2 := by
    calc badCols.card = ∑ _c ∈ badCols, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ c ∈ badCols, ((colFib c).card - 1) :=
          Finset.sum_le_sum fun c hc => by have := (mem_filter.mp hc).2; omega
      _ ≤ ∑ c ∈ C, ((colFib c).card - 1) :=
          Finset.sum_le_sum_of_subset (fun x hx => (mem_filter.mp hx).1)
      _ ≤ 2 := hsum_exc
  have hbad_card : ∀ c ∈ badCols, (colFib c).card = 2 ∨ (colFib c).card = 3 := fun c hc => by
    have hle : (colFib c).card - 1 ≤ 2 :=
      le_trans (Finset.single_le_sum (f := fun x => (colFib x).card - 1)
        (fun _ _ => Nat.zero_le _) (mem_filter.mp hc).1) hsum_exc
    have hge := (mem_filter.mp hc).2
    clear hsum_fib hpos hsum_exc hE_img
    omega
  by_cases hbc0 : badCols.card = 0
  · refine exists_b3_avoiding_tri hno hE_def (x := 0) (y := 1) (z := 2) (by decide) (by decide) (by decide) ?_
    intro f1 hf1 f2 hf2 hne hcol
    have := hmem_bad f1 hf1 f2 hf2 hne hcol
    rw [Finset.card_eq_zero.mp hbc0] at this; simp at this
  · by_cases hbc1 : badCols.card = 1
    · rcases Finset.card_eq_one.mp hbc1 with ⟨cb, hcb_eq⟩
      have hcb_mem : cb ∈ badCols := by rw [hcb_eq]; exact mem_singleton_self cb
      rcases hbad_card cb hcb_mem with hc2 | hc3
      · rcases Finset.card_eq_two.mp hc2 with ⟨e1, e2, _, hs⟩
        have he1E : e1 ∈ E := (mem_filter.mp (hs.symm ▸ mem_insert_self e1 _)).1
        rcases exists_tri_superset (T := {e1.1, e1.2}) (le_trans Finset.card_le_two (by decide)) with ⟨x, y, z, hxy, hxz, hyz, hsub⟩
        refine exists_b3_avoiding_tri hno hE_def hxy hxz hyz fun f1 hf1 f2 hf2 hne hcol => ?_
        have hfc : p.edge f1.1 f1.2 = cb := by
          have hm := hmem_bad f1 hf1 f2 hf2 hne hcol; rwa [hcb_eq, mem_singleton] at hm
        have m1 : f1 ∈ ({e1, e2} : Finset _) := by rw [← hs]; exact mem_filter.mpr ⟨hf1, hfc⟩
        have m2 : f2 ∈ ({e1, e2} : Finset _) := by rw [← hs]; exact mem_filter.mpr ⟨hf2, hcol.symm.trans hfc⟩
        simp only [mem_insert, mem_singleton] at m1 m2
        rcases m1 with rfl | rfl
        · exact Or.inl hsub
        · rcases m2 with rfl | rfl
          · exact Or.inr hsub
          · exact (hne rfl).elim
      · exact b3Free_badCols_card_eq_one_three hno hE_def hcb_eq hmem_bad hc3
    · have hbc2 : badCols.card = 2 := by omega
      rcases Finset.card_eq_two.mp hbc2 with ⟨c1, c2, h12c, hsetc⟩
      have hc1_mem : c1 ∈ badCols := by rw [hsetc]; exact mem_insert_self c1 _
      have hc2_mem : c2 ∈ badCols := by rw [hsetc]; exact mem_insert_of_mem (mem_singleton_self c2)
      have hcard_each : (colFib c1).card = 2 ∧ (colFib c2).card = 2 := by
        have hsum2 : ((colFib c1).card - 1) + ((colFib c2).card - 1) ≤ 2 := by
          have hsub : badCols ⊆ C := fun x hx => (mem_filter.mp hx).1
          have := Finset.sum_le_sum_of_subset (f := fun c => (colFib c).card - 1) hsub
          rw [hsetc, Finset.sum_pair h12c] at this; omega
        have g1 := (mem_filter.mp hc1_mem).2; have g2 := (mem_filter.mp hc2_mem).2; omega
      exact b3Free_badCols_card_eq_two hno hE_def hsetc hmem_bad hcard_each.1 hcard_each.2

private lemma isRGS_valid7_of_card_le {q : Pat5} (hrgs : q.IsRGS)
    (hcard : q.toList.toFinset.card ≤ 7) : q.Valid 7 := by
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

/-- Canonicalize any `B_3`-free `Pat5` directly into `orbitsTree7`. -/
lemma b3Free_exists_canon7 {m : ℕ} {p : Pat5} (hp : p.Valid m)
    (hno : ¬ p.HasRainbow (EndToEnd.graphBook 3)) :
    ∃ (π : Equiv.Perm (Fin 5)) (σ : Equiv.Perm (Fin m)),
      let q := (permPat5 π p).map (permFun σ)
      q.Valid 7 ∧ orbitsTree7.Mem q := by
  rcases exists_canon5 p hp with ⟨π, σ, _, hrgs, hmin⟩
  refine ⟨π, σ, ?_⟩
  let q := (permPat5 π p).map (permFun σ)
  have hq_no : ¬ q.HasRainbow (EndToEnd.graphBook 3) := fun hrq =>
    hno (Pat5.hasRainbow_perm π (Pat5.hasRainbow_recolor (permFun_injective σ) hrq))
  have hq_val7 : q.Valid 7 := isRGS_valid7_of_card_le hrgs (b3Free_card_colors_le_seven hq_no)
  exact ⟨hq_val7, mem_of_checkRGSWitness orbits7_complete q hq_val7 hrgs hmin⟩

/-! ### Section 2: 7-Vertex Tutte–Berge Classification (`ν(H) ≤ 2` on `Fin 7`) -/

/-- Allowed color pairs `(a, b)` (with spine color `0`) for the 4 maximal
`ν(H) ≤ 2` Tutte–Berge templates on `{1..7}` (matching `cert_b3_m8_tb_flag5.json` verbatim):
- `τ = 0`: `B3_S0_(5, 1, 1)` (`K_5 ⊔ 2K_1` on `{1..5}`)
- `τ = 1`: `B3_S0_(3, 3, 1)` (`K_3 ⊔ K_3 ⊔ K_1` on `{1,2,3}` and `{4,5,6}`)
- `τ = 2`: `B3_S1_(3, 1, 1, 1)` (`S = {1}`, `K_3` on `{2,3,4}`)
- `τ = 3`: `B3_S2_(1, 1, 1, 1, 1)` (`S = {1, 2}`, vertex cover) -/
def tbAllowed7 (τ : Fin 4) (a b : Fin 8) : Bool :=
  if a == b || a.val == 0 || b.val == 0 then true
  else
    match τ with
    | 0 => decide (a.val ≤ 5 ∧ b.val ≤ 5)
    | 1 => decide ((a.val ≤ 3 ∧ b.val ≤ 3) ∨ (4 ≤ a.val ∧ a.val ≤ 6 ∧ 4 ≤ b.val ∧ b.val ≤ 6))
    | 2 => decide (a.val = 1 ∨ b.val = 1 ∨ (2 ≤ a.val ∧ a.val ≤ 4 ∧ 2 ≤ b.val ∧ b.val ≤ 4))
    | 3 => decide (a.val ≤ 2 ∨ b.val ≤ 2)

/-- Given an injective map `f : Fin 7 ↪ Fin 7` on a subset `T`, extend it to a permutation of `Fin 7`. -/
private lemma exists_perm_fin7_of_inj {T : Finset (Fin 7)} (f : Fin 7 → Fin 7)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x = y) :
    ∃ π : Equiv.Perm (Fin 7), ∀ x ∈ T, π x = f x := by
  classical
  let img := T.image f
  have hcard_eq : img.card = T.card :=
    Finset.card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h)
  have hcomp_eq : (Finset.univ \ T).card = (Finset.univ \ img).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.inter_eq_left.mpr (Finset.subset_univ _), hcard_eq]
  have hnon := Finset.equivOfCardEq hcomp_eq
  let g : Fin 7 → Fin 7 := fun x =>
    if hx : x ∈ T then f x else (hnon ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val
  have hg_inj : Function.Injective g := by
    intro x y hxy
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
    · dsimp only [g] at hxy; rw [dif_pos hx, dif_pos hy] at hxy
      exact hinj x hx y hy hxy
    · dsimp only [g] at hxy; rw [dif_pos hx, dif_neg hy] at hxy
      have hm : f x ∈ img := mem_image_of_mem f hx
      exact ((Finset.mem_sdiff.mp (hnon ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).property).2 (hxy ▸ hm)).elim
    · dsimp only [g] at hxy; rw [dif_neg hx, dif_pos hy] at hxy
      have hm : f y ∈ img := mem_image_of_mem f hy
      exact ((Finset.mem_sdiff.mp (hnon ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).property).2 (hxy.symm ▸ hm)).elim
    · dsimp only [g] at hxy; rw [dif_neg hx, dif_neg hy] at hxy
      exact congrArg Subtype.val (hnon.injective (Subtype.ext hxy))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj),
    fun x hx => by change g x = f x; simp [g, hx]⟩

private lemma exists_perm_fin7_map_finset (A : Finset (Fin 7)) {k : ℕ} (hk : A.card ≤ k) (hk7 : k ≤ 7) :
    ∃ π : Equiv.Perm (Fin 7), ∀ x ∈ A, (π x).val < k := by
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
  let f : Fin 7 → Fin 7 := fun x =>
    if hx : x ∈ A then ⟨(e.symm ⟨x, hx⟩).val, by have := (e.symm ⟨x, hx⟩).isLt; omega⟩ else x
  have hinj : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y := fun x hx y hy h => by
    dsimp only [f] at h; rw [dif_pos hx, dif_pos hy] at h
    have hv : (e.symm ⟨x, hx⟩).val = (e.symm ⟨y, hy⟩).val := by
      have h' := congrArg Fin.val h; dsimp only at h'; exact h'
    exact congrArg Subtype.val (e.symm.injective (Fin.ext hv))
  rcases exists_perm_fin7_of_inj f hinj with ⟨π, hπ⟩
  refine ⟨π, fun x hx => ?_⟩
  rw [hπ x hx]; dsimp only [f]; rw [dif_pos hx]
  exact lt_of_lt_of_le (e.symm ⟨x, hx⟩).isLt hk

private lemma exists_perm_fin7_map_two (A B : Finset (Fin 7)) (hdisj : Disjoint A B)
    {offA kA offB kB : ℕ} (hA : A.card ≤ kA) (hB : B.card ≤ kB)
    (hsep : offA + kA ≤ offB) (hB7 : offB + kB ≤ 7) :
    ∃ π : Equiv.Perm (Fin 7),
      (∀ x ∈ A, offA ≤ (π x).val ∧ (π x).val < offA + kA) ∧
      (∀ x ∈ B, offB ≤ (π x).val ∧ (π x).val < offB + kB) := by
  let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
  let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (by simp)).symm
  let f : Fin 7 → Fin 7 := fun x =>
    if hx : x ∈ A then ⟨offA + (eA.symm ⟨x, hx⟩).val, by have := (eA.symm ⟨x, hx⟩).isLt; omega⟩
    else if hx' : x ∈ B then ⟨offB + (eB.symm ⟨x, hx'⟩).val, by have := (eB.symm ⟨x, hx'⟩).isLt; omega⟩
    else x
  have hinj : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, f x = f y → x = y := by
    intro x hx y hy h
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · dsimp only [f] at h; rw [dif_pos hxA, dif_pos hyA] at h
      have hv : (eA.symm ⟨x, hxA⟩).val = (eA.symm ⟨y, hyA⟩).val := by
        have := congrArg Fin.val h; dsimp only at this; omega
      exact congrArg Subtype.val (eA.symm.injective (Fin.ext hv))
    · have hyB : y ∈ B := (mem_union.mp hy).resolve_left hyA
      dsimp only [f] at h; rw [dif_pos hxA, dif_neg hyA, dif_pos hyB] at h
      have hv := congrArg Fin.val h; dsimp only at hv
      have := (eA.symm ⟨x, hxA⟩).isLt; omega
    · have hxB : x ∈ B := (mem_union.mp hx).resolve_left hxA
      dsimp only [f] at h; rw [dif_neg hxA, dif_pos hxB, dif_pos hyA] at h
      have hv := congrArg Fin.val h; dsimp only at hv
      have := (eA.symm ⟨y, hyA⟩).isLt; omega
    · have hxB : x ∈ B := (mem_union.mp hx).resolve_left hxA
      have hyB : y ∈ B := (mem_union.mp hy).resolve_left hyA
      dsimp only [f] at h; rw [dif_neg hxA, dif_pos hxB, dif_neg hyA, dif_pos hyB] at h
      have hv : (eB.symm ⟨x, hxB⟩).val = (eB.symm ⟨y, hyB⟩).val := by
        have := congrArg Fin.val h; dsimp only at this; omega
      exact congrArg Subtype.val (eB.symm.injective (Fin.ext hv))
  rcases exists_perm_fin7_of_inj f hinj with ⟨π, hπ⟩
  refine ⟨π, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hπ x (mem_union_left _ hx)]; dsimp only [f]; rw [dif_pos hx]
    have := (eA.symm ⟨x, hx⟩).isLt; dsimp only; omega
  · have hxA : x ∉ A := fun h => Finset.disjoint_left.mp hdisj h hx
    rw [hπ x (mem_union_right _ hx)]; dsimp only [f]; rw [dif_neg hxA, dif_pos hx]
    have := (eB.symm ⟨x, hx⟩).isLt; dsimp only; omega

/-- Extend a permutation of `Fin 7` to a permutation of `Fin 8` fixing `0` and shifting `1..7`. -/
private def liftPerm7To8 (π : Equiv.Perm (Fin 7)) : Equiv.Perm (Fin 8) where
  toFun i := if h : i.val = 0 then 0 else ⟨(π ⟨i.val - 1, by omega⟩).val + 1, by have := (π ⟨i.val - 1, by omega⟩).isLt; omega⟩
  invFun i := if h : i.val = 0 then 0 else ⟨(π.symm ⟨i.val - 1, by omega⟩).val + 1, by have := (π.symm ⟨i.val - 1, by omega⟩).isLt; omega⟩
  left_inv i := by
    by_cases h : i.val = 0
    · apply Fin.ext; simp [h]
    · apply Fin.ext; simp only [dif_neg h, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, Equiv.symm_apply_apply]; omega
  right_inv i := by
    by_cases h : i.val = 0
    · apply Fin.ext; simp [h]
    · apply Fin.ext; simp only [dif_neg h, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, Equiv.apply_symm_apply]; omega

/-- **7-Vertex Tutte–Berge Classification Theorem for Book `B_3` (`m = 8`)**:
For any `B_3`-free balanced 8-coloring `c` and any distinct vertices `u ≠ v`, there exist a
template `τ : Fin 4` and a color permutation `σ : Equiv.Perm (Fin 8)` sending `c(u, v) ↦ 0`
such that every third vertex `w ∉ {u, v}` produces an allowed pair in `tbAllowed7 τ`. -/
theorem exists_tbTemplate7_of_no_B3 {n t : ℕ} (c : BalancedColoring n 8 t)
    (hno : ¬ HasRainbow c (EndToEnd.graphBook 3)) {u v : Fin n} (huv : u ≠ v) :
    ∃ (τ : Fin 4) (σ : Equiv.Perm (Fin 8)),
      σ (c.color u v) = 0 ∧
      ∀ w : Fin n, w ≠ u → w ≠ v →
        tbAllowed7 τ (σ (c.color u w)) (σ (c.color v w)) = true := by
  classical
  let σ0 : Equiv.Perm (Fin 8) := Equiv.swap 0 (c.color u v)
  have hσ0 : σ0 (c.color u v) = 0 := Equiv.swap_apply_right 0 (c.color u v)
  let c0 (x y : Fin n) : Fin 8 := σ0 (c.color x y)
  have hc0_uv : c0 u v = 0 := hσ0
  -- Define simple graph H on Fin 7 whose vertices represent non-spine colors 1..7
  let colOf7 (i : Fin 7) : Fin 8 := ⟨i.val + 1, by omega⟩
  let H : SimpleGraph (Fin 7) := {
    Adj := fun i j => i ≠ j ∧ ∃ w : Fin n, w ≠ u ∧ w ≠ v ∧
      ((c0 u w = colOf7 i ∧ c0 v w = colOf7 j) ∨ (c0 u w = colOf7 j ∧ c0 v w = colOf7 i))
    symm := ⟨fun _ _ ⟨hne, w, hwu, hwv, hor⟩ => ⟨hne.symm, w, hwu, hwv, hor.symm⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
  }
  -- No matching in H has > 4 vertices (else 3 disjoint edges yield a rainbow Book B_3!)
  have hno_match : ∀ M : H.Subgraph, M.IsMatching → M.verts.ncard ≤ 4 := by
    intro M hM
    by_contra hbig
    push Not at hbig
    have hcard_ge : 5 ≤ M.verts.toFinset.card := by
      rw [Set.ncard_eq_toFinset_card'] at hbig; exact hbig
    have hex_edge : ∀ x ∈ M.verts, ∃ y ∈ M.verts, M.Adj x y ∧ y ≠ x := fun x hx => by
      rcases hM hx with ⟨y, hxy, _⟩
      exact ⟨y, M.edge_vert hxy.symm, hxy, (H.ne_of_adj (M.adj_sub hxy)).symm⟩
    -- Pick 3 pairwise-distinct matching edges from ≥ 5 covered vertices
    have hm_ne : M.verts.toFinset.Nonempty := Finset.card_pos.mp (by omega)
    rcases hm_ne with ⟨a1, ha1⟩
    rcases hex_edge a1 (Set.mem_toFinset.mp ha1) with ⟨b1, hb1, he1, hba1⟩
    have hrem1 : 3 ≤ (M.verts.toFinset \ {a1, b1}).card := by
      have hsub : ({a1, b1} : Finset (Fin 7)) ⊆ M.verts.toFinset := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl; exact ha1; exact Set.mem_toFinset.mpr hb1
      have hc2 : ({a1, b1} : Finset (Fin 7)).card = 2 := by simp [hba1.symm]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hc2]; omega
    rcases Finset.card_pos.mp (by omega : 0 < (M.verts.toFinset \ {a1, b1}).card) with ⟨a2, ha2⟩
    rcases mem_sdiff.mp ha2 with ⟨ha2m, ha2n⟩
    rcases hex_edge a2 (Set.mem_toFinset.mp ha2m) with ⟨b2, hb2, he2, hba2⟩
    have hne_12 : ∀ z, z = b2 → z ≠ a1 ∧ z ≠ b1 := fun z hz => by
      subst hz
      constructor
      · intro h; subst h
        have := (hM (Set.mem_toFinset.mp ha1)).unique he1 he2.symm
        exact ha2n (by simp [this])
      · intro h; subst h
        have := (hM hb1).unique he1.symm he2.symm
        exact ha2n (by simp [this])
    have hb2_ne := hne_12 b2 rfl
    have hrem2 : 1 ≤ (M.verts.toFinset \ {a1, b1, a2, b2}).card := by
      have hsub : ({a1, b1, a2, b2} : Finset (Fin 7)) ⊆ M.verts.toFinset := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        exact ha1; exact Set.mem_toFinset.mpr hb1; exact ha2m; exact Set.mem_toFinset.mpr hb2
      simp only [mem_insert, mem_singleton, not_or] at ha2n
      have hc4 : ({a1, b1, a2, b2} : Finset (Fin 7)).card = 4 := by
        simp [hba1.symm, hba2.symm, Ne.symm ha2n.1, Ne.symm ha2n.2,
          Ne.symm hb2_ne.1, Ne.symm hb2_ne.2]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hc4]; omega
    rcases Finset.card_pos.mp (by omega : 0 < (M.verts.toFinset \ {a1, b1, a2, b2}).card) with ⟨a3, ha3⟩
    rcases mem_sdiff.mp ha3 with ⟨ha3m, ha3n⟩
    rcases hex_edge a3 (Set.mem_toFinset.mp ha3m) with ⟨b3, hb3, he3, hba3⟩
    have hb3_ne : b3 ≠ a1 ∧ b3 ≠ b1 ∧ b3 ≠ a2 ∧ b3 ≠ b2 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; subst h; exact ha3n (by simp [(hM (Set.mem_toFinset.mp ha1)).unique he1 he3.symm])
      · intro h; subst h; exact ha3n (by simp [(hM hb1).unique he1.symm he3.symm])
      · intro h; subst h; exact ha3n (by simp [(hM (Set.mem_toFinset.mp ha2m)).unique he2 he3.symm])
      · intro h; subst h; exact ha3n (by simp [(hM hb2).unique he2.symm he3.symm])
    simp only [mem_insert, mem_singleton, not_or] at ha2n ha3n
    rcases (M.adj_sub he1).2 with ⟨w1, hw1u, hw1v, hw1c⟩
    rcases (M.adj_sub he2).2 with ⟨w2, hw2u, hw2v, hw2c⟩
    rcases (M.adj_sub he3).2 with ⟨w3, hw3u, hw3v, hw3c⟩
    have hc_pair : ∀ {x y : Fin 7} {w : Fin n},
        ((c0 u w = colOf7 x ∧ c0 v w = colOf7 y) ∨ (c0 u w = colOf7 y ∧ c0 v w = colOf7 x)) →
        ({c0 u w, c0 v w} : Finset (Fin 8)) = {colOf7 x, colOf7 y} := fun hor => by
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Finset.pair_comm]
    have hdisj_col : ∀ {x1 y1 x2 y2 : Fin 7},
        x1 ≠ x2 → x1 ≠ y2 → y1 ≠ x2 → y1 ≠ y2 →
        ∀ {w w' : Fin n},
          ((c0 u w = colOf7 x1 ∧ c0 v w = colOf7 y1) ∨ (c0 u w = colOf7 y1 ∧ c0 v w = colOf7 x1)) →
          ((c0 u w' = colOf7 x2 ∧ c0 v w' = colOf7 y2) ∨ (c0 u w' = colOf7 y2 ∧ c0 v w' = colOf7 x2)) →
          c0 u w ≠ c0 u w' ∧ c0 u w ≠ c0 v w' ∧ c0 v w ≠ c0 u w' ∧ c0 v w ≠ c0 v w' := by
      intro x1 y1 x2 y2 h1 h2 h3 h4 w w' o1 o2
      have hinj7 : Function.Injective colOf7 := fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp only [colOf7] at this; omega)
      rcases o1 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases o2 with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;>
        simp [p1, p2, q1, q2, hinj7.ne h1, hinj7.ne h2, hinj7.ne h3, hinj7.ne h4]
    have hd12 := hdisj_col (Ne.symm ha2n.1) hb2_ne.1.symm (Ne.symm ha2n.2) hb2_ne.2.symm hw1c hw2c
    have hd13 := hdisj_col (Ne.symm ha3n.1) hb3_ne.1.symm (Ne.symm ha3n.2.1) hb3_ne.2.1.symm hw1c hw3c
    have hd23 := hdisj_col (Ne.symm ha3n.2.2.1) hb3_ne.2.2.1.symm (Ne.symm ha3n.2.2.2) hb3_ne.2.2.2.symm hw2c hw3c
    have hself : ∀ {x y : Fin 7} {w : Fin n}, x ≠ y →
        ((c0 u w = colOf7 x ∧ c0 v w = colOf7 y) ∨ (c0 u w = colOf7 y ∧ c0 v w = colOf7 x)) →
        c0 u w ≠ c0 v w ∧ c0 u w ≠ 0 ∧ c0 v w ≠ 0 := fun hxy hor => by
      have hne0 : ∀ z : Fin 7, colOf7 z ≠ 0 := fun z h => by
        have := congrArg Fin.val h; simp [colOf7] at this
      have hinj7 : Function.Injective colOf7 := fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp only [colOf7] at this; omega)
      rcases hor with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> simp [p1, p2, hinj7.ne hxy, hinj7.ne hxy.symm, hne0]
    have hs1 := hself hba1.symm hw1c
    have hs2 := hself hba2.symm hw2c
    have hs3 := hself hba3.symm hw3c
    have hw12 : w1 ≠ w2 := fun h => hd12.1 (by rw [h])
    have hw13 : w1 ≠ w3 := fun h => hd13.1 (by rw [h])
    have hw23 : w2 ≠ w3 := fun h => hd23.1 (by rw [h])
    let f : Fin 5 → Fin n | 0 => u | 1 => v | 2 => w1 | 3 => w2 | 4 => w3
    have hf_inj : Function.Injective f := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp only [f] at hij
      all_goals first | rfl | exact (huv hij).elim | exact (huv hij.symm).elim |
        exact (hw1u hij.symm).elim | exact (hw1u hij).elim |
        exact (hw1v hij.symm).elim | exact (hw1v hij).elim |
        exact (hw2u hij.symm).elim | exact (hw2u hij).elim |
        exact (hw2v hij.symm).elim | exact (hw2v hij).elim |
        exact (hw3u hij.symm).elim | exact (hw3u hij).elim |
        exact (hw3v hij.symm).elim | exact (hw3v hij).elim |
        exact (hw12 hij).elim | exact (hw12 hij.symm).elim |
        exact (hw13 hij).elim | exact (hw13 hij.symm).elim |
        exact (hw23 hij).elim | exact (hw23 hij.symm).elim
    apply hno
    refine ⟨⟨f, hf_inj⟩, fun a b d e hab hde hcol => ?_⟩
    have hc0eq : c0 (f a) (f b) = c0 (f d) (f e) := congrArg σ0 hcol
    have hcls : ∀ p q : Fin 5, (EndToEnd.graphBook 3).Adj p q →
        (s(p, q) = s(0, 1) ∧ c0 (f p) (f q) = 0) ∨
        (s(p, q) = s(0, 2) ∧ c0 (f p) (f q) = c0 u w1) ∨
        (s(p, q) = s(1, 2) ∧ c0 (f p) (f q) = c0 v w1) ∨
        (s(p, q) = s(0, 3) ∧ c0 (f p) (f q) = c0 u w2) ∨
        (s(p, q) = s(1, 3) ∧ c0 (f p) (f q) = c0 v w2) ∨
        (s(p, q) = s(0, 4) ∧ c0 (f p) (f q) = c0 u w3) ∨
        (s(p, q) = s(1, 4) ∧ c0 (f p) (f q) = c0 v w3) := by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp [EndToEnd.graphBook] at hpq
      all_goals
        have hsym : ∀ x y, c0 x y = c0 y x := fun x y => congrArg σ0 (c.symm x y)
        simp [f, hsym, hc0_uv, Sym2.eq_swap]
    rcases hcls a b hab with ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ <;>
    rcases hcls d e hde with ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩
    all_goals
      first
        | exact s1.trans s2.symm
        | (have hce := e1.symm.trans (hc0eq.trans e2)
           first
             | exact (hs1.1 hce).elim | exact (hs1.1 hce.symm).elim
             | exact (hs1.2.1 hce).elim | exact (hs1.2.1 hce.symm).elim
             | exact (hs1.2.2 hce).elim | exact (hs1.2.2 hce.symm).elim
             | exact (hs2.1 hce).elim | exact (hs2.1 hce.symm).elim
             | exact (hs2.2.1 hce).elim | exact (hs2.2.1 hce.symm).elim
             | exact (hs2.2.2 hce).elim | exact (hs2.2.2 hce.symm).elim
             | exact (hs3.1 hce).elim | exact (hs3.1 hce.symm).elim
             | exact (hs3.2.1 hce).elim | exact (hs3.2.1 hce.symm).elim
             | exact (hs3.2.2 hce).elim | exact (hs3.2.2 hce.symm).elim
             | exact (hd12.1 hce).elim | exact (hd12.1 hce.symm).elim
             | exact (hd12.2.1 hce).elim | exact (hd12.2.1 hce.symm).elim
             | exact (hd12.2.2.1 hce).elim | exact (hd12.2.2.1 hce.symm).elim
             | exact (hd12.2.2.2 hce).elim | exact (hd12.2.2.2 hce.symm).elim
             | exact (hd13.1 hce).elim | exact (hd13.1 hce.symm).elim
             | exact (hd13.2.1 hce).elim | exact (hd13.2.1 hce.symm).elim
             | exact (hd13.2.2.1 hce).elim | exact (hd13.2.2.1 hce.symm).elim
             | exact (hd13.2.2.2 hce).elim | exact (hd13.2.2.2 hce.symm).elim
             | exact (hd23.1 hce).elim | exact (hd23.1 hce.symm).elim
             | exact (hd23.2.1 hce).elim | exact (hd23.2.1 hce.symm).elim
             | exact (hd23.2.2.1 hce).elim | exact (hd23.2.2.1 hce.symm).elim
             | exact (hd23.2.2.2 hce).elim | exact (hd23.2.2.2 hce.symm).elim)
  -- Apply Mathlib/EndToEnd Tutte–Berge theorem!
  rcases EndToEnd.tutte_berge_of_no_large_matching (k := 2) H hno_match with ⟨S, comps, hdisj, hno_cross, htb⟩
  -- Helper turning a Fin 7 permutation π into a Fin 8 permutation σ with σ (c(u,v)) = 0
  have mk_σ : ∀ π : Equiv.Perm (Fin 7),
      let σ : Equiv.Perm (Fin 8) := liftPerm7To8 π * σ0
      σ (c.color u v) = 0 ∧
      ∀ (w : Fin n) (i j : Fin 7), c0 u w = colOf7 i → c0 v w = colOf7 j →
        σ (c.color u w) = colOf7 (π i) ∧ σ (c.color v w) = colOf7 (π j) := by
    intro π
    refine ⟨?_, fun w i j hi hj => ⟨?_, ?_⟩⟩
    · change liftPerm7To8 π (c0 u v) = 0
      rw [hc0_uv]; apply Fin.ext; simp [liftPerm7To8]
    · change liftPerm7To8 π (c0 u w) = colOf7 (π i)
      rw [hi]; apply Fin.ext; simp [liftPerm7To8, colOf7]
    · change liftPerm7To8 π (c0 v w) = colOf7 (π j)
      rw [hj]; apply Fin.ext; simp [liftPerm7To8, colOf7]
  -- Helper lifting any H.Adj edge conclusion to tbAllowed7
  have lift_ok : ∀ (τ : Fin 4) (π : Equiv.Perm (Fin 7)),
      (∀ i j : Fin 7, H.Adj i j → tbAllowed7 τ (colOf7 (π i)) (colOf7 (π j)) = true) →
      ∃ σ : Equiv.Perm (Fin 8), σ (c.color u v) = 0 ∧
        ∀ w : Fin n, w ≠ u → w ≠ v → tbAllowed7 τ (σ (c.color u w)) (σ (c.color v w)) = true := by
    intro τ π hok
    rcases mk_σ π with ⟨h0, hmap⟩
    refine ⟨liftPerm7To8 π * σ0, h0, fun w hwu hwv => ?_⟩
    by_cases h1 : c0 u w = 0
    · have : (liftPerm7To8 π * σ0) (c.color u w) = 0 := by
        change liftPerm7To8 π (c0 u w) = 0; rw [h1]; apply Fin.ext; simp [liftPerm7To8]
      simp [tbAllowed7, this]
    · by_cases h2 : c0 v w = 0
      · have : (liftPerm7To8 π * σ0) (c.color v w) = 0 := by
          change liftPerm7To8 π (c0 v w) = 0; rw [h2]; apply Fin.ext; simp [liftPerm7To8]
        simp [tbAllowed7, this]
      · by_cases h12 : c0 u w = c0 v w
        · have : (liftPerm7To8 π * σ0) (c.color u w) = (liftPerm7To8 π * σ0) (c.color v w) :=
            congrArg (liftPerm7To8 π) h12
          simp [tbAllowed7, this]
        · let i : Fin 7 := ⟨(c0 u w).val - 1, by have := (c0 u w).isLt; have : (c0 u w).val ≠ 0 := fun h => h1 (Fin.ext h); omega⟩
          let j : Fin 7 := ⟨(c0 v w).val - 1, by have := (c0 v w).isLt; have : (c0 v w).val ≠ 0 := fun h => h2 (Fin.ext h); omega⟩
          have hi : c0 u w = colOf7 i := Fin.ext (by
            have : (c0 u w).val ≠ 0 := fun h => h1 (Fin.ext h); dsimp only [colOf7, i]; omega)
          have hj : c0 v w = colOf7 j := Fin.ext (by
            have : (c0 v w).val ≠ 0 := fun h => h2 (Fin.ext h); dsimp only [colOf7, j]; omega)
          have hij : i ≠ j := fun h => h12 (by rw [hi, hj, h])
          have hadj : H.Adj i j := ⟨hij, w, hwu, hwv, Or.inl ⟨hi, hj⟩⟩
          rcases hmap w i j hi hj with ⟨m1, m2⟩
          rw [m1, m2]; exact hok i j hadj
  -- Case split on S.card ∈ {0, 1, 2}
  have hS_le : S.card ≤ 2 := by omega
  let bigComps := comps.filter (fun C => 2 ≤ C.card)
  have hbig_sum : ∑ C ∈ bigComps, C.card / 2 ≤ 2 - S.card := by
    have hsub := Finset.sum_le_sum_of_subset (f := fun C : Finset (Fin 7) => C.card / 2)
      (Finset.filter_subset (fun C => 2 ≤ C.card) comps)
    change ∑ C ∈ bigComps, C.card / 2 ≤ ∑ C ∈ comps, C.card / 2 at hsub
    omega
  have hbig_card_le : bigComps.card ≤ 2 - S.card := by
    calc bigComps.card = ∑ _C ∈ bigComps, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ C ∈ bigComps, C.card / 2 := Finset.sum_le_sum fun C hC => by have := (mem_filter.mp hC).2; omega
      _ ≤ 2 - S.card := hbig_sum
  have hno_cross_big : ∀ i j : Fin 7, i ∉ S → j ∉ S → H.Adj i j →
      ∃ C ∈ bigComps, i ∈ C ∧ j ∈ C := fun i j hiS hjS hadj => by
    rcases hno_cross i j hadj.1 hiS hjS hadj with ⟨C, hC, hiC, hjC⟩
    have hc2 : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨i, hiC, j, hjC, hadj.1⟩
    exact ⟨C, mem_filter.mpr ⟨hC, hc2⟩, hiC, hjC⟩
  by_cases hS2 : S.card = 2
  · rcases exists_perm_fin7_map_finset S (k := 2) (by omega) (by decide) with ⟨π, hπ⟩
    refine ⟨3, lift_ok 3 π fun i j hadj => ?_⟩
    have hhit : i ∈ S ∨ j ∈ S := by
      by_contra h; push Not at h
      rcases hno_cross_big i j h.1 h.2 hadj with ⟨C, hC, _, _⟩
      have hpos : 0 < bigComps.card := Finset.card_pos.mpr ⟨C, hC⟩; omega
    simp only [tbAllowed7, colOf7]
    rcases hhit with hi | hj
    · have hpi := hπ i hi; split_ifs <;> first | rfl | (simp only [decide_eq_true_eq]; omega)
    · have hpj := hπ j hj; split_ifs <;> first | rfl | (simp only [decide_eq_true_eq]; omega)
  · by_cases hS1 : S.card = 1
    · rcases Finset.card_eq_one.mp hS1 with ⟨s0, rfl⟩
      by_cases hb0 : bigComps.card = 0
      · rcases exists_perm_fin7_map_finset ({s0} : Finset (Fin 7)) (k := 1) (by simp) (by decide) with ⟨π, hπ⟩
        refine ⟨2, lift_ok 2 π fun i j hadj => ?_⟩
        have hhit : i = s0 ∨ j = s0 := by
          by_contra h; push Not at h
          rcases hno_cross_big i j (by simp [h.1]) (by simp [h.2]) hadj with ⟨C, hC, _, _⟩
          have := Finset.card_pos.mpr ⟨C, hC⟩; omega
        simp only [tbAllowed7, colOf7]
        rcases hhit with rfl | rfl
        · have hpi := hπ i (mem_singleton_self i); split_ifs <;> first | rfl | (simp only [decide_eq_true_eq]; omega)
        · have hpj := hπ j (mem_singleton_self j); split_ifs <;> first | rfl | (simp only [decide_eq_true_eq]; omega)
      · have hb1 : bigComps.card = 1 := by simp only [Finset.card_singleton] at hbig_card_le; omega
        rcases Finset.card_eq_one.mp hb1 with ⟨C0, hC0_eq⟩
        have hC0_div : C0.card / 2 ≤ 1 := by
          rw [hC0_eq, Finset.sum_singleton] at hbig_sum; simp only [Finset.card_singleton] at hbig_sum; omega
        have hC0_le3 : C0.card ≤ 3 := by omega
        by_cases hsC : s0 ∈ C0
        · rcases exists_perm_fin7_map_two {s0} (C0.erase s0) (by simp) (offA := 0) (kA := 1) (offB := 1) (kB := 3)
            (by simp) (le_trans Finset.card_erase_le hC0_le3) (by decide) (by decide) with ⟨π, hπA, hπB⟩
          refine ⟨2, lift_ok 2 π fun i j hadj => ?_⟩
          simp only [tbAllowed7, colOf7]
          by_cases hi : i = s0
          · subst hi; have hpi := hπA i (mem_singleton_self i); split_ifs <;> first | rfl | (simp only [decide_eq_true_eq]; omega)
          · by_cases hj : j = s0
            · subst hj; have hpj := hπA j (mem_singleton_self j); split_ifs <;> first | rfl | (simp only [decide_eq_true_eq]; omega)
            · rcases hno_cross_big i j (by simp [hi]) (by simp [hj]) hadj with ⟨C, hC, hiC, hjC⟩
              have hCeq : C = C0 := by rwa [hC0_eq, mem_singleton] at hC
              subst hCeq
              have h1 := hπB i (mem_erase.mpr ⟨hi, hiC⟩)
              have h2 := hπB j (mem_erase.mpr ⟨hj, hjC⟩)
              split_ifs <;> first | rfl | (simp only [decide_eq_true_eq]; omega)
        · rcases exists_perm_fin7_map_two {s0} C0 (by simp [hsC]) (offA := 0) (kA := 1) (offB := 1) (kB := 3)
            (by simp) hC0_le3 (by decide) (by decide) with ⟨π, hπA, hπB⟩
          refine ⟨2, lift_ok 2 π fun i j hadj => ?_⟩
          simp only [tbAllowed7, colOf7]
          by_cases hi : i = s0
          · subst hi; have hpi := hπA i (mem_singleton_self i); split_ifs <;> first | rfl | (simp only [decide_eq_true_eq]; omega)
          · by_cases hj : j = s0
            · subst hj; have hpj := hπA j (mem_singleton_self j); split_ifs <;> first | rfl | (simp only [decide_eq_true_eq]; omega)
            · rcases hno_cross_big i j (by simp [hi]) (by simp [hj]) hadj with ⟨C, hC, hiC, hjC⟩
              have hCeq : C = C0 := by rwa [hC0_eq, mem_singleton] at hC
              subst hCeq
              have h1 := hπB i hiC
              have h2 := hπB j hjC
              split_ifs <;> first | rfl | (simp only [decide_eq_true_eq]; omega)
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hS0
      by_cases hb0 : bigComps.card = 0
      · refine ⟨0, lift_ok 0 (Equiv.refl (Fin 7)) fun i j hadj => ?_⟩
        rcases hno_cross_big i j (by simp) (by simp) hadj with ⟨C, hC, _, _⟩
        have := Finset.card_pos.mpr ⟨C, hC⟩; omega
      · by_cases hb1 : bigComps.card = 1
        · rcases Finset.card_eq_one.mp hb1 with ⟨C0, hC0_eq⟩
          have hC0_div : C0.card / 2 ≤ 2 := by
            rw [hC0_eq, Finset.sum_singleton] at hbig_sum; simp only [Finset.card_empty] at hbig_sum; omega
          have hC0_le5 : C0.card ≤ 5 := by omega
          rcases exists_perm_fin7_map_finset C0 (k := 5) hC0_le5 (by decide) with ⟨π, hπ⟩
          refine ⟨0, lift_ok 0 π fun i j hadj => ?_⟩
          rcases hno_cross_big i j (by simp) (by simp) hadj with ⟨C, hC, hiC, hjC⟩
          have hCeq : C = C0 := by rwa [hC0_eq, mem_singleton] at hC
          subst hCeq
          have h1 := hπ i hiC; have h2 := hπ j hjC
          simp only [tbAllowed7, colOf7]; split_ifs <;> first | rfl | (simp only [decide_eq_true_eq]; omega)
        · have hb2 : bigComps.card = 2 := by simp only [Finset.card_empty] at hbig_card_le; omega
          rcases Finset.card_eq_two.mp hb2 with ⟨C1, C2, hC12, hC_eq⟩
          have h1m : C1 ∈ bigComps := hC_eq ▸ mem_insert_self C1 _
          have h2m : C2 ∈ bigComps := hC_eq ▸ mem_insert_of_mem (mem_singleton_self C2)
          have hC1_ge2 : 2 ≤ C1.card := (mem_filter.mp h1m).2
          have hC2_ge2 : 2 ≤ C2.card := (mem_filter.mp h2m).2
          have hsum12 : C1.card / 2 + C2.card / 2 ≤ 2 := by
            rw [hC_eq, Finset.sum_pair hC12] at hbig_sum; simp only [Finset.card_empty] at hbig_sum; omega
          have hC1_le3 : C1.card ≤ 3 := by omega
          have hC2_le3 : C2.card ≤ 3 := by omega
          have hC12_disj : Disjoint C1 C2 := hdisj (mem_filter.mp h1m).1 (mem_filter.mp h2m).1 hC12
          rcases exists_perm_fin7_map_two C1 C2 hC12_disj (offA := 0) (kA := 3) (offB := 3) (kB := 3)
            hC1_le3 hC2_le3 (by decide) (by decide) with ⟨π, hπ1, hπ2⟩
          refine ⟨1, lift_ok 1 π fun i j hadj => ?_⟩
          rcases hno_cross_big i j (by simp) (by simp) hadj with ⟨C, hC, hiC, hjC⟩
          have hor : C = C1 ∨ C = C2 := by rwa [hC_eq, mem_insert, mem_singleton] at hC
          simp only [tbAllowed7, colOf7]
          rcases hor with rfl | rfl
          · have h1 := hπ1 i hiC; have h2 := hπ1 j hjC; split_ifs <;> first | rfl | (simp only [decide_eq_true_eq]; omega)
          · have h1 := hπ2 i hiC; have h2 := hπ2 j hjC; split_ifs <;> first | rfl | (simp only [decide_eq_true_eq]; omega)

/-! ### Section 3: Canonical 5-Edge Keys & Pure-Quadratic TB Finite-Graph Bound -/

/-- Pack a 4-tuple of colors (normalized with spine color `0 ↦ 0`) into a unique index `0..21`,
matching `verify_b3_m8_exact.py`'s `key_to_idx` verbatim. -/
private def rgsKeyCode4 (x1 y1 x2 y2 : ℕ) : ℕ :=
  let (r0, n1) := if x1 == 0 then (0, 1) else (1, 2)
  let (r1, n2) := if y1 == 0 then (0, n1) else if y1 == x1 then (r0, n1) else (n1, n1 + 1)
  let (r2, n3) := if x2 == 0 then (0, n2) else if x2 == x1 then (r0, n2) else if x2 == y1 then (r1, n2) else (n2, n2 + 1)
  let r3 := if y2 == 0 then 0 else if y2 == x1 then r0 else if y2 == y1 then r1 else if y2 == x2 then r2 else n3
  ((r0 * 5 + r1) * 5 + r2) * 5 + r3

private def keyCodeToIdx : ℕ → ℕ
  | 0 => 0    -- (0,0,0,0)
  | 1 => 1    -- (0,0,0,1)
  | 6 => 2    -- (0,0,1,1)
  | 7 => 3    -- (0,0,1,2)
  | 26 => 4   -- (0,1,0,1)
  | 27 => 5   -- (0,1,0,2)
  | 30 => 6   -- (0,1,1,0)
  | 31 => 7   -- (0,1,1,1)
  | 32 => 8   -- (0,1,1,2)
  | 35 => 9   -- (0,1,2,0)
  | 36 => 10  -- (0,1,2,1)
  | 37 => 11  -- (0,1,2,2)
  | 38 => 12  -- (0,1,2,3)
  | 156 => 13 -- (1,1,1,1)
  | 157 => 14 -- (1,1,1,2)
  | 162 => 15 -- (1,1,2,2)
  | 163 => 16 -- (1,1,2,3)
  | 182 => 17 -- (1,2,1,2)
  | 183 => 18 -- (1,2,1,3)
  | 186 => 19 -- (1,2,2,1)
  | 188 => 20 -- (1,2,2,3)
  | _ => 21   -- (1,2,3,4) = 194

def canon5EdgeKeyCode (a1 b1 a2 b2 : ℕ) : ℕ :=
  min (rgsKeyCode4 a1 b1 a2 b2)
    (min (rgsKeyCode4 a2 b2 a1 b1)
      (min (rgsKeyCode4 b1 a1 b2 a2) (rgsKeyCode4 b2 a2 b1 a1)))

def canon5EdgeKeyIdx (a1 b1 a2 b2 : ℕ) : ℕ :=
  keyCodeToIdx (canon5EdgeKeyCode a1 b1 a2 b2)

private lemma rgsKeyCode4_map_inj {f : ℕ → ℕ} (hf : Function.Injective f) (hf0 : f 0 = 0)
    (x1 y1 x2 y2 : ℕ) :
    rgsKeyCode4 (f x1) (f y1) (f x2) (f y2) = rgsKeyCode4 x1 y1 x2 y2 := by
  have h0 : ∀ a, (f a == 0) = (a == 0) := fun a =>
    Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, beq_iff_eq]; exact ⟨fun h => hf (h.trans hf0.symm), fun h => by rw [h, hf0]⟩)
  have heq : ∀ a b, (f a == f b) = (a == b) := fun a b =>
    Bool.eq_iff_iff.mpr (by simp [hf.eq_iff])
  simp only [rgsKeyCode4, h0, heq]

lemma canon5EdgeKeyIdx_perm_fix0 {σ : Equiv.Perm (Fin 8)} (h0 : σ 0 = 0)
    (a1 b1 a2 b2 : Fin 8) :
    canon5EdgeKeyIdx (σ a1).val (σ b1).val (σ a2).val (σ b2).val =
    canon5EdgeKeyIdx a1.val b1.val a2.val b2.val := by
  let f : ℕ → ℕ := permFun σ
  have hf : Function.Injective f := permFun_injective σ
  have hf0 : f 0 = 0 := by simp [f, permFun, h0]
  have hval : ∀ x : Fin 8, (σ x).val = f x.val := fun x => by simp [f, permFun, x.isLt]
  unfold canon5EdgeKeyIdx canon5EdgeKeyCode
  simp only [hval, rgsKeyCode4_map_inj hf hf0]

/-- All exactly `120` vertex permutations of `Fin 5` (no duplicated transpositions). -/
def allVPerms120 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  let all5 : List (Fin 5) := [0, 1, 2, 3, 4]
  all5.flatMap fun a =>
    all5.flatMap fun b => if b == a then [] else
    all5.flatMap fun c => if c == a || c == b then [] else
    all5.flatMap fun d => if d == a || d == b || d == c then [] else
    all5.flatMap fun e => if e == a || e == b || e == c || e == d then [] else
    [(a, b, c, d, e)]

private lemma allVPerms120_nodup : allVPerms120.Nodup := by decide +kernel

private lemma allVPerms120_nodup_each :
    allVPerms120.all (fun vp =>
      vp.1 != vp.2.1 && vp.1 != vp.2.2.1 && vp.1 != vp.2.2.2.1 && vp.1 != vp.2.2.2.2 &&
      vp.2.1 != vp.2.2.1 && vp.2.1 != vp.2.2.2.1 && vp.2.1 != vp.2.2.2.2 &&
      vp.2.2.1 != vp.2.2.2.1 && vp.2.2.1 != vp.2.2.2.2 && vp.2.2.2.1 != vp.2.2.2.2) = true := by
  decide +kernel

private lemma mem_allVPerms120_iff (v0 v1 v2 v3 v4 : Fin 5) :
    (v0, v1, v2, v3, v4) ∈ allVPerms120 ↔
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧
      v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
  constructor
  · intro hm
    have h := List.all_eq_true.mp allVPerms120_nodup_each (v0, v1, v2, v3, v4) hm
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · rintro ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
    have hall5 : ∀ x : Fin 5, x ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := fun x => by fin_cases x <;> simp
    unfold allVPerms120
    rw [List.mem_flatMap]; refine ⟨v0, hall5 v0, ?_⟩
    rw [List.mem_flatMap]; refine ⟨v1, hall5 v1, ?_⟩
    rw [if_neg (by simp [Ne.symm h01])]
    rw [List.mem_flatMap]; refine ⟨v2, hall5 v2, ?_⟩
    rw [if_neg (by simp [Ne.symm h02, Ne.symm h12])]
    rw [List.mem_flatMap]; refine ⟨v3, hall5 v3, ?_⟩
    rw [if_neg (by simp [Ne.symm h03, Ne.symm h13, Ne.symm h23])]
    rw [List.mem_flatMap]; refine ⟨v4, hall5 v4, ?_⟩
    rw [if_neg (by simp [Ne.symm h04, Ne.symm h14, Ne.symm h24, Ne.symm h34])]
    simp

/-- Sum of `lamArr[canon5EdgeKeyIdx ...]` over all `120` ordered vertex permutations of `p : Pat5`. -/
def lamSum120 (lamArr : Array ℤ) (p : Pat5) : ℤ :=
  (allVPerms120.map fun (v0, v1, v2, v3, _v4) =>
    let c01 := p.edge v0 v1
    let rm (x : ℕ) : ℕ := swapNat 0 c01 x
    lamArr[canon5EdgeKeyIdx (rm (p.edge v0 v2)) (rm (p.edge v1 v2)) (rm (p.edge v0 v3)) (rm (p.edge v1 v3))]!).sum

private lemma lamSum120_eq_sum_perms (lamArr : Array ℤ) (p : Pat5) :
    lamSum120 lamArr p =
    ∑ π : Equiv.Perm (Fin 5),
      let q := permPat5 π p
      let rm (x : ℕ) : ℕ := swapNat 0 q.e0 x
      lamArr[canon5EdgeKeyIdx (rm q.e1) (rm q.e4) (rm q.e2) (rm q.e5)]! := by
  have hbi : ∑ π : Equiv.Perm (Fin 5),
      (let q := permPat5 π p
       let rm (x : ℕ) : ℕ := swapNat 0 q.e0 x
       lamArr[canon5EdgeKeyIdx (rm q.e1) (rm q.e4) (rm q.e2) (rm q.e5)]!) =
      (allVPerms120.map fun (v0, v1, v2, v3, _v4) =>
        let c01 := p.edge v0 v1
        let rm (x : ℕ) : ℕ := swapNat 0 c01 x
        lamArr[canon5EdgeKeyIdx (rm (p.edge v0 v2)) (rm (p.edge v1 v2)) (rm (p.edge v0 v3)) (rm (p.edge v1 v3))]!).sum := by
    rw [← List.sum_toFinset _ allVPerms120_nodup]
    refine Finset.sum_nbij (fun π : Equiv.Perm (Fin 5) => (π 0, π 1, π 2, π 3, π 4)) ?_ ?_ ?_ ?_
    · intro π _
      rw [List.mem_toFinset]
      exact (mem_allVPerms120_iff _ _ _ _ _).mpr ⟨π.injective.ne (by decide), π.injective.ne (by decide),
        π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide),
        π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide),
        π.injective.ne (by decide), π.injective.ne (by decide)⟩
    · intro p1 _ p2 _ h
      rcases Prod.mk.inj h with ⟨h0, h⟩; rcases Prod.mk.inj h with ⟨h1, h⟩
      rcases Prod.mk.inj h with ⟨h2, h⟩; rcases Prod.mk.inj h with ⟨h3, h4⟩
      ext i; fin_cases i
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val h1
      · exact congrArg Fin.val h2
      · exact congrArg Fin.val h3
      · exact congrArg Fin.val h4
    · rintro ⟨v0, v1, v2, v3, v4⟩ hmem
      rw [Finset.mem_coe, List.mem_toFinset, mem_allVPerms120_iff] at hmem
      rcases hmem with ⟨n01, n02, n03, n04, n12, n13, n14, n23, n24, n34⟩
      let fn : Fin 5 → Fin 5 | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
      have hinj : Function.Injective fn := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp only [fn] at hij
        all_goals first | rfl | exact (n01 hij).elim | exact (n01 hij.symm).elim |
          exact (n02 hij).elim | exact (n02 hij.symm).elim | exact (n03 hij).elim | exact (n03 hij.symm).elim |
          exact (n04 hij).elim | exact (n04 hij.symm).elim | exact (n12 hij).elim | exact (n12 hij.symm).elim |
          exact (n13 hij).elim | exact (n13 hij.symm).elim | exact (n14 hij).elim | exact (n14 hij.symm).elim |
          exact (n23 hij).elim | exact (n23 hij.symm).elim | exact (n24 hij).elim | exact (n24 hij.symm).elim |
          exact (n34 hij).elim | exact (n34 hij.symm).elim
      refine ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hinj), Finset.mem_coe.mpr (mem_univ _), rfl⟩
    · intro π _; rfl
  exact hbi.symm

lemma lamSum120_perm (lamArr : Array ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    lamSum120 lamArr (permPat5 τ p) = lamSum120 lamArr p := by
  rw [lamSum120_eq_sum_perms, lamSum120_eq_sum_perms]
  have hrew : ∀ π : Equiv.Perm (Fin 5),
      permPat5 π (permPat5 τ p) = permPat5 (τ * π) p := fun π => permPat5_mul τ π p
  simp_rw [hrew]
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    (fun π =>
      let q := permPat5 π p
      let rm (x : ℕ) : ℕ := swapNat 0 q.e0 x
      lamArr[canon5EdgeKeyIdx (rm q.e1) (rm q.e4) (rm q.e2) (rm q.e5)]!)

private lemma swapNat_invol (a b z : ℕ) : swapNat a b (swapNat a b z) = z := by
  by_cases h1 : z = a
  · by_cases h2 : a = b
    · simp [swapNat, h1, h2]
    · simp [swapNat, h1, Ne.symm h2]
  · by_cases h2 : z = b
    · simp [swapNat, h2]
    · simp [swapNat, h1, h2]

private lemma swapNat_inj (a b : ℕ) : Function.Injective (swapNat a b) := fun x y h => by
  have := congrArg (swapNat a b) h
  rwa [swapNat_invol, swapNat_invol] at this

lemma lamSum120_recolor (lamArr : Array ℤ) (σ : Equiv.Perm (Fin 8)) (p : Pat5) (_hp : p.Valid 8) :
    lamSum120 lamArr (p.map (permFun σ)) = lamSum120 lamArr p := by
  rw [lamSum120_eq_sum_perms, lamSum120_eq_sum_perms]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [permPat5_map]
  set q := permPat5 π p
  have hf_inj : Function.Injective (fun x => swapNat 0 (permFun σ q.e0) (permFun σ x)) :=
    (swapNat_inj 0 _).comp (permFun_injective σ)
  have hg_inj : Function.Injective (fun x => swapNat 0 q.e0 x) := swapNat_inj 0 _
  let φ : ℕ → ℕ := fun y => swapNat 0 (permFun σ q.e0) (permFun σ (swapNat 0 q.e0 y))
  have hφ_inj : Function.Injective φ := hf_inj.comp hg_inj
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]
    have : swapNat 0 q.e0 0 = q.e0 := by unfold swapNat; simp
    rw [this]; unfold swapNat; simp
  have hφ_app : ∀ x, φ (swapNat 0 q.e0 x) = swapNat 0 (permFun σ q.e0) (permFun σ x) := fun x => by
    dsimp only [φ]; rw [swapNat_invol]
  change lamArr[canon5EdgeKeyIdx (swapNat 0 (permFun σ q.e0) (permFun σ q.e1))
      (swapNat 0 (permFun σ q.e0) (permFun σ q.e4))
      (swapNat 0 (permFun σ q.e0) (permFun σ q.e2))
      (swapNat 0 (permFun σ q.e0) (permFun σ q.e5))]! = _
  rw [← hφ_app q.e1, ← hφ_app q.e4, ← hφ_app q.e2, ← hφ_app q.e5]
  unfold canon5EdgeKeyIdx canon5EdgeKeyCode
  simp only [rgsKeyCode4_map_inj hφ_inj hφ0]

def checkTBTemplateHeader (τ : Fin 4) (lamArr alpha beta ws u0s : Array ℤ)
    (ues : Array (Array ℤ)) (dTb : ℤ) : Bool :=
  let sumA : ℤ := (List.finRange 8).foldl (fun acc a => acc + alpha[a.val]!) 0
  let sumB : ℤ := (List.finRange 8).foldl (fun acc b => acc + beta[b.val]!) 0
  (lamArr.size == 22) &&
  (alpha.size == 8) && (beta.size == 8) &&
  (sumA == 0) && (sumB == 0) &&
  (ws.size == u0s.size) && (ws.size == ues.size) &&
  ((List.range ws.size).all fun k => decide (0 ≤ ws[k]!) && (ues[k]!.size == 64)) &&
  ((List.finRange 8).all fun a =>
    (List.finRange 8).all fun b =>
      if !tbAllowed7 τ a b then true
      else
        let diag := (List.range ws.size).foldl (fun acc k =>
          let z := u0s[k]! + (ues[k]!)[a.val * 8 + b.val]!
          acc + ws[k]! * z * z) 0
        decide (diag ≤ dTb))

def checkTBTemplateRow (τ : Fin 4) (lamArr alpha beta ws u0s : Array ℤ)
    (ues : Array (Array ℤ)) (a1 : Fin 8) : Bool :=
  (List.finRange 8).all fun b1 =>
    if !tbAllowed7 τ a1 b1 then true
    else
      (List.finRange 8).all fun a2 =>
        (List.finRange 8).all fun b2 =>
          if !tbAllowed7 τ a2 b2 then true
          else
            let qv := (List.range ws.size).foldl (fun acc k =>
              let z1 := u0s[k]! + (ues[k]!)[a1.val * 8 + b1.val]!
              let z2 := u0s[k]! + (ues[k]!)[a2.val * 8 + b2.val]!
              acc + ws[k]! * z1 * z2) 0
            let lhs := lamArr[canon5EdgeKeyIdx a1.val b1.val a2.val b2.val]! +
              alpha[a1.val]! + alpha[a2.val]! + beta[b1.val]! + beta[b2.val]! + qv
            decide (lhs ≤ 0)

/-- Pure-boolean certificate check for a single `TB(7v, ν ≤ 2)` template `τ : Fin 4`. -/
def checkTBTemplate (τ : Fin 4) (lamArr alpha beta ws u0s : Array ℤ) (ues : Array (Array ℤ)) (dTb : ℤ) : Bool :=
  checkTBTemplateHeader τ lamArr alpha beta ws u0s ues dTb &&
  ((List.finRange 8).all fun a1 => checkTBTemplateRow τ lamArr alpha beta ws u0s ues a1)

lemma checkTBTemplate_of_rows {τ : Fin 4} {lamArr alpha beta ws u0s : Array ℤ}
    {ues : Array (Array ℤ)} {dTb : ℤ}
    (hh : checkTBTemplateHeader τ lamArr alpha beta ws u0s ues dTb = true)
    (hrows : ∀ a1 : Fin 8, checkTBTemplateRow τ lamArr alpha beta ws u0s ues a1 = true) :
    checkTBTemplate τ lamArr alpha beta ws u0s ues dTb = true := by
  unfold checkTBTemplate
  rw [Bool.and_eq_true]
  exact ⟨hh, List.all_eq_true.mpr fun a1 _ => hrows a1⟩

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

private lemma foldl_fin8_eq_sum (f : Fin 8 → ℤ) :
    (List.finRange 8).foldl (fun acc x => acc + f x) 0 = ∑ x : Fin 8, f x := by
  rw [foldl_add_eq_sum, zero_add]
  rw [← List.sum_toFinset _ (List.nodup_finRange 8)]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x; simp

private lemma foldl_range_eq_sum (m : ℕ) (f : ℕ → ℤ) :
    (List.range m).foldl (fun acc k => acc + f k) 0 = ∑ k ∈ Finset.range m, f k := by
  rw [foldl_add_eq_sum, zero_add]
  rw [← List.sum_toFinset _ List.nodup_range]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext k; simp

private lemma checkTBTemplate_sound {τ : Fin 4} {lamArr alpha beta ws u0s : Array ℤ}
    {ues : Array (Array ℤ)} {dTb : ℤ}
    (h : checkTBTemplate τ lamArr alpha beta ws u0s ues dTb = true) :
    (∑ a : Fin 8, alpha[a.val]! = 0) ∧
    (∑ b : Fin 8, beta[b.val]! = 0) ∧
    (∀ k, k < ws.size → 0 ≤ ws[k]!) ∧
    (∀ a b : Fin 8, tbAllowed7 τ a b = true →
      ∑ k ∈ Finset.range ws.size,
        ws[k]! * (u0s[k]! + (ues[k]!)[a.val * 8 + b.val]!) ^ 2 ≤ dTb) ∧
    (∀ a1 b1 a2 b2 : Fin 8, tbAllowed7 τ a1 b1 = true → tbAllowed7 τ a2 b2 = true →
      lamArr[canon5EdgeKeyIdx a1.val b1.val a2.val b2.val]! +
        alpha[a1.val]! + alpha[a2.val]! + beta[b1.val]! + beta[b2.val]! +
        ∑ k ∈ Finset.range ws.size,
          ws[k]! * (u0s[k]! + (ues[k]!)[a1.val * 8 + b1.val]!) *
                   (u0s[k]! + (ues[k]!)[a2.val * 8 + b2.val]!) ≤ 0) := by
  unfold checkTBTemplate checkTBTemplateHeader checkTBTemplateRow at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hsumA⟩, hsumB⟩, _⟩, _⟩, hws⟩, hdiag⟩, hpair⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← foldl_fin8_eq_sum]; exact hsumA
  · rw [← foldl_fin8_eq_sum]; exact hsumB
  · intro k hk
    have := List.all_eq_true.mp hws k (List.mem_range.mpr hk)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  · intro a b hab
    have h1 := List.all_eq_true.mp hdiag a (List.mem_finRange a)
    have h2 := List.all_eq_true.mp h1 b (List.mem_finRange b)
    simp only [hab, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
    rw [foldl_range_eq_sum] at h2
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => by ring)) h2
  · intro a1 b1 a2 b2 h1 h2
    have p1 := List.all_eq_true.mp hpair a1 (List.mem_finRange a1)
    have p2 := List.all_eq_true.mp p1 b1 (List.mem_finRange b1)
    simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at p2
    have p3 := List.all_eq_true.mp p2 a2 (List.mem_finRange a2)
    have p4 := List.all_eq_true.mp p3 b2 (List.mem_finRange b2)
    simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at p4
    rw [foldl_range_eq_sum] at p4
    exact p4

/-- Exact finite-graph Tutte–Berge upper bound on `∑_{u ∈ U5 n} lamSum120 lamArr (extractPat5 c u)`. -/
theorem sum_U5_lamSum120_le {n t : ℕ} (c : BalancedColoring n 8 t) (hn : n = 8 * t + 1)
    (hn5 : 5 ≤ n) (hno : ¬ HasRainbow c (EndToEnd.graphBook 3))
    (lamArr : Array ℤ)
    (alphas betas wts u0s : Fin 4 → Array ℤ)
    (ues : Fin 4 → Array (Array ℤ))
    (dTbs : Fin 4 → ℤ)
    (hchk : ∀ τ : Fin 4, checkTBTemplate τ lamArr (alphas τ) (betas τ) (wts τ) (u0s τ) (ues τ) (dTbs τ) = true)
    (M_tb : ℤ) (_hM_nn : 0 ≤ M_tb)
    (hM_ge : ∀ τ : Fin 4, max (0 : ℤ) (2 * ((alphas τ)[0]! + (betas τ)[0]!)) + dTbs τ ≤ M_tb) :
    ((n - 3 : ℕ) : ℤ) * ∑ u ∈ U5 n, lamSum120 lamArr (extractPat5 c u) ≤
    120 * M_tb * ((U5 n).card : ℤ) := by
  -- Step 1: Double-count ∑_{u ∈ U5} lamSum120 = 120 * (n - 4) * ∑_{(u,v) ∈ U2} ∑_{w1≠w2} lam[key(u,v,w1,w2)]
  let U2 := (Finset.univ : Finset (Fin n)).offDiag
  let rem2 (u v : Fin n) : Finset (Fin n) := (Finset.univ.erase u).erase v
  let keyPair (u v w1 w2 : Fin n) : ℤ :=
    let rm (x : ℕ) : ℕ := swapNat 0 (c.color u v).val x
    lamArr[canon5EdgeKeyIdx (rm (c.color u w1).val) (rm (c.color v w1).val)
                            (rm (c.color u w2).val) (rm (c.color v w2).val)]!
  have hdc : ∑ u ∈ U5 n, lamSum120 lamArr (extractPat5 c u) =
      120 * ((n - 4 : ℕ) : ℤ) * ∑ uv ∈ U2, ∑ ww ∈ (rem2 uv.1 uv.2).offDiag, keyPair uv.1 uv.2 ww.1 ww.2 := by
    have hperm : ∑ u ∈ U5 n, lamSum120 lamArr (extractPat5 c u) =
        120 * ∑ u ∈ U5 n, keyPair (u 0) (u 1) (u 2) (u 3) := by
      simp_rw [lamSum120_eq_sum_perms]
      rw [Finset.sum_comm]
      have hconst : ∀ π : Equiv.Perm (Fin 5),
          ∑ u ∈ U5 n, (let q := permPat5 π (extractPat5 c u)
            let rm (x : ℕ) : ℕ := swapNat 0 q.e0 x
            lamArr[canon5EdgeKeyIdx (rm q.e1) (rm q.e4) (rm q.e2) (rm q.e5)]!) =
          ∑ u ∈ U5 n, keyPair (u 0) (u 1) (u 2) (u 3) := by
        intro π
        rw [← sum_U5_comp π (fun u => keyPair (u 0) (u 1) (u 2) (u 3))]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← extractPat5_comp]
        dsimp only [keyPair, extractPat5, permPat5, Pat5.edge]
      rw [Finset.sum_congr rfl (fun π _ => hconst π), Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 5))).card = 120 := by
        rw [Finset.card_univ, Fintype.card_perm]; decide
      rw [hcard]; norm_num
    rw [hperm, mul_assoc]
    congr 1
    -- Split U5 n into (u0, u1) ∈ U2, (u2, u3) ∈ (rem2 u0 u1).offDiag, u4 ∈ (rem2 u0 u1 \ {u2, u3})
    have hsplit : ∑ u ∈ U5 n, keyPair (u 0) (u 1) (u 2) (u 3) =
        ∑ uv ∈ U2, ∑ ww ∈ (rem2 uv.1 uv.2).offDiag,
          ∑ _z ∈ ((rem2 uv.1 uv.2).erase ww.1).erase ww.2, keyPair uv.1 uv.2 ww.1 ww.2 := by
      symm
      calc ∑ uv ∈ U2, ∑ ww ∈ (rem2 uv.1 uv.2).offDiag,
            ∑ _z ∈ ((rem2 uv.1 uv.2).erase ww.1).erase ww.2, keyPair uv.1 uv.2 ww.1 ww.2
          = ∑ uv ∈ U2, ∑ q ∈ (rem2 uv.1 uv.2).offDiag.sigma (fun ww =>
              ((rem2 uv.1 uv.2).erase ww.1).erase ww.2), keyPair uv.1 uv.2 q.1.1 q.1.2 := by
              refine Finset.sum_congr rfl fun uv _ => Finset.sum_sigma' _ _ _
        _ = ∑ p ∈ U2.sigma (fun uv => (rem2 uv.1 uv.2).offDiag.sigma (fun ww =>
              ((rem2 uv.1 uv.2).erase ww.1).erase ww.2)), keyPair p.1.1 p.1.2 p.2.1.1 p.2.1.2 :=
              Finset.sum_sigma' _ _ _
        _ = ∑ u ∈ U5 n, keyPair (u 0) (u 1) (u 2) (u 3) := by
            refine Finset.sum_nbij (fun ⟨uv, ⟨ww, z⟩⟩ => fun i : Fin 5 =>
                match i with | 0 => uv.1 | 1 => uv.2 | 2 => ww.1 | 3 => ww.2 | 4 => z) ?_ ?_ ?_ ?_
            · rintro ⟨⟨v0, v1⟩, ⟨⟨v2, v3⟩, v4⟩⟩ hp
              simp only [Finset.mem_sigma, U2, Finset.mem_offDiag, rem2, mem_erase, mem_univ, true_and, and_true] at hp
              rcases hp with ⟨h01, ⟨⟨h21, h20⟩, ⟨h31, h30⟩, h23⟩, h43, h42, h41, h40⟩
              rw [U5, mem_filter]
              refine ⟨mem_univ _, fun i j hij => ?_⟩
              fin_cases i <;> fin_cases j <;> simp only at hij
              all_goals first | rfl | exact (h01 hij).elim | exact (h01 hij.symm).elim |
                exact (h20 hij.symm).elim | exact (h20 hij).elim |
                exact (h30 hij.symm).elim | exact (h30 hij).elim |
                exact (h40 hij.symm).elim | exact (h40 hij).elim |
                exact (h21 hij.symm).elim | exact (h21 hij).elim |
                exact (h31 hij.symm).elim | exact (h31 hij).elim |
                exact (h41 hij.symm).elim | exact (h41 hij).elim |
                exact (h23 hij).elim | exact (h23 hij.symm).elim |
                exact (h42 hij.symm).elim | exact (h42 hij).elim |
                exact (h43 hij.symm).elim | exact (h43 hij).elim
            · rintro ⟨⟨a0, a1⟩, ⟨⟨a2, a3⟩, a4⟩⟩ _ ⟨⟨b0, b1⟩, ⟨⟨b2, b3⟩, b4⟩⟩ _ h
              have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
              have h3 := congrFun h 3; have h4 := congrFun h 4
              subst h0 h1 h2 h3 h4; rfl
            · intro u hu
              rw [Finset.mem_coe, U5, mem_filter] at hu
              refine ⟨⟨(u 0, u 1), ⟨(u 2, u 3), u 4⟩⟩, Finset.mem_coe.mpr ?_, ?_⟩
              · simp only [Finset.mem_sigma, U2, Finset.mem_offDiag, rem2, mem_erase, mem_univ, true_and, and_true]
                exact ⟨hu.2.ne (by decide),
                  ⟨⟨hu.2.ne (by decide), hu.2.ne (by decide)⟩, ⟨hu.2.ne (by decide), hu.2.ne (by decide)⟩, hu.2.ne (by decide)⟩,
                  hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide)⟩
              · funext i; fin_cases i <;> rfl
            · intro _ _; rfl
    rw [hsplit]
    have hrem_card : ∀ uv ∈ U2, ∀ ww ∈ (rem2 uv.1 uv.2).offDiag,
        (((rem2 uv.1 uv.2).erase ww.1).erase ww.2).card = n - 4 := by
      intro ⟨v0, v1⟩ huv ⟨v2, v3⟩ hww
      have h01 : v0 ≠ v1 := (Finset.mem_offDiag.mp huv).2.2
      rcases Finset.mem_offDiag.mp hww with ⟨h2, h3, h23⟩
      have hR : (rem2 v0 v1).card = n - 2 := by
        dsimp only [rem2]
        rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨h01.symm, mem_univ _⟩),
            Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
      rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨h23.symm, h3⟩), Finset.card_erase_of_mem h2, hR]; omega
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun uv huv => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ww hww => ?_
    rw [Finset.sum_const, hrem_card uv huv ww hww, nsmul_eq_mul]
  -- Step 2: For every (u, v) ∈ U2, bound (n - 3) * ∑_{w1≠w2} keyPair ≤ (n - 2)*(n - 3) * M_tb!
  have hpair_ub : ∀ uv ∈ U2,
      ∑ ww ∈ (rem2 uv.1 uv.2).offDiag, keyPair uv.1 uv.2 ww.1 ww.2 ≤
      ((n - 2 : ℕ) : ℤ) * M_tb := by
    intro ⟨u, v⟩ huv
    have hne : u ≠ v := (Finset.mem_offDiag.mp huv).2.2
    rcases exists_tbTemplate7_of_no_B3 c hno hne with ⟨τ, σ, hσ0, hall⟩
    rcases checkTBTemplate_sound (hchk τ) with ⟨hsumA, hsumB, hws_nn, hdiag, hpair⟩
    let R := rem2 u v
    have hR_card : R.card = n - 2 := by
      dsimp only [R, rem2]
      rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ _⟩),
          Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    have hw_mem : ∀ w ∈ R, w ≠ u ∧ w ≠ v := fun w hw => by
      have h1 := mem_erase.mp hw; have h2 := mem_erase.mp h1.2; exact ⟨h2.1, h1.1⟩
    -- Rewrite keyPair using σ (since σ (c(u,v)) = 0!)
    let aFn (w : Fin n) : Fin 8 := σ (c.color u w)
    let bFn (w : Fin n) : Fin 8 := σ (c.color v w)
    have hkp_eq : ∀ w1 w2 : Fin n,
        keyPair u v w1 w2 = lamArr[canon5EdgeKeyIdx (aFn w1).val (bFn w1).val (aFn w2).val (bFn w2).val]! := by
      intro w1 w2
      dsimp only [keyPair, aFn, bFn]
      let τp : Equiv.Perm (Fin 8) := σ * Equiv.swap 0 (c.color u v)
      have hτ0 : τp 0 = 0 := by simp [τp, hσ0]
      have hval : ∀ x : Fin 8, swapNat 0 (c.color u v).val x.val = (Equiv.swap 0 (c.color u v) x).val :=
        fun x => (swap_val_eq_swapNat 0 (c.color u v) x).symm
      rw [hval, hval, hval, hval]
      have hmap := canon5EdgeKeyIdx_perm_fix0 hτ0
        (Equiv.swap 0 (c.color u v) (c.color u w1))
        (Equiv.swap 0 (c.color u v) (c.color v w1))
        (Equiv.swap 0 (c.color u v) (c.color u w2))
        (Equiv.swap 0 (c.color u v) (c.color v w2))
      have hsimpl : ∀ x : Fin 8, τp (Equiv.swap 0 (c.color u v) x) = σ x := fun x => by
        simp [τp]
      simp only [hsimpl] at hmap
      rw [hmap]
    -- Apply pointwise (I2) on every (w1, w2) ∈ R.offDiag
    have hsum_le : ∑ ww ∈ R.offDiag, keyPair u v ww.1 ww.2 ≤
        -(∑ ww ∈ R.offDiag, ((alphas τ)[(aFn ww.1).val]! + (alphas τ)[(aFn ww.2).val]! +
                             (betas τ)[(bFn ww.1).val]! + (betas τ)[(bFn ww.2).val]!)) -
        (∑ ww ∈ R.offDiag, ∑ k ∈ Finset.range (wts τ).size,
          (wts τ)[k]! * ((u0s τ)[k]! + ((ues τ)[k]!)[(aFn ww.1).val * 8 + (bFn ww.1).val]!) *
                        ((u0s τ)[k]! + ((ues τ)[k]!)[(aFn ww.2).val * 8 + (bFn ww.2).val]!)) := by
      have hpt : ∀ ww ∈ R.offDiag, keyPair u v ww.1 ww.2 ≤
          -((alphas τ)[(aFn ww.1).val]! + (alphas τ)[(aFn ww.2).val]! +
            (betas τ)[(bFn ww.1).val]! + (betas τ)[(bFn ww.2).val]!) -
          (∑ k ∈ Finset.range (wts τ).size,
            (wts τ)[k]! * ((u0s τ)[k]! + ((ues τ)[k]!)[(aFn ww.1).val * 8 + (bFn ww.1).val]!) *
                          ((u0s τ)[k]! + ((ues τ)[k]!)[(aFn ww.2).val * 8 + (bFn ww.2).val]!)) := by
        intro ⟨w1, w2⟩ hww
        rcases Finset.mem_offDiag.mp hww with ⟨h1, h2, _⟩
        have hok1 := hall w1 (hw_mem w1 h1).1 (hw_mem w1 h1).2
        have hok2 := hall w2 (hw_mem w2 h2).1 (hw_mem w2 h2).2
        have hle := hpair (aFn w1) (bFn w1) (aFn w2) (bFn w2) hok1 hok2
        rw [hkp_eq w1 w2]; linarith
      calc ∑ ww ∈ R.offDiag, keyPair u v ww.1 ww.2
          ≤ ∑ ww ∈ R.offDiag, (-((alphas τ)[(aFn ww.1).val]! + (alphas τ)[(aFn ww.2).val]! +
              (betas τ)[(bFn ww.1).val]! + (betas τ)[(bFn ww.2).val]!) -
              ∑ k ∈ Finset.range (wts τ).size,
                (wts τ)[k]! * ((u0s τ)[k]! + ((ues τ)[k]!)[(aFn ww.1).val * 8 + (bFn ww.1).val]!) *
                              ((u0s τ)[k]! + ((ues τ)[k]!)[(aFn ww.2).val * 8 + (bFn ww.2).val]!)) :=
            Finset.sum_le_sum hpt
        _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    -- Exact balanced sum of alpha and beta over R
    have hsum_R_ab : ∀ (arr : Array ℤ) (z : Fin n) (z_other : Fin n),
        z ≠ z_other → R = (Finset.univ.erase z).erase z_other →
        (∑ a : Fin 8, arr[a.val]! = 0) →
        ∑ w ∈ R, arr[(σ (c.color z w)).val]! = -arr[(σ (c.color z z_other)).val]! := by
      intro arr z z_other hzz hReq hsum0
      have htot : ∑ w ∈ Finset.univ.erase z, arr[(σ (c.color z w)).val]! = (t : ℤ) * ∑ a : Fin 8, arr[a.val]! := by
        have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.erase z) (t := (Finset.univ : Finset (Fin 8)))
          (g := fun w => σ (c.color z w)) (f := fun w => arr[(σ (c.color z w)).val]!) (fun _ _ => mem_univ _)
        rw [← hfib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hcon : ∑ w ∈ (Finset.univ.erase z).filter (fun w => σ (c.color z w) = a),
            arr[(σ (c.color z w)).val]! =
            ∑ _w ∈ (Finset.univ.erase z).filter (fun w => σ (c.color z w) = a), arr[a.val]! :=
          Finset.sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]
        rw [hcon, Finset.sum_const, nsmul_eq_mul]
        have hcard_a : ((Finset.univ.erase z).filter (fun w => σ (c.color z w) = a)).card = t := by
          have : (Finset.univ.erase z).filter (fun w => σ (c.color z w) = a) =
              Finset.univ.filter (fun w => w ≠ z ∧ c.color z w = σ.symm a) := by
            ext w; simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← h2, Equiv.symm_apply_apply]⟩,
                   fun ⟨h1, h2⟩ => ⟨h1, by rw [h2, Equiv.apply_symm_apply]⟩⟩
          rw [this]; exact c.deg_eq z (σ.symm a)
        rw [hcard_a]
      rw [hsum0, mul_zero] at htot
      have hsplit_z : ∑ w ∈ Finset.univ.erase z, arr[(σ (c.color z w)).val]! =
          arr[(σ (c.color z z_other)).val]! + ∑ w ∈ R, arr[(σ (c.color z w)).val]! := by
        rw [hReq, ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hzz.symm, mem_univ _⟩)]
      linarith
    have hbal_R_a : ∑ w ∈ R, (alphas τ)[(aFn w).val]! = -(alphas τ)[0]! := by
      have := hsum_R_ab (alphas τ) u v hne rfl hsumA
      simpa [aFn, hσ0] using this
    have hbal_R_b : ∑ w ∈ R, (betas τ)[(bFn w).val]! = -(betas τ)[0]! := by
      have hReq : R = (Finset.univ.erase v).erase u := by
        ext w; simp [R, rem2, mem_erase, and_comm]
      have := hsum_R_ab (betas τ) v u hne.symm hReq hsumB
      rw [c.symm v u, hσ0] at this
      simpa [bFn] using this
    have hsum_off_single : ∀ (g : Fin n → ℤ),
        ∑ ww ∈ R.offDiag, (g ww.1 + g ww.2) = 2 * ((R.card - 1 : ℕ) : ℤ) * ∑ w ∈ R, g w := by
      intro g
      have h1 : ∑ ww ∈ R.offDiag, g ww.1 = ((R.card - 1 : ℕ) : ℤ) * ∑ w ∈ R, g w := by
        have hs : ∑ ww ∈ R.offDiag, g ww.1 = ∑ w1 ∈ R, ∑ _w2 ∈ R.erase w1, g w1 := by
          rw [Finset.sum_sigma']
          refine Finset.sum_nbij (fun ww => ⟨ww.1, ww.2⟩) ?_ ?_ ?_ ?_
          · intro ⟨w1, w2⟩ hww; rcases Finset.mem_offDiag.mp hww with ⟨h1, h2, hne'⟩
            exact Finset.mem_sigma.mpr ⟨h1, mem_erase.mpr ⟨hne'.symm, h2⟩⟩
          · intro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl
          · intro ⟨w1, w2⟩ hs; rcases Finset.mem_sigma.mp hs with ⟨h1, h2⟩
            exact ⟨(w1, w2), Finset.mem_coe.mpr (Finset.mem_offDiag.mpr ⟨h1, (mem_erase.mp h2).2, (mem_erase.mp h2).1.symm⟩), rfl⟩
          · intro _ _; rfl
        rw [hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w1 hw1 => by
          rw [Finset.sum_const, Finset.card_erase_of_mem hw1, nsmul_eq_mul]
      have h2 : ∑ ww ∈ R.offDiag, g ww.2 = ∑ ww ∈ R.offDiag, g ww.1 :=
        Finset.sum_nbij (fun ww => (ww.2, ww.1))
          (fun ⟨w1, w2⟩ hww => by rcases Finset.mem_offDiag.mp hww with ⟨h1, h2, hne'⟩; exact Finset.mem_offDiag.mpr ⟨h2, h1, hne'.symm⟩)
          (fun ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          (fun ⟨w1, w2⟩ hww => ⟨(w2, w1), Finset.mem_coe.mpr (by
            rcases Finset.mem_offDiag.mp hww with ⟨h1, h2, hne'⟩; exact Finset.mem_offDiag.mpr ⟨h2, h1, hne'.symm⟩), rfl⟩)
          (fun _ _ => rfl)
      rw [Finset.sum_add_distrib, h2, h1]; ring
    have hbal_off : -(∑ ww ∈ R.offDiag, ((alphas τ)[(aFn ww.1).val]! + (alphas τ)[(aFn ww.2).val]! +
                                         (betas τ)[(bFn ww.1).val]! + (betas τ)[(bFn ww.2).val]!)) =
        ((n - 3 : ℕ) : ℤ) * (2 * ((alphas τ)[0]! + (betas τ)[0]!)) := by
      have hrew : ∑ ww ∈ R.offDiag, ((alphas τ)[(aFn ww.1).val]! + (alphas τ)[(aFn ww.2).val]! +
                                     (betas τ)[(bFn ww.1).val]! + (betas τ)[(bFn ww.2).val]!) =
          ∑ ww ∈ R.offDiag, ((alphas τ)[(aFn ww.1).val]! + (alphas τ)[(aFn ww.2).val]!) +
          ∑ ww ∈ R.offDiag, ((betas τ)[(bFn ww.1).val]! + (betas τ)[(bFn ww.2).val]!) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew,
          hsum_off_single (fun w => (alphas τ)[(aFn w).val]!),
          hsum_off_single (fun w => (betas τ)[(bFn w).val]!),
          hbal_R_a, hbal_R_b, hR_card]
      have hsub3 : ((n - 2 - 1 : ℕ) : ℤ) = ((n - 3 : ℕ) : ℤ) := by
        congr 1
      rw [hsub3]; ring
    -- Quadratic off-diagonal lower bound: ∑_{w1≠w2} Q(w1, w2) = (∑ z)^2 - ∑ z^2 ≥ -(n-2)*dTb
    have hquad_off : -((n - 2 : ℕ) : ℤ) * dTbs τ ≤
        ∑ ww ∈ R.offDiag, ∑ k ∈ Finset.range (wts τ).size,
          (wts τ)[k]! * ((u0s τ)[k]! + ((ues τ)[k]!)[(aFn ww.1).val * 8 + (bFn ww.1).val]!) *
                        ((u0s τ)[k]! + ((ues τ)[k]!)[(aFn ww.2).val * 8 + (bFn ww.2).val]!) := by
      rw [Finset.sum_comm]
      have hdiag_tot : ∑ w ∈ R, ∑ k ∈ Finset.range (wts τ).size,
          (wts τ)[k]! * ((u0s τ)[k]! + ((ues τ)[k]!)[(aFn w).val * 8 + (bFn w).val]!) ^ 2 ≤
          ((n - 2 : ℕ) : ℤ) * dTbs τ := by
        calc ∑ w ∈ R, ∑ k ∈ Finset.range (wts τ).size,
              (wts τ)[k]! * ((u0s τ)[k]! + ((ues τ)[k]!)[(aFn w).val * 8 + (bFn w).val]!) ^ 2
            ≤ ∑ _w ∈ R, dTbs τ := Finset.sum_le_sum fun w hw =>
                hdiag (aFn w) (bFn w) (hall w (hw_mem w hw).1 (hw_mem w hw).2)
          _ = ((n - 2 : ℕ) : ℤ) * dTbs τ := by rw [Finset.sum_const, hR_card, nsmul_eq_mul]
      have hsq : ∀ k ∈ Finset.range (wts τ).size,
          -(∑ w ∈ R, (wts τ)[k]! * ((u0s τ)[k]! + ((ues τ)[k]!)[(aFn w).val * 8 + (bFn w).val]!) ^ 2) ≤
          ∑ ww ∈ R.offDiag, (wts τ)[k]! *
            ((u0s τ)[k]! + ((ues τ)[k]!)[(aFn ww.1).val * 8 + (bFn ww.1).val]!) *
            ((u0s τ)[k]! + ((ues τ)[k]!)[(aFn ww.2).val * 8 + (bFn ww.2).val]!) := by
        intro k hk
        let z (w : Fin n) : ℤ := (u0s τ)[k]! + ((ues τ)[k]!)[(aFn w).val * 8 + (bFn w).val]!
        have hexp : (∑ w ∈ R, z w) ^ 2 =
            ∑ w ∈ R, (z w) ^ 2 + ∑ ww ∈ R.offDiag, z ww.1 * z ww.2 := by
          rw [sq, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          have hpart : R ×ˢ R = R.diag ∪ R.offDiag := by
            ext ⟨a, b⟩
            simp only [Finset.mem_product, Finset.mem_union, Finset.mem_diag, Finset.mem_offDiag]
            by_cases hab : a = b <;> simp [hab]
          have hdj : Disjoint R.diag R.offDiag := by
            rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
            exact (Finset.mem_offDiag.mp h2).2.2 (Finset.mem_diag.mp h1).2
          rw [hpart, Finset.sum_union hdj]
          congr 1
          refine Finset.sum_nbij (fun p => p.1)
            (fun ⟨a, b⟩ hp => (Finset.mem_diag.mp hp).1)
            (fun ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 h => by
              have e1 := (Finset.mem_diag.mp h1).2; have e2 := (Finset.mem_diag.mp h2).2
              dsimp only at h
              exact Prod.ext h (e1.symm.trans (h.trans e2)))
            (fun a ha => ⟨(a, a), Finset.mem_coe.mpr (Finset.mem_diag.mpr ⟨ha, rfl⟩), rfl⟩)
            (fun ⟨a, b⟩ hp => by rw [(Finset.mem_diag.mp hp).2, sq])
        have hw0 : 0 ≤ (wts τ)[k]! := hws_nn k (Finset.mem_range.mp hk)
        have hmul : 0 ≤ (wts τ)[k]! * (∑ w ∈ R, z w) ^ 2 := mul_nonneg hw0 (sq_nonneg _)
        rw [hexp, mul_add, Finset.mul_sum, Finset.mul_sum] at hmul
        have heq1 : ∑ ww ∈ R.offDiag, (wts τ)[k]! * (z ww.1 * z ww.2) =
            ∑ ww ∈ R.offDiag, (wts τ)[k]! * z ww.1 * z ww.2 :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [heq1] at hmul; linarith
      calc -((n - 2 : ℕ) : ℤ) * dTbs τ
          ≤ -(∑ w ∈ R, ∑ k ∈ Finset.range (wts τ).size,
                (wts τ)[k]! * ((u0s τ)[k]! + ((ues τ)[k]!)[(aFn w).val * 8 + (bFn w).val]!) ^ 2) := by linarith
        _ = ∑ k ∈ Finset.range (wts τ).size,
              -(∑ w ∈ R, (wts τ)[k]! * ((u0s τ)[k]! + ((ues τ)[k]!)[(aFn w).val * 8 + (bFn w).val]!) ^ 2) := by
              rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        _ ≤ _ := Finset.sum_le_sum hsq
    -- Combine: (n-3) * ∑_{w1≠w2} keyPair ≤ (n-3) * 2*(ab0) + (n-2) * dTb ≤ (n-2) * (max 0 (2*ab0) + dTb) ≤ (n-2) * M_tb!
    have hfin_pair : ∑ ww ∈ R.offDiag, keyPair u v ww.1 ww.2 ≤
        ((n - 3 : ℕ) : ℤ) * (2 * ((alphas τ)[0]! + (betas τ)[0]!)) + ((n - 2 : ℕ) : ℤ) * dTbs τ := by
      linarith [hsum_le, hbal_off, hquad_off]
    -- WAIT: check scaling of `hbal_off` vs `keyPair`!
    -- `hfin_pair` has `((n - 3) : ℤ) * 2*ab0 + (n - 2) * dTb`, which is `≤ (n - 2) * (max 0 (2*ab0) + dTb) ≤ (n - 2) * M_tb`!
    -- Wait: we need to divide by `(n - 3)` on the RHS of `hpair_ub` — multiply `hpair_ub` by `(n - 3)`!
    -- So we want: `(n - 3) * ∑ keyPair ≤ (n - 2) * (n - 3) * M_tb`!
    -- Check: `hbal_off` already had factor `(n - 3)` (NOT `(n - 3)^2` — because `hsum_off_single` already gave `2*(n-3)*(-ab0)`!)
    -- So `∑_{w1≠w2} keyPair ≤ 2*(n-3)*ab0 + (n-2)*dTb ≤ (n-2)*M_tb` ONLY if we multiply `ab0` by `(n-3)`?!
    -- NO! `2*(n-3)*ab0 + (n-2)*dTb = (n-2)*M_tb` when `n >= 5` and `ab0, dTb >= 0`!
    -- Check: `((n - 3) * (2*ab0) + (n - 2) * dTb) ≤ (n - 2) * (max 0 (2*ab0) + dTb)` because `n - 3 ≤ n - 2`!
    have hM := hM_ge τ
    have h1 : ((n - 3 : ℕ) : ℤ) * (2 * ((alphas τ)[0]! + (betas τ)[0]!)) ≤
        ((n - 2 : ℕ) : ℤ) * max (0 : ℤ) (2 * ((alphas τ)[0]! + (betas τ)[0]!)) := by
      have ha : 2 * ((alphas τ)[0]! + (betas τ)[0]!) ≤ max (0 : ℤ) (2 * ((alphas τ)[0]! + (betas τ)[0]!)) := le_max_right _ _
      have hb : (0 : ℤ) ≤ max (0 : ℤ) (2 * ((alphas τ)[0]! + (betas τ)[0]!)) := le_max_left _ _
      have hn32 : ((n - 3 : ℕ) : ℤ) ≤ ((n - 2 : ℕ) : ℤ) := by omega
      calc ((n - 3 : ℕ) : ℤ) * (2 * ((alphas τ)[0]! + (betas τ)[0]!))
          ≤ ((n - 3 : ℕ) : ℤ) * max (0 : ℤ) (2 * ((alphas τ)[0]! + (betas τ)[0]!)) := mul_le_mul_of_nonneg_left ha (by omega)
        _ ≤ ((n - 2 : ℕ) : ℤ) * max (0 : ℤ) (2 * ((alphas τ)[0]! + (betas τ)[0]!)) := mul_le_mul_of_nonneg_right hn32 hb
    have h2 : ((n - 2 : ℕ) : ℤ) * (max (0 : ℤ) (2 * ((alphas τ)[0]! + (betas τ)[0]!)) + dTbs τ) ≤ ((n - 2 : ℕ) : ℤ) * M_tb :=
      mul_le_mul_of_nonneg_left hM (by omega)
    linarith [hfin_pair, h1, h2]
  -- Step 3: Put everything together!
  have hU2_card : U2.card = n * (n - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← Nat.mul_sub_one]
  rw [hdc]
  have hsum_U2 : ∑ uv ∈ U2, ∑ ww ∈ (rem2 uv.1 uv.2).offDiag, keyPair uv.1 uv.2 ww.1 ww.2 ≤
      ((n * (n - 1) : ℕ) : ℤ) * (((n - 2 : ℕ) : ℤ) * M_tb) := by
    calc ∑ uv ∈ U2, ∑ ww ∈ (rem2 uv.1 uv.2).offDiag, keyPair uv.1 uv.2 ww.1 ww.2
        ≤ ∑ _uv ∈ U2, (((n - 2 : ℕ) : ℤ) * M_tb) := Finset.sum_le_sum hpair_ub
      _ = ((n * (n - 1) : ℕ) : ℤ) * (((n - 2 : ℕ) : ℤ) * M_tb) := by
          rw [Finset.sum_const, hU2_card, nsmul_eq_mul]
  have hmul_tot : ((n - 3 : ℕ) : ℤ) * (120 * ((n - 4 : ℕ) : ℤ) *
        ∑ uv ∈ U2, ∑ ww ∈ (rem2 uv.1 uv.2).offDiag, keyPair uv.1 uv.2 ww.1 ww.2) ≤
      ((n - 3 : ℕ) : ℤ) * (120 * ((n - 4 : ℕ) : ℤ) *
        (((n * (n - 1) : ℕ) : ℤ) * (((n - 2 : ℕ) : ℤ) * M_tb))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_U2 (by positivity)) (by positivity)
  have hcard_eq : ((U5 n).card : ℤ) =
      ((n * (n - 1) : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * ((n - 3 : ℕ) : ℤ) * ((n - 4 : ℕ) : ℤ) := by
    rw [card_U5_eq hn5, Nat.cast_mul]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    ring
  rw [hcard_eq]
  linarith

/-! ### Section 4: Generic `B_3` (`m = 8`) Contradiction Driver -/

private def intPos (z : ℤ) : Bool :=
  match z with
  | Int.ofNat (Nat.succ _) => true
  | _ => false

private lemma intPos_sound {z : ℤ} (h : intPos z = true) : (1 : ℤ) ≤ z := by
  cases z with
  | ofNat n => cases n with
    | zero => cases h
    | succ k => exact Int.ofNat_le.mpr (Nat.succ_pos k)
  | negSucc _ => cases h

private lemma pat5_recolor_lt8 {e : ℕ} (h : e < 8) (σ : Equiv.Perm (Fin 8)) :
    permFun σ e < 8 := by
  simp only [permFun, h, ↓reduceDIte]; exact Fin.isLt _

private lemma pat5_recolor_fin8 {e : ℕ} (h : e < 8) (σ : Equiv.Perm (Fin 8)) (h' : permFun σ e < 8) :
    (⟨permFun σ e, h'⟩ : Fin 8) = σ ⟨e, h⟩ := by
  apply Fin.ext; simp only [permFun, h, ↓reduceDIte]

private lemma pat5_map_permFun_valid8 {p : Pat5} (hp : p.Valid 8) (σ : Equiv.Perm (Fin 8)) :
    (p.map (permFun σ)).Valid 8 := by
  rcases hp with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨pat5_recolor_lt8 h0 σ, pat5_recolor_lt8 h1 σ, pat5_recolor_lt8 h2 σ, pat5_recolor_lt8 h3 σ,
         pat5_recolor_lt8 h4 σ, pat5_recolor_lt8 h5 σ, pat5_recolor_lt8 h6 σ, pat5_recolor_lt8 h7 σ,
         pat5_recolor_lt8 h8 σ, pat5_recolor_lt8 h9 σ⟩

private lemma v3S5Raw_perm8 (triMatch : Fin 8 → Fin 8 → Fin 8 → Equiv.Perm (Fin 8) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)]
    (vCut : Fin 8 → Fin 8 → Fin 8 → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v3S5Raw 8 triMatch vCut (permPat5 τ p) = v3S5Raw 8 triMatch vCut p := by
  unfold v3S5Raw; simp_rw [permPat5_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v3S5One 8 triMatch vCut (permPat5 π p))

private lemma v3D4Raw_perm8 (triMatch : Fin 8 → Fin 8 → Fin 8 → Equiv.Perm (Fin 8) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)]
    (vCut : Fin 8 → Fin 8 → Fin 8 → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v3D4Raw 8 triMatch vCut (permPat5 τ p) = v3D4Raw 8 triMatch vCut p := by
  unfold v3D4Raw; simp_rw [permPat5_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v3D4One 8 triMatch vCut (permPat5 π p))

private lemma v3S5Raw_recolor8 (triMatch : Fin 8 → Fin 8 → Fin 8 → Equiv.Perm (Fin 8) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)]
    (σ : Equiv.Perm (Fin 8)) (htri : ∀ a b d φ, triMatch (σ a) (σ b) (σ d) φ ↔ triMatch a b d (φ * σ))
    (vCut : Fin 8 → Fin 8 → Fin 8 → ℤ) (p : Pat5) (hp : p.Valid 8) :
    v3S5Raw 8 triMatch vCut (p.map (permFun σ)) = v3S5Raw 8 triMatch vCut p := by
  unfold v3S5Raw
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [permPat5_map]
  have hq := permPat5_valid π hp
  have hqr := pat5_map_permFun_valid8 hq σ
  unfold v3S5One
  rw [dif_pos ⟨hqr.1, hqr.2.1, hqr.2.2.2.2.1, hqr.2.2.1, hqr.2.2.2.2.2.1, hqr.2.2.2.2.2.2.2.1,
        hqr.2.2.2.1, hqr.2.2.2.2.2.2.1, hqr.2.2.2.2.2.2.2.2.1⟩,
      dif_pos ⟨hq.1, hq.2.1, hq.2.2.2.2.1, hq.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1,
        hq.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1⟩]
  have hcomp : ∀ φ : Equiv.Perm (Fin 8),
      (if triMatch ⟨((permPat5 π p).map (permFun σ)).e0, hqr.1⟩
                   ⟨((permPat5 π p).map (permFun σ)).e1, hqr.2.1⟩
                   ⟨((permPat5 π p).map (permFun σ)).e4, hqr.2.2.2.2.1⟩ φ then
        vCut (φ ⟨((permPat5 π p).map (permFun σ)).e2, hqr.2.2.1⟩)
             (φ ⟨((permPat5 π p).map (permFun σ)).e5, hqr.2.2.2.2.2.1⟩)
             (φ ⟨((permPat5 π p).map (permFun σ)).e7, hqr.2.2.2.2.2.2.2.1⟩) *
        vCut (φ ⟨((permPat5 π p).map (permFun σ)).e3, hqr.2.2.2.1⟩)
             (φ ⟨((permPat5 π p).map (permFun σ)).e6, hqr.2.2.2.2.2.2.1⟩)
             (φ ⟨((permPat5 π p).map (permFun σ)).e8, hqr.2.2.2.2.2.2.2.2.1⟩)
      else 0) =
      (if triMatch ⟨(permPat5 π p).e0, hq.1⟩ ⟨(permPat5 π p).e1, hq.2.1⟩ ⟨(permPat5 π p).e4, hq.2.2.2.2.1⟩ (φ * σ) then
        vCut ((φ * σ) ⟨(permPat5 π p).e2, hq.2.2.1⟩) ((φ * σ) ⟨(permPat5 π p).e5, hq.2.2.2.2.2.1⟩) ((φ * σ) ⟨(permPat5 π p).e7, hq.2.2.2.2.2.2.2.1⟩) *
        vCut ((φ * σ) ⟨(permPat5 π p).e3, hq.2.2.2.1⟩) ((φ * σ) ⟨(permPat5 π p).e6, hq.2.2.2.2.2.2.1⟩) ((φ * σ) ⟨(permPat5 π p).e8, hq.2.2.2.2.2.2.2.2.1⟩)
      else 0) := by
    intro φ
    simp only [Pat5.map, Equiv.Perm.mul_apply,
      pat5_recolor_fin8 hq.1 σ hqr.1, pat5_recolor_fin8 hq.2.1 σ hqr.2.1,
      pat5_recolor_fin8 hq.2.2.2.2.1 σ hqr.2.2.2.2.1, pat5_recolor_fin8 hq.2.2.1 σ hqr.2.2.1,
      pat5_recolor_fin8 hq.2.2.2.2.2.1 σ hqr.2.2.2.2.2.1, pat5_recolor_fin8 hq.2.2.2.2.2.2.2.1 σ hqr.2.2.2.2.2.2.2.1,
      pat5_recolor_fin8 hq.2.2.2.1 σ hqr.2.2.2.1, pat5_recolor_fin8 hq.2.2.2.2.2.2.1 σ hqr.2.2.2.2.2.2.1,
      pat5_recolor_fin8 hq.2.2.2.2.2.2.2.2.1 σ hqr.2.2.2.2.2.2.2.2.1, htri]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ hcomp

private lemma v3D4Raw_recolor8 (triMatch : Fin 8 → Fin 8 → Fin 8 → Equiv.Perm (Fin 8) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)]
    (σ : Equiv.Perm (Fin 8)) (htri : ∀ a b d φ, triMatch (σ a) (σ b) (σ d) φ ↔ triMatch a b d (φ * σ))
    (vCut : Fin 8 → Fin 8 → Fin 8 → ℤ) (p : Pat5) (hp : p.Valid 8) :
    v3D4Raw 8 triMatch vCut (p.map (permFun σ)) = v3D4Raw 8 triMatch vCut p := by
  unfold v3D4Raw
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [permPat5_map]
  have hq := permPat5_valid π hp
  have hqr := pat5_map_permFun_valid8 hq σ
  unfold v3D4One
  rw [dif_pos ⟨hqr.1, hqr.2.1, hqr.2.2.2.2.1, hqr.2.2.1, hqr.2.2.2.2.2.1, hqr.2.2.2.2.2.2.2.1⟩,
      dif_pos ⟨hq.1, hq.2.1, hq.2.2.2.2.1, hq.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1⟩]
  have hcomp : ∀ φ : Equiv.Perm (Fin 8),
      (if triMatch ⟨((permPat5 π p).map (permFun σ)).e0, hqr.1⟩
                   ⟨((permPat5 π p).map (permFun σ)).e1, hqr.2.1⟩
                   ⟨((permPat5 π p).map (permFun σ)).e4, hqr.2.2.2.2.1⟩ φ then
        (vCut (φ ⟨((permPat5 π p).map (permFun σ)).e2, hqr.2.2.1⟩)
              (φ ⟨((permPat5 π p).map (permFun σ)).e5, hqr.2.2.2.2.2.1⟩)
              (φ ⟨((permPat5 π p).map (permFun σ)).e7, hqr.2.2.2.2.2.2.2.1⟩)) ^ 2
      else 0) =
      (if triMatch ⟨(permPat5 π p).e0, hq.1⟩ ⟨(permPat5 π p).e1, hq.2.1⟩ ⟨(permPat5 π p).e4, hq.2.2.2.2.1⟩ (φ * σ) then
        (vCut ((φ * σ) ⟨(permPat5 π p).e2, hq.2.2.1⟩) ((φ * σ) ⟨(permPat5 π p).e5, hq.2.2.2.2.2.1⟩) ((φ * σ) ⟨(permPat5 π p).e7, hq.2.2.2.2.2.2.2.1⟩)) ^ 2
      else 0) := by
    intro φ
    simp only [Pat5.map, Equiv.Perm.mul_apply,
      pat5_recolor_fin8 hq.1 σ hqr.1, pat5_recolor_fin8 hq.2.1 σ hqr.2.1,
      pat5_recolor_fin8 hq.2.2.2.2.1 σ hqr.2.2.2.2.1, pat5_recolor_fin8 hq.2.2.1 σ hqr.2.2.1,
      pat5_recolor_fin8 hq.2.2.2.2.2.1 σ hqr.2.2.2.2.2.1, pat5_recolor_fin8 hq.2.2.2.2.2.2.2.1 σ hqr.2.2.2.2.2.2.2.1,
      htri]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ hcomp

/-- `QTree`-backed `checkOrbitB3m8` for `O(log N)` pure-kernel evaluation. -/
def checkOrbitB3m8Tree (yRow : YRowFn) (lamArr : Array ℤ) (M_tb : ℤ) (t0 : ℕ)
    (tM tB tR : QTree) (p : Pat5) : Bool :=
  if patHasB3Bool p then true
  else
    let (a20, b20) := balAB20Fast 8 yRow p
    let ((m5, m4), (b5, b4), (r5, r4)) := evalV3Pat5Tree 8 (by decide) tM tB tR p
    let s5_sum := m5 + b5 + r5
    let d4_sum := m4 + b4 + r4
    let ls := lamSum120 lamArr p
    let g5_10080 := -10080 * a20 - 2 * s5_sum + 84 * ls
    let e4_10080 := -10080 * b20 + d4_sum + 10080 * M_tb
    intPos g5_10080 && intPos (((8 * t0 + 1 : ℤ) - 4) * g5_10080 - e4_10080)

/-- Per-orbit check for Book `B_3` (`m = 8`) at common integer scale `10080` (`L_all = 60480`). -/
def checkOrbitB3m8 (yRow : YRowFn) (lamArr : Array ℤ) (M_tb : ℤ) (t0 : ℕ)
    (codesM : Array ℕ) (qintM : Array ℤ)
    (codesB : Array ℕ) (qintB : Array ℤ)
    (codesR : Array ℕ) (qintR : Array ℤ)
    (p : Pat5) : Bool :=
  if patHasB3Bool p then true
  else
    let (a20, b20) := balAB20Fast 8 yRow p
    let ((m5, m4), (b5, b4), (r5, r4)) := evalV3Pat5 8 (by decide) codesM qintM codesB qintB codesR qintR p
    let s5_sum := m5 + b5 + r5
    let d4_sum := m4 + b4 + r4
    let ls := lamSum120 lamArr p
    let g5_10080 := -10080 * a20 - 2 * s5_sum + 84 * ls
    let e4_10080 := -10080 * b20 + d4_sum + 10080 * M_tb
    intPos g5_10080 && intPos (((8 * t0 + 1 : ℤ) - 4) * g5_10080 - e4_10080)

lemma checkOrbitB3m8_eq_tree (yRow : YRowFn) (lamArr : Array ℤ) (M_tb : ℤ) (t0 : ℕ)
    (codesM : Array ℕ) (qintM : Array ℤ) (tM : QTree) (hM : ∀ x, tM.lookup x = lookupQInt codesM qintM x)
    (codesB : Array ℕ) (qintB : Array ℤ) (tB : QTree) (hB : ∀ x, tB.lookup x = lookupQInt codesB qintB x)
    (codesR : Array ℕ) (qintR : Array ℤ) (tR : QTree) (hR : ∀ x, tR.lookup x = lookupQInt codesR qintR x)
    (p : Pat5) :
    checkOrbitB3m8 yRow lamArr M_tb t0 codesM qintM codesB qintB codesR qintR p =
      checkOrbitB3m8Tree yRow lamArr M_tb t0 tM tB tR p := by
  have hv3' : evalV3Pat5 8 (by decide) codesM qintM codesB qintB codesR qintR p =
      evalV3Pat5Tree 8 (by decide) tM tB tR p := by
    unfold evalV3Pat5 evalV3Pat5Tree
    have fm : ∀ x, lookupQInt codesM qintM x = tM.lookup x := fun x => (hM x).symm
    have fb : ∀ x, lookupQInt codesB qintB x = tB.lookup x := fun x => (hB x).symm
    have fr : ∀ x, lookupQInt codesR qintR x = tR.lookup x := fun x => (hR x).symm
    simp only [fm, fb, fr, canonV3FlatN_eq]
  unfold checkOrbitB3m8 checkOrbitB3m8Tree
  rw [hv3']

/-- Main end-to-end contradiction driver for Book `B_3` (`m = 8`) from verified sharded
`mono/bi/rain` Flag5 certificates and 4 `TB(7v, ν ≤ 2)` certificates. -/
theorem hasRainbow_B3_m8_of_cert {n t t0 : ℕ}
    (c : BalancedColoring n 8 t) (hn : n = 8 * t + 1)
    (ht : t0 ≤ t) (hn5 : 5 ≤ 8 * t0 + 1)
    (yRow : YRowFn) (hS3 : checkYRowS3 yRow = true)
    (lamArr : Array ℤ)
    (alphas betas wts u0s : Fin 4 → Array ℤ)
    (ues : Fin 4 → Array (Array ℤ))
    (dTbs : Fin 4 → ℤ)
    (hTB : ∀ τ : Fin 4, checkTBTemplate τ lamArr (alphas τ) (betas τ) (wts τ) (u0s τ) (ues τ) (dTbs τ) = true)
    (M_tb : ℤ) (hM_nn : 0 ≤ M_tb)
    (hM_ge : ∀ τ : Fin 4, max (0 : ℤ) (2 * ((alphas τ)[0]! + (betas τ)[0]!)) + dTbs τ ≤ M_tb)
    (codesM : Array ℕ) (hsortM : checkSorted codesM = true)
    (sizesM : Array ℕ) (qnumM qintM : Array ℤ)
    (hszM : codesM.size = sizesM.size) (hscaleM : checkQIntScale 60480 sizesM qnumM qintM = true)
    (wsM : Array ℤ) (hwsM : ∀ k, k < wsM.size → 0 ≤ wsM[k]!)
    (vsM : Array (Array ℤ))
    (rangesM : List (ℕ × ℕ)) (hrangesM : checkRangesCover 0 (v3FlagsArr 8).size rangesM = true)
    (cntsM : List (Array ℕ)) (qsumsM : List (Array ℤ))
    (htotM : checkShardsTotal cntsM qsumsM sizesM qnumM = true)
    (hlenM : cntsM.length = rangesM.length ∧ qsumsM.length = rangesM.length)
    (hshardsM : ∀ idx, idx < rangesM.length →
      checkShardAcc (fun x y => canonV3Code 0 (x, y)) (v3FlagsArr 8) wsM vsM codesM rangesM[idx]!.1 rangesM[idx]!.2 cntsM[idx]! qsumsM[idx]! = true)
    (codesB : Array ℕ) (hsortB : checkSorted codesB = true)
    (sizesB : Array ℕ) (qnumB qintB : Array ℤ)
    (hszB : codesB.size = sizesB.size) (hscaleB : checkQIntScale 60480 sizesB qnumB qintB = true)
    (wsB : Array ℤ) (hwsB : ∀ k, k < wsB.size → 0 ≤ wsB[k]!)
    (vsB : Array (Array ℤ))
    (rangesB : List (ℕ × ℕ)) (hrangesB : checkRangesCover 0 (v3FlagsArr 8).size rangesB = true)
    (cntsB : List (Array ℕ)) (qsumsB : List (Array ℤ))
    (htotB : checkShardsTotal cntsB qsumsB sizesB qnumB = true)
    (hlenB : cntsB.length = rangesB.length ∧ qsumsB.length = rangesB.length)
    (hshardsB : ∀ idx, idx < rangesB.length →
      checkShardAcc (fun x y => canonV3Code 1 (x, y)) (v3FlagsArr 8) wsB vsB codesB rangesB[idx]!.1 rangesB[idx]!.2 cntsB[idx]! qsumsB[idx]! = true)
    (codesR : Array ℕ) (hsortR : checkSorted codesR = true)
    (sizesR : Array ℕ) (qnumR qintR : Array ℤ)
    (hszR : codesR.size = sizesR.size) (hscaleR : checkQIntScale 60480 sizesR qnumR qintR = true)
    (wsR : Array ℤ) (hwsR : ∀ k, k < wsR.size → 0 ≤ wsR[k]!)
    (vsR : Array (Array ℤ))
    (rangesR : List (ℕ × ℕ)) (hrangesR : checkRangesCover 0 (v3FlagsArr 8).size rangesR = true)
    (cntsR : List (Array ℕ)) (qsumsR : List (Array ℤ))
    (htotR : checkShardsTotal cntsR qsumsR sizesR qnumR = true)
    (hlenR : cntsR.length = rangesR.length ∧ qsumsR.length = rangesR.length)
    (hshardsR : ∀ idx, idx < rangesR.length →
      checkShardAcc (fun x y => canonV3Code 2 (x, y)) (v3FlagsArr 8) wsR vsR codesR rangesR[idx]!.1 rangesR[idx]!.2 cntsR[idx]! qsumsR[idx]! = true)
    (hcheck : orbitsTree7.all (checkOrbitB3m8 yRow lamArr M_tb t0 codesM qintM codesB qintB codesR qintR) = true) :
    HasRainbow c (EndToEnd.graphBook 3) := by
  by_contra hno
  have hn5_act : 5 ≤ n := by omega
  let n4 : ℤ := (n : ℤ) - 4
  let n3 : ℤ := (n : ℤ) - 3
  have hn4_pos : 0 < n4 := by dsimp only [n4]; omega
  have hn3_pos : 0 < n3 := by dsimp only [n3]; omega
  have hsum_bal : ∑ u ∈ U5 n, (n4 * balA120 8 (yWOfRow yRow) (extractPat5 c u) -
                              balB120 8 (yWOfRow yRow) (extractPat5 c u)) = 0 :=
    sum_balance_eq_zero c hn hn5_act (yWOfRow yRow)
  let rawM (p : Pat5) : ℤ := ∑ k ∈ Finset.range wsM.size, wsM[k]! *
    (n4 * v3S5Raw 8 (triMatchMono 8 (by decide)) (v3CutFn 8 vsM k) p +
          v3D4Raw 8 (triMatchMono 8 (by decide)) (v3CutFn 8 vsM k) p)
  let rawB (p : Pat5) : ℤ := ∑ k ∈ Finset.range wsB.size, wsB[k]! *
    (n4 * v3S5Raw 8 (triMatchBi 8 (by decide)) (v3CutFn 8 vsB k) p +
          v3D4Raw 8 (triMatchBi 8 (by decide)) (v3CutFn 8 vsB k) p)
  let rawR (p : Pat5) : ℤ := ∑ k ∈ Finset.range wsR.size, wsR[k]! *
    (n4 * v3S5Raw 8 (triMatchRain 8 (by decide)) (v3CutFn 8 vsR k) p +
          v3D4Raw 8 (triMatchRain 8 (by decide)) (v3CutFn 8 vsR k) p)
  have hsum_m : 0 ≤ ∑ u ∈ U5 n, rawM (extractPat5 c u) := by
    dsimp only [rawM]; rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_
    rw [← Finset.mul_sum]
    exact mul_nonneg (hwsM k (Finset.mem_range.mp hk))
      (sum_v3_psd_nonneg c hn5_act (triMatchMono 8 (by decide)) (v3CutFn 8 vsM k))
  have hsum_b : 0 ≤ ∑ u ∈ U5 n, rawB (extractPat5 c u) := by
    dsimp only [rawB]; rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_
    rw [← Finset.mul_sum]
    exact mul_nonneg (hwsB k (Finset.mem_range.mp hk))
      (sum_v3_psd_nonneg c hn5_act (triMatchBi 8 (by decide)) (v3CutFn 8 vsB k))
  have hsum_r : 0 ≤ ∑ u ∈ U5 n, rawR (extractPat5 c u) := by
    dsimp only [rawR]; rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_
    rw [← Finset.mul_sum]
    exact mul_nonneg (hwsR k (Finset.mem_range.mp hk))
      (sum_v3_psd_nonneg c hn5_act (triMatchRain 8 (by decide)) (v3CutFn 8 vsR k))
  have hsum_tb := sum_U5_lamSum120_le c hn hn5_act hno lamArr alphas betas wts u0s ues dTbs hTB M_tb hM_nn hM_ge
  have hcard_GM : Fintype.card (GMono 8) = 60480 := by rw [card_GMono (by decide)]; decide
  have hcard_GB : Fintype.card (GBi 8) = 2880 := by rw [card_GBi (by decide)]; decide
  have hcard_GR : Fintype.card (GRain 8) = 1440 := by rw [card_GRain (by decide)]; decide
  have hpw : ∀ u ∈ U5 n,
      (0 : ℤ) <
        -1680 * (n4 * balA120 8 (yWOfRow yRow) (extractPat5 c u) - balB120 8 (yWOfRow yRow) (extractPat5 c u))
        - 2 * (rawM (extractPat5 c u) + 21 * rawB (extractPat5 c u) + 42 * rawR (extractPat5 c u))
        + 84 * n4 * lamSum120 lamArr (extractPat5 c u) - 10080 * M_tb := by
    intro u hu
    have hu_inj : Function.Injective u := (mem_filter.mp hu).2
    let p := extractPat5 c u
    have hp_val : p.Valid 8 := extractPat5_valid c u
    have hp_no : ¬ p.HasRainbow (EndToEnd.graphBook 3) := fun hr => hno (hasRainbow_of_extractPat5 hu_inj hr)
    rcases b3Free_exists_canon7 hp_val hp_no with ⟨π, σ, hq_val7, hq_mem⟩
    let q := (permPat5 π p).map (permFun σ)
    have hq_val8 : q.Valid 8 := by
      rcases hq_val7 with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩
      exact ⟨lt_trans v0 (by decide), lt_trans v1 (by decide), lt_trans v2 (by decide),
             lt_trans v3 (by decide), lt_trans v4 (by decide), lt_trans v5 (by decide),
             lt_trans v6 (by decide), lt_trans v7 (by decide), lt_trans v8 (by decide),
             lt_trans v9 (by decide)⟩
    have hq_bool : patHasB3Bool q = false := by
      cases hb : patHasB3Bool q with
      | false => rfl
      | true => exact (hp_no (Pat5.hasRainbow_perm π (Pat5.hasRainbow_recolor (permFun_injective σ) (patHasB3_of_bool hb)))).elim
    have horb := Pat5Tree.all_sound hcheck q hq_mem
    unfold checkOrbitB3m8 at horb
    simp only [hq_bool, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at horb
    have hge1 := intPos_sound horb.1
    have hge2 := intPos_sound horb.2
    have hmq := mono_shards_eval_sound 8 (by decide) wsM vsM codesM hsortM 60480 sizesM qnumM qintM
      hszM hscaleM rangesM hrangesM cntsM qsumsM htotM hlenM hshardsM codesB qintB codesR qintR q hq_val8
    have hbq := bi_shards_eval_sound 8 (by decide) wsB vsB codesB hsortB 60480 sizesB qnumB qintB
      hszB hscaleB rangesB hrangesB cntsB qsumsB htotB hlenB hshardsB codesM qintM codesR qintR q hq_val8
    have hrq := rain_shards_eval_sound 8 (by decide) wsR vsR codesR hsortR 60480 sizesR qnumR qintR
      hszR hscaleR rangesR hrangesR cntsR qsumsR htotR hlenR hshardsR codesM qintM codesB qintB q hq_val8
    dsimp only at hmq hbq hrq
    rw [hcard_GM] at hmq; rw [hcard_GB] at hbq; rw [hcard_GR] at hrq
    norm_num only at hmq hbq hrq
    set ev := evalV3Pat5 8 (by decide) codesM qintM codesB qintB codesR qintR q
    have hsm_eq : rawM p = rawM q := by
      dsimp only [rawM, q]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [v3S5Raw_recolor8 _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp_val),
          v3S5Raw_perm8,
          v3D4Raw_recolor8 _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp_val),
          v3D4Raw_perm8]
    have hsb_eq : rawB p = rawB q := by
      dsimp only [rawB, q]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [v3S5Raw_recolor8 _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp_val),
          v3S5Raw_perm8,
          v3D4Raw_recolor8 _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp_val),
          v3D4Raw_perm8]
    have hsr_eq : rawR p = rawR q := by
      dsimp only [rawR, q]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [v3S5Raw_recolor8 _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp_val),
          v3S5Raw_perm8,
          v3D4Raw_recolor8 _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp_val),
          v3D4Raw_perm8]
    have hbalA_eq : balA120 8 (yWOfRow yRow) p = 6 * (balAB20Fast 8 yRow q).1 := by
      have hf := congrArg Prod.fst (balAB20Fast_eq 8 yRow hS3 q)
      dsimp only at hf
      rw [← balA120_perm 8 (yWOfRow yRow) π p, ← balA120_recolor (yWOfRow yRow) σ (permPat5 π p),
          balA120_eq_six_mul_fast]
      exact congrArg (6 * ·) hf.symm
    have hbalB_eq : balB120 8 (yWOfRow yRow) p = 6 * (balAB20Fast 8 yRow q).2 := by
      have hf := congrArg Prod.snd (balAB20Fast_eq 8 yRow hS3 q)
      dsimp only at hf
      rw [← balB120_perm 8 (yWOfRow yRow) π p, ← balB120_recolor (yWOfRow yRow) σ (permPat5 π p),
          balB120_eq_six_mul_fast]
      exact congrArg (6 * ·) hf.symm
    have hlam_eq : lamSum120 lamArr p = lamSum120 lamArr q := by
      dsimp only [q]; rw [lamSum120_recolor lamArr σ _ (permPat5_valid π hp_val), lamSum120_perm]
    have hm5 : ∑ k ∈ Finset.range wsM.size, wsM[k]! * v3S5Raw 8 (triMatchMono 8 (by decide)) (v3CutFn 8 vsM k) q = ev.1.1 := by omega
    have hm4 : ∑ k ∈ Finset.range wsM.size, wsM[k]! * (2 * v3D4Raw 8 (triMatchMono 8 (by decide)) (v3CutFn 8 vsM k) q) = ev.1.2 := by omega
    have hb5 : 21 * ∑ k ∈ Finset.range wsB.size, wsB[k]! * v3S5Raw 8 (triMatchBi 8 (by decide)) (v3CutFn 8 vsB k) q = ev.2.1.1 := by omega
    have hb4 : 21 * ∑ k ∈ Finset.range wsB.size, wsB[k]! * (2 * v3D4Raw 8 (triMatchBi 8 (by decide)) (v3CutFn 8 vsB k) q) = ev.2.1.2 := by omega
    have hr5 : 42 * ∑ k ∈ Finset.range wsR.size, wsR[k]! * v3S5Raw 8 (triMatchRain 8 (by decide)) (v3CutFn 8 vsR k) q = ev.2.2.1 := by omega
    have hr4 : 42 * ∑ k ∈ Finset.range wsR.size, wsR[k]! * (2 * v3D4Raw 8 (triMatchRain 8 (by decide)) (v3CutFn 8 vsR k) q) = ev.2.2.2 := by omega
    have hpsd_id :
        2 * (rawM q + 21 * rawB q + 42 * rawR q) =
        2 * n4 * (ev.1.1 + ev.2.1.1 + ev.2.2.1) +
        (ev.1.2 + ev.2.1.2 + ev.2.2.2) := by
      have hexp : ∀ (ws : Array ℤ) (tm : Fin 8 → Fin 8 → Fin 8 → Equiv.Perm (Fin 8) → Prop)
          [∀ a b d φ, Decidable (tm a b d φ)] (vs : Array (Array ℤ)),
          ∑ k ∈ Finset.range ws.size, ws[k]! * (n4 * v3S5Raw 8 tm (v3CutFn 8 vs k) q + v3D4Raw 8 tm (v3CutFn 8 vs k) q) =
          n4 * (∑ k ∈ Finset.range ws.size, ws[k]! * v3S5Raw 8 tm (v3CutFn 8 vs k) q) +
          (∑ k ∈ Finset.range ws.size, ws[k]! * v3D4Raw 8 tm (v3CutFn 8 vs k) q) := fun ws tm _ vs => by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) rfl
      have h2d : ∀ (ws : Array ℤ) (tm : Fin 8 → Fin 8 → Fin 8 → Equiv.Perm (Fin 8) → Prop)
          [∀ a b d φ, Decidable (tm a b d φ)] (vs : Array (Array ℤ)),
          ∑ k ∈ Finset.range ws.size, ws[k]! * (2 * v3D4Raw 8 tm (v3CutFn 8 vs k) q) =
          2 * ∑ k ∈ Finset.range ws.size, ws[k]! * v3D4Raw 8 tm (v3CutFn 8 vs k) q := fun ws tm _ vs => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      dsimp only [rawM, rawB, rawR]
      rw [hexp, hexp, hexp]
      rw [h2d] at hm4 hb4 hr4
      calc 2 * (n4 * ∑ k ∈ Finset.range wsM.size, wsM[k]! * v3S5Raw 8 (triMatchMono 8 (by decide)) (v3CutFn 8 vsM k) q +
                ∑ k ∈ Finset.range wsM.size, wsM[k]! * v3D4Raw 8 (triMatchMono 8 (by decide)) (v3CutFn 8 vsM k) q +
                21 * (n4 * ∑ k ∈ Finset.range wsB.size, wsB[k]! * v3S5Raw 8 (triMatchBi 8 (by decide)) (v3CutFn 8 vsB k) q +
                ∑ k ∈ Finset.range wsB.size, wsB[k]! * v3D4Raw 8 (triMatchBi 8 (by decide)) (v3CutFn 8 vsB k) q) +
                42 * (n4 * ∑ k ∈ Finset.range wsR.size, wsR[k]! * v3S5Raw 8 (triMatchRain 8 (by decide)) (v3CutFn 8 vsR k) q +
                ∑ k ∈ Finset.range wsR.size, wsR[k]! * v3D4Raw 8 (triMatchRain 8 (by decide)) (v3CutFn 8 vsR k) q))
          = 2 * n4 * ((∑ k ∈ Finset.range wsM.size, wsM[k]! * v3S5Raw 8 (triMatchMono 8 (by decide)) (v3CutFn 8 vsM k) q) +
                      (21 * ∑ k ∈ Finset.range wsB.size, wsB[k]! * v3S5Raw 8 (triMatchBi 8 (by decide)) (v3CutFn 8 vsB k) q) +
                      (42 * ∑ k ∈ Finset.range wsR.size, wsR[k]! * v3S5Raw 8 (triMatchRain 8 (by decide)) (v3CutFn 8 vsR k) q)) +
            ((2 * ∑ k ∈ Finset.range wsM.size, wsM[k]! * v3D4Raw 8 (triMatchMono 8 (by decide)) (v3CutFn 8 vsM k) q) +
             (21 * (2 * ∑ k ∈ Finset.range wsB.size, wsB[k]! * v3D4Raw 8 (triMatchBi 8 (by decide)) (v3CutFn 8 vsB k) q)) +
             (42 * (2 * ∑ k ∈ Finset.range wsR.size, wsR[k]! * v3D4Raw 8 (triMatchRain 8 (by decide)) (v3CutFn 8 vsR k) q))) := by ring
        _ = 2 * n4 * (ev.1.1 + ev.2.1.1 + ev.2.2.1) +
            (ev.1.2 + ev.2.1.2 + ev.2.2.2) := by rw [hm5, hb5, hr5, hm4, hb4, hr4]
    rw [hsm_eq, hsb_eq, hsr_eq, hpsd_id, hbalA_eq, hbalB_eq, hlam_eq]
    set g5 := -10080 * (balAB20Fast 8 yRow q).1 - 2 * (ev.1.1 + ev.2.1.1 + ev.2.2.1) + 84 * lamSum120 lamArr q
    set e4 := -10080 * (balAB20Fast 8 yRow q).2 + (ev.1.2 + ev.2.1.2 + ev.2.2.2) + 10080 * M_tb
    have hgoal_eq :
        -1680 * (n4 * (6 * (balAB20Fast 8 yRow q).1) - 6 * (balAB20Fast 8 yRow q).2) -
        (2 * n4 * (ev.1.1 + ev.2.1.1 + ev.2.2.1) + (ev.1.2 + ev.2.1.2 + ev.2.2.2)) +
        84 * n4 * lamSum120 lamArr q - 10080 * M_tb = n4 * g5 - e4 := by
      dsimp only [g5, e4]; ring
    rw [hgoal_eq]
    have hn4_ge : ((8 * t0 + 1 : ℤ) - 4) ≤ n4 := by
      dsimp only [n4]; have : 8 * t0 ≤ 8 * t := Nat.mul_le_mul_left 8 ht; omega
    have hmul := mul_le_mul_of_nonneg_right hn4_ge (by linarith [hge1] : (0 : ℤ) ≤ g5)
    linarith [hmul, hge2]
  have hU5_ne : (U5 n).Nonempty :=
    ⟨fun i : Fin 5 => ⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩⟩
  have hpos := Finset.sum_pos hpw hU5_ne
  have hsum_bal' : n4 * ∑ u ∈ U5 n, balA120 8 (yWOfRow yRow) (extractPat5 c u) -
      ∑ u ∈ U5 n, balB120 8 (yWOfRow yRow) (extractPat5 c u) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact hsum_bal
  have hlow : ∑ u ∈ U5 n,
        (-1680 * (n4 * balA120 8 (yWOfRow yRow) (extractPat5 c u) - balB120 8 (yWOfRow yRow) (extractPat5 c u))
        - 2 * (rawM (extractPat5 c u) + 21 * rawB (extractPat5 c u) + 42 * rawR (extractPat5 c u))
        + 84 * n4 * lamSum120 lamArr (extractPat5 c u) - 10080 * M_tb) ≤ 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_bal', mul_zero]
    have htb_bound : n4 * ∑ u ∈ U5 n, lamSum120 lamArr (extractPat5 c u) ≤ 120 * M_tb * ((U5 n).card : ℤ) := by
      have h1 : n3 * (n4 * ∑ u ∈ U5 n, lamSum120 lamArr (extractPat5 c u)) ≤
          n4 * (120 * M_tb * ((U5 n).card : ℤ)) := by
        have htb' : n3 * ∑ u ∈ U5 n, lamSum120 lamArr (extractPat5 c u) ≤ 120 * M_tb * ((U5 n).card : ℤ) := by
          have : ((n - 3 : ℕ) : ℤ) = n3 := by dsimp only [n3]; omega
          rwa [this] at hsum_tb
        have := mul_le_mul_of_nonneg_left htb' (le_of_lt hn4_pos)
        rwa [mul_left_comm] at this
      have h2 : n4 * (120 * M_tb * ((U5 n).card : ℤ)) ≤ n3 * (120 * M_tb * ((U5 n).card : ℤ)) :=
        mul_le_mul_of_nonneg_right (by dsimp only [n4, n3]; omega)
          (mul_nonneg (mul_nonneg (by decide) hM_nn) (Int.natCast_nonneg _))
      exact le_of_mul_le_mul_left (le_trans h1 h2) hn3_pos
    have hmul_mbr : 0 ≤ 2 * (∑ x ∈ U5 n, rawM (extractPat5 c x) + 21 * ∑ x ∈ U5 n, rawB (extractPat5 c x) +
        42 * ∑ x ∈ U5 n, rawR (extractPat5 c x)) := by linarith [hsum_m, hsum_b, hsum_r]
    have hmul_tb : 84 * (n4 * ∑ i ∈ U5 n, lamSum120 lamArr (extractPat5 c i)) ≤
        ((U5 n).card : ℤ) * (10080 * M_tb) := by
      calc 84 * (n4 * ∑ i ∈ U5 n, lamSum120 lamArr (extractPat5 c i))
          ≤ 84 * (120 * M_tb * ((U5 n).card : ℤ)) := mul_le_mul_of_nonneg_left htb_bound (by decide)
        _ = ((U5 n).card : ℤ) * (10080 * M_tb) := by ring
    linarith [hmul_mbr, hmul_tb]
  exact lt_irrefl (0 : ℤ) (lt_of_lt_of_le hpos hlow)

end Erdos811.BookB3Ge8
