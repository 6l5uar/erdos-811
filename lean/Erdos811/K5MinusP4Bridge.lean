import Erdos811.FastKernel

namespace Erdos811

open Finset

/-!
# General 4-Block (`v1`, `mono`, `bi`, `rain`) Flag5 Finite-Graph Bridge & $K_5 \setminus (P_3 \sqcup K_2)$ (Part 1)

Provides:
1. `graphK5MinusP4`, `card_edges_K5MinusP4`, and `patHasK5MinusP4Bool` (soundness for rainbow avoidance).
2. `monoCount10` and `sum_U5_monoCount10`: exact identity relating 5-vertex monochromatic
   triangle counts to `orderedMonoTri c`.
3. General `v3` (`mono`, `bi`, `rain`) and `v1` finite-graph PSD sum-of-squares inequalities
   (`sum_v3_psd_nonneg`, `sum_v1_psd_nonneg`) proved purely via `sq_nonneg`.
-/

/-! ### Section 1: $K_5 \setminus (P_3 \sqcup K_2)$ (`K5_minus_P4`) and Monochromatic Triangle Count -/

/-- The 7-edge target graph $K_5 \setminus (P_3 \sqcup K_2)$ (repo label `K5_minus_P4`). -/
abbrev graphK5MinusP4 : SimpleGraph (Fin 5) :=
  graphOfEdges 5 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)]

lemma card_edges_K5MinusP4 : graphK5MinusP4.edgeFinset.card = 7 := by
  have hhand := graphK5MinusP4.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin 5, graphK5MinusP4.degree v = (Finset.univ.filter (graphK5MinusP4.Adj v)).card := by
    intro v; rw [SimpleGraph.degree]; congr 1; ext w; simp
  simp_rw [hdeg] at hhand
  have hsum : ∑ v : Fin 5, (Finset.univ.filter (graphK5MinusP4.Adj v)).card = 14 := by decide
  omega

/-- Fast boolean detector for a rainbow copy of `graphK5MinusP4` in `Pat5`. -/
def patHasK5MinusP4Bool (p : Pat5) : Bool :=
  if !(6 ≤ p.e6 || 6 ≤ p.e7 || 6 ≤ p.e8 || 6 ≤ p.e9) then false
  else
    allVPerms5.any fun (v0, v1, v2, v3, v4) =>
      let c01 := p.edge v0 v1; let c02 := p.edge v0 v2; let c03 := p.edge v0 v3
      let c12 := p.edge v1 v2; let c13 := p.edge v1 v3
      let c24 := p.edge v2 v4; let c34 := p.edge v3 v4
      c01 != c02 && c01 != c03 && c01 != c12 && c01 != c13 && c01 != c24 && c01 != c34 &&
      c02 != c03 && c02 != c12 && c02 != c13 && c02 != c24 && c02 != c34 &&
      c03 != c12 && c03 != c13 && c03 != c24 && c03 != c34 &&
      c12 != c13 && c12 != c24 && c12 != c34 &&
      c13 != c24 && c13 != c34 &&
      c24 != c34

lemma patHasK5MinusP4_of_bool {p : Pat5} (h : patHasK5MinusP4Bool p = true) :
    p.HasRainbow graphK5MinusP4 := by
  unfold patHasK5MinusP4Bool at h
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
    let fn : Fin 5 → Fin 5 := fun i => match i with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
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
    have hcls : ∀ a b : Fin 5, graphK5MinusP4.Adj a b →
        (s(a, b) = s(0, 1) ∧ p.edge (fn a) (fn b) = p.edge v0 v1) ∨
        (s(a, b) = s(0, 2) ∧ p.edge (fn a) (fn b) = p.edge v0 v2) ∨
        (s(a, b) = s(0, 3) ∧ p.edge (fn a) (fn b) = p.edge v0 v3) ∨
        (s(a, b) = s(1, 2) ∧ p.edge (fn a) (fn b) = p.edge v1 v2) ∨
        (s(a, b) = s(1, 3) ∧ p.edge (fn a) (fn b) = p.edge v1 v3) ∨
        (s(a, b) = s(2, 4) ∧ p.edge (fn a) (fn b) = p.edge v2 v4) ∨
        (s(a, b) = s(3, 4) ∧ p.edge (fn a) (fn b) = p.edge v3 v4) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [graphK5MinusP4, graphOfEdges, mkGraph, adjOfEdges] at hab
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

/-- Number of monochromatic triangles among the 10 triangles of `p : Pat5`. -/
def monoCount10 (p : Pat5) : ℕ :=
  (if p.e0 == p.e1 && p.e0 == p.e4 then 1 else 0) +
  (if p.e0 == p.e2 && p.e0 == p.e5 then 1 else 0) +
  (if p.e0 == p.e3 && p.e0 == p.e6 then 1 else 0) +
  (if p.e1 == p.e2 && p.e1 == p.e7 then 1 else 0) +
  (if p.e1 == p.e3 && p.e1 == p.e8 then 1 else 0) +
  (if p.e2 == p.e3 && p.e2 == p.e9 then 1 else 0) +
  (if p.e4 == p.e5 && p.e4 == p.e7 then 1 else 0) +
  (if p.e4 == p.e6 && p.e4 == p.e8 then 1 else 0) +
  (if p.e5 == p.e6 && p.e5 == p.e9 then 1 else 0) +
  (if p.e7 == p.e8 && p.e7 == p.e9 then 1 else 0)

lemma card_U5_eq {n : ℕ} (hn5 : 5 ≤ n) :
    ((U5 n).card : ℤ) = (n : ℤ) * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
  let U3 := orderedTriples n
  let rem2 (p : Fin n × Fin n × Fin n) : Finset (Fin n × Fin n) :=
    (Finset.univ.filter (fun x => x ≠ p.1 ∧ x ≠ p.2.1 ∧ x ≠ p.2.2)).offDiag
  have hbij : (U5 n).card = ∑ p ∈ U3, (rem2 p).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun u _ => ⟨(u 0, u 1, u 2), (u 3, u 4)⟩) ?_ ?_ ?_
    · intro u hu
      rw [U5, mem_filter] at hu
      rw [Finset.mem_sigma, Finset.mem_offDiag]
      refine ⟨mem_filter.mpr ⟨mem_univ _, hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide)⟩,
              ⟨mem_filter.mpr ⟨mem_univ _, hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide)⟩,
               mem_filter.mpr ⟨mem_univ _, hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide)⟩,
               hu.2.ne (by decide)⟩⟩
    · intro u1 _ u2 _ h
      have h1' := congrArg Sigma.fst h
      have h2' := congrArg Sigma.snd h
      funext i; fin_cases i
      · exact congrArg Prod.fst h1'
      · exact congrArg (fun p => p.2.1) h1'
      · exact congrArg (fun p => p.2.2) h1'
      · exact congrArg Prod.fst h2'
      · exact congrArg Prod.snd h2'
    · intro ⟨⟨a, b, d⟩, ⟨x, y⟩⟩ hmem
      rw [Finset.mem_sigma, Finset.mem_offDiag] at hmem
      rcases mem_filter.mp hmem.1 with ⟨_, hab, had, hbd⟩
      rcases mem_filter.mp hmem.2.1 with ⟨_, hxa, hxb, hxd⟩
      rcases mem_filter.mp hmem.2.2.1 with ⟨_, hya, hyb, hyd⟩
      have hxy := hmem.2.2.2
      let u : Fin 5 → Fin n := fun i => match i with | 0 => a | 1 => b | 2 => d | 3 => x | 4 => y
      have hu_inj : Function.Injective u := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp only [u] at hij
        all_goals
          first | rfl | exact (hab hij).elim | exact (hab hij.symm).elim
                | exact (had hij).elim | exact (had hij.symm).elim
                | exact (hbd hij).elim | exact (hbd hij.symm).elim
                | exact (hxa hij).elim | exact (hxa hij.symm).elim
                | exact (hxb hij).elim | exact (hxb hij.symm).elim
                | exact (hxd hij).elim | exact (hxd hij.symm).elim
                | exact (hya hij).elim | exact (hya hij.symm).elim
                | exact (hyb hij).elim | exact (hyb hij.symm).elim
                | exact (hyd hij).elim | exact (hyd hij.symm).elim
                | exact (hxy hij).elim | exact (hxy hij.symm).elim
      exact ⟨u, mem_filter.mpr ⟨mem_univ _, hu_inj⟩, rfl⟩
  have hrem2 : ∀ p ∈ U3, (rem2 p).card = (n - 3) * (n - 4) := by
    intro ⟨a, b, d⟩ hp
    rcases mem_filter.mp hp with ⟨_, hab, had, hbd⟩
    let S := Finset.univ.filter (fun x : Fin n => x ≠ a ∧ x ≠ b ∧ x ≠ d)
    have hS : S = Finset.univ \ ({a, b, d} : Finset (Fin n)) := by ext x; simp [S, not_or]
    have h3 : ({a, b, d} : Finset (Fin n)).card = 3 := by simp [hab, had, hbd]
    have hSc : S.card = n - 3 := by
      rw [hS]
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({a, b, d} : Finset (Fin n)))
      rw [Finset.card_univ, Fintype.card_fin, h3] at this; omega
    change S.offDiag.card = (n - 3) * (n - 4)
    rw [Finset.offDiag_card, hSc, ← Nat.mul_sub_one, show n - 3 - 1 = n - 4 by omega]
  have hU3 : U3.card = n * (n - 1) * (n - 2) := by
    have h1 : U3 = Finset.univ.biUnion (fun u : Fin n =>
        (Finset.univ.erase u).biUnion (fun v =>
          ((Finset.univ.erase u).erase v).image (fun w => (u, v, w)))) := by
      ext ⟨u, v, w⟩
      simp only [U3, orderedTriples, mem_filter, mem_univ, true_and, mem_biUnion, mem_erase,
        mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨huv, huw, hvw⟩
        exact ⟨u, v, ⟨huv.symm, trivial⟩, w, ⟨hvw.symm, huw.symm, trivial⟩, rfl, rfl, rfl⟩
      · rintro ⟨u', v', ⟨hv'u', _⟩, w', ⟨hw'v', hw'u', _⟩, rfl, rfl, rfl⟩
        exact ⟨hv'u'.symm, hw'u'.symm, hw'v'.symm⟩
    rw [h1, Finset.card_biUnion]
    · have hinner : ∀ u : Fin n,
          ((Finset.univ.erase u).biUnion (fun v =>
            ((Finset.univ.erase u).erase v).image (fun w => (u, v, w)))).card = (n - 1) * (n - 2) := by
        intro u
        rw [Finset.card_biUnion]
        · have hterm : ∀ v ∈ Finset.univ.erase u,
              (((Finset.univ.erase u).erase v).image (fun w => (u, v, w))).card = n - 2 := by
            intro v hv
            rw [Finset.card_image_of_injective]
            · rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (Finset.mem_univ u),
                Finset.card_univ, Fintype.card_fin]; omega
            · intro w₁ w₂ heq; exact (Prod.mk.inj (Prod.mk.inj heq).2).2
          rw [Finset.sum_congr rfl hterm, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        · intro v₁ _ v₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
      rw [Finset.sum_congr rfl (fun u _ => hinner u), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_assoc]
    · intro u₁ _ u₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_biUnion.mp hp1 with ⟨_, _, h1'⟩
      rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp hp2 with ⟨_, _, h2'⟩
      rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [Finset.sum_congr rfl hrem2, Finset.sum_const, smul_eq_mul, hU3] at hbij
  rw [hbij]
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega]
  ring

private lemma sum_U5_base_tri {n m t : ℕ} (c : BalancedColoring n m t) (hn5 : 5 ≤ n) :
    ∑ u ∈ U5 n, (if c.color (u 0) (u 1) = c.color (u 0) (u 2) ∧
                     c.color (u 0) (u 1) = c.color (u 1) (u 2) then (1 : ℤ) else 0) =
      ((n : ℤ) - 3) * ((n : ℤ) - 4) * (orderedMonoTri c : ℤ) := by
  let U3 := orderedTriples n
  let rem2 (p : Fin n × Fin n × Fin n) : Finset (Fin n × Fin n) :=
    (Finset.univ.filter (fun x => x ≠ p.1 ∧ x ≠ p.2.1 ∧ x ≠ p.2.2)).offDiag
  have hsplit : ∑ u ∈ U5 n, (if c.color (u 0) (u 1) = c.color (u 0) (u 2) ∧
                                c.color (u 0) (u 1) = c.color (u 1) (u 2) then (1 : ℤ) else 0) =
      ∑ p ∈ U3, ∑ _xy ∈ rem2 p,
        (if c.color p.1 p.2.1 = c.color p.1 p.2.2 ∧
            c.color p.1 p.2.1 = c.color p.2.1 p.2.2 then (1 : ℤ) else 0) := by
    rw [Finset.sum_sigma' U3 rem2]
    refine Finset.sum_nbij (fun u => ⟨(u 0, u 1, u 2), (u 3, u 4)⟩) ?_ ?_ ?_ ?_
    · intro u hu
      rw [U5, mem_filter] at hu
      rw [Finset.mem_sigma, Finset.mem_offDiag]
      refine ⟨mem_filter.mpr ⟨mem_univ _, hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide)⟩,
              ⟨mem_filter.mpr ⟨mem_univ _, hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide)⟩,
               mem_filter.mpr ⟨mem_univ _, hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide)⟩,
               hu.2.ne (by decide)⟩⟩
    · intro u1 _ u2 _ h
      have h1' := congrArg Sigma.fst h
      have h2' := congrArg Sigma.snd h
      funext i; fin_cases i
      · exact congrArg Prod.fst h1'
      · exact congrArg (fun p => p.2.1) h1'
      · exact congrArg (fun p => p.2.2) h1'
      · exact congrArg Prod.fst h2'
      · exact congrArg Prod.snd h2'
    · intro ⟨⟨a, b, d⟩, ⟨x, y⟩⟩ hmem
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_offDiag] at hmem
      rcases mem_filter.mp hmem.1 with ⟨_, hab, had, hbd⟩
      rcases mem_filter.mp hmem.2.1 with ⟨_, hxa, hxb, hxd⟩
      rcases mem_filter.mp hmem.2.2.1 with ⟨_, hya, hyb, hyd⟩
      have hxy := hmem.2.2.2
      let u : Fin 5 → Fin n := fun i => match i with | 0 => a | 1 => b | 2 => d | 3 => x | 4 => y
      have hu_inj : Function.Injective u := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp only [u] at hij
        all_goals
          first | rfl | exact (hab hij).elim | exact (hab hij.symm).elim
                | exact (had hij).elim | exact (had hij.symm).elim
                | exact (hbd hij).elim | exact (hbd hij.symm).elim
                | exact (hxa hij).elim | exact (hxa hij.symm).elim
                | exact (hxb hij).elim | exact (hxb hij.symm).elim
                | exact (hxd hij).elim | exact (hxd hij.symm).elim
                | exact (hya hij).elim | exact (hya hij.symm).elim
                | exact (hyb hij).elim | exact (hyb hij.symm).elim
                | exact (hyd hij).elim | exact (hyd hij.symm).elim
                | exact (hxy hij).elim | exact (hxy hij.symm).elim
      exact ⟨u, Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hu_inj⟩), rfl⟩
    · intro _ _; rfl
  have hrem2 : ∀ p ∈ U3, (rem2 p).card = (n - 3) * (n - 4) := by
    intro ⟨a, b, d⟩ hp
    rcases mem_filter.mp hp with ⟨_, hab, had, hbd⟩
    let S := Finset.univ.filter (fun x : Fin n => x ≠ a ∧ x ≠ b ∧ x ≠ d)
    have hS : S = Finset.univ \ ({a, b, d} : Finset (Fin n)) := by ext x; simp [S, not_or]
    have h3 : ({a, b, d} : Finset (Fin n)).card = 3 := by simp [hab, had, hbd]
    have hSc : S.card = n - 3 := by
      rw [hS]
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({a, b, d} : Finset (Fin n)))
      rw [Finset.card_univ, Fintype.card_fin, h3] at this; omega
    change S.offDiag.card = (n - 3) * (n - 4)
    rw [Finset.offDiag_card, hSc, ← Nat.mul_sub_one, show n - 3 - 1 = n - 4 by omega]
  rw [hsplit]
  have hconst : ∑ p ∈ U3, ∑ _xy ∈ rem2 p,
      (if c.color p.1 p.2.1 = c.color p.1 p.2.2 ∧
          c.color p.1 p.2.1 = c.color p.2.1 p.2.2 then (1 : ℤ) else 0) =
      (((n : ℤ) - 3) * ((n : ℤ) - 4)) *
        ∑ p ∈ U3, (if c.color p.1 p.2.1 = c.color p.1 p.2.2 ∧
                       c.color p.1 p.2.1 = c.color p.2.1 p.2.2 then (1 : ℤ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_const, hrem2 p hp, nsmul_eq_mul]
    have hmul : (((n - 3) * (n - 4) : ℕ) : ℤ) = ((n : ℤ) - 3) * ((n : ℤ) - 4) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp only [Nat.cast_ofNat]
    rw [hmul]
  rw [hconst]
  congr 1
  unfold orderedMonoTri U3
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma sum_U5_one_tri {n m t : ℕ} (c : BalancedColoring n m t) (hn5 : 5 ≤ n)
    (i j k x y : Fin 5) (hnd : [i, j, k, x, y].Nodup) :
    ∑ u ∈ U5 n, (if (extractPat5 c u).edge i j = (extractPat5 c u).edge i k ∧
                     (extractPat5 c u).edge i j = (extractPat5 c u).edge j k
                 then (1 : ℤ) else 0) =
      ((n : ℤ) - 3) * ((n : ℤ) - 4) * (orderedMonoTri c : ℤ) := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd'
  rcases hnd' with ⟨⟨hij, hik, _, _⟩, ⟨hjk, _, _⟩, _, _⟩
  have h1 : ∀ u ∈ U5 n,
      (if (extractPat5 c u).edge i j = (extractPat5 c u).edge i k ∧
          (extractPat5 c u).edge i j = (extractPat5 c u).edge j k then (1 : ℤ) else 0) =
      (if c.color (u i) (u j) = c.color (u i) (u k) ∧
          c.color (u i) (u j) = c.color (u j) (u k) then (1 : ℤ) else 0) := by
    intro u _
    rw [extractPat5_edge c u hij, extractPat5_edge c u hik, extractPat5_edge c u hjk]
    simp only [Fin.ext_iff]
  rw [Finset.sum_congr rfl h1]
  let π : Equiv.Perm (Fin 5) := vpToPerm (i, j, k, x, y) hnd
  rw [← sum_U5_comp π.symm]
  have hrew : ∀ u : Fin 5 → Fin n,
      (if c.color ((u ∘ π.symm) i) ((u ∘ π.symm) j) = c.color ((u ∘ π.symm) i) ((u ∘ π.symm) k) ∧
          c.color ((u ∘ π.symm) i) ((u ∘ π.symm) j) = c.color ((u ∘ π.symm) j) ((u ∘ π.symm) k)
       then (1 : ℤ) else 0) =
      (if c.color (u 0) (u 1) = c.color (u 0) (u 2) ∧
          c.color (u 0) (u 1) = c.color (u 1) (u 2) then (1 : ℤ) else 0) := by
    intro u
    have h0 : vpToPerm (i, j, k, x, y) hnd 0 = i := rfl
    have h1' : vpToPerm (i, j, k, x, y) hnd 1 = j := rfl
    have h2' : vpToPerm (i, j, k, x, y) hnd 2 = k := rfl
    have hi : π.symm i = 0 := by rw [← h0]; exact π.symm_apply_apply 0
    have hj : π.symm j = 1 := by rw [← h1']; exact π.symm_apply_apply 1
    have hk : π.symm k = 2 := by rw [← h2']; exact π.symm_apply_apply 2
    simp only [Function.comp_apply, hi, hj, hk]
  simp_rw [hrew]
  exact sum_U5_base_tri c hn5

private lemma cast_ite_tri (a b c : ℕ) :
    ((if (a == b && a == c) then 1 else 0 : ℕ) : ℤ) = if a = b ∧ a = c then 1 else 0 := by
  by_cases h1 : a = b <;> by_cases h2 : a = c <;> simp [h1, h2]

theorem sum_U5_monoCount10 {n m t : ℕ} (c : BalancedColoring n m t) (hn5 : 5 ≤ n) :
    ∑ u ∈ U5 n, (monoCount10 (extractPat5 c u) : ℤ) =
      10 * ((n : ℤ) - 3) * ((n : ℤ) - 4) * (orderedMonoTri c : ℤ) := by
  have hrew : ∀ u : Fin 5 → Fin n, (monoCount10 (extractPat5 c u) : ℤ) =
      let p := extractPat5 c u
      (if p.edge 0 1 = p.edge 0 2 ∧ p.edge 0 1 = p.edge 1 2 then (1 : ℤ) else 0) +
      (if p.edge 0 1 = p.edge 0 3 ∧ p.edge 0 1 = p.edge 1 3 then 1 else 0) +
      (if p.edge 0 1 = p.edge 0 4 ∧ p.edge 0 1 = p.edge 1 4 then 1 else 0) +
      (if p.edge 0 2 = p.edge 0 3 ∧ p.edge 0 2 = p.edge 2 3 then 1 else 0) +
      (if p.edge 0 2 = p.edge 0 4 ∧ p.edge 0 2 = p.edge 2 4 then 1 else 0) +
      (if p.edge 0 3 = p.edge 0 4 ∧ p.edge 0 3 = p.edge 3 4 then 1 else 0) +
      (if p.edge 1 2 = p.edge 1 3 ∧ p.edge 1 2 = p.edge 2 3 then 1 else 0) +
      (if p.edge 1 2 = p.edge 1 4 ∧ p.edge 1 2 = p.edge 2 4 then 1 else 0) +
      (if p.edge 1 3 = p.edge 1 4 ∧ p.edge 1 3 = p.edge 3 4 then 1 else 0) +
      (if p.edge 2 3 = p.edge 2 4 ∧ p.edge 2 3 = p.edge 3 4 then 1 else 0) := by
    intro u
    let p := extractPat5 c u
    have h01 : p.edge 0 1 = p.e0 := rfl
    have h02 : p.edge 0 2 = p.e1 := rfl
    have h03 : p.edge 0 3 = p.e2 := rfl
    have h04 : p.edge 0 4 = p.e3 := rfl
    have h12 : p.edge 1 2 = p.e4 := rfl
    have h13 : p.edge 1 3 = p.e5 := rfl
    have h14 : p.edge 1 4 = p.e6 := rfl
    have h23 : p.edge 2 3 = p.e7 := rfl
    have h24 : p.edge 2 4 = p.e8 := rfl
    have h34 : p.edge 3 4 = p.e9 := rfl
    dsimp only
    rw [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
    dsimp only [monoCount10, p]
    simp only [Nat.cast_add, cast_ite_tri]
  simp_rw [hrew, Finset.sum_add_distrib]
  have t0 := sum_U5_one_tri c hn5 0 1 2 3 4 (by decide)
  have t1 := sum_U5_one_tri c hn5 0 1 3 2 4 (by decide)
  have t2 := sum_U5_one_tri c hn5 0 1 4 2 3 (by decide)
  have t3 := sum_U5_one_tri c hn5 0 2 3 1 4 (by decide)
  have t4 := sum_U5_one_tri c hn5 0 2 4 1 3 (by decide)
  have t5 := sum_U5_one_tri c hn5 0 3 4 1 2 (by decide)
  have t6 := sum_U5_one_tri c hn5 1 2 3 0 4 (by decide)
  have t7 := sum_U5_one_tri c hn5 1 2 4 0 3 (by decide)
  have t8 := sum_U5_one_tri c hn5 1 3 4 0 2 (by decide)
  have t9 := sum_U5_one_tri c hn5 2 3 4 0 1 (by decide)
  linarith

/-! ### Section 2: General `v3` (`mono`, `bi`, `rain`) & `v1` Finite-Graph PSD Identities -/

def v3S5One (m : ℕ) (triMatch : Fin m → Fin m → Fin m → Equiv.Perm (Fin m) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)]
    (vCut : Fin m → Fin m → Fin m → ℤ) (q : Pat5) : ℤ :=
  if h : q.e0 < m ∧ q.e1 < m ∧ q.e4 < m ∧ q.e2 < m ∧ q.e5 < m ∧ q.e7 < m ∧
         q.e3 < m ∧ q.e6 < m ∧ q.e8 < m then
    ∑ φ : Equiv.Perm (Fin m),
      if triMatch ⟨q.e0, h.1⟩ ⟨q.e1, h.2.1⟩ ⟨q.e4, h.2.2.1⟩ φ then
        vCut (φ ⟨q.e2, h.2.2.2.1⟩) (φ ⟨q.e5, h.2.2.2.2.1⟩) (φ ⟨q.e7, h.2.2.2.2.2.1⟩) *
        vCut (φ ⟨q.e3, h.2.2.2.2.2.2.1⟩) (φ ⟨q.e6, h.2.2.2.2.2.2.2.1⟩) (φ ⟨q.e8, h.2.2.2.2.2.2.2.2⟩)
      else 0
  else 0

def v3D4One (m : ℕ) (triMatch : Fin m → Fin m → Fin m → Equiv.Perm (Fin m) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)]
    (vCut : Fin m → Fin m → Fin m → ℤ) (q : Pat5) : ℤ :=
  if h : q.e0 < m ∧ q.e1 < m ∧ q.e4 < m ∧ q.e2 < m ∧ q.e5 < m ∧ q.e7 < m then
    ∑ φ : Equiv.Perm (Fin m),
      if triMatch ⟨q.e0, h.1⟩ ⟨q.e1, h.2.1⟩ ⟨q.e4, h.2.2.1⟩ φ then
        (vCut (φ ⟨q.e2, h.2.2.2.1⟩) (φ ⟨q.e5, h.2.2.2.2.1⟩) (φ ⟨q.e7, h.2.2.2.2.2⟩)) ^ 2
      else 0
  else 0

def v3S5Raw (m : ℕ) (triMatch : Fin m → Fin m → Fin m → Equiv.Perm (Fin m) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)]
    (vCut : Fin m → Fin m → Fin m → ℤ) (p : Pat5) : ℤ :=
  ∑ π : Equiv.Perm (Fin 5), v3S5One m triMatch vCut (permPat5 π p)

def v3D4Raw (m : ℕ) (triMatch : Fin m → Fin m → Fin m → Equiv.Perm (Fin m) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)]
    (vCut : Fin m → Fin m → Fin m → ℤ) (p : Pat5) : ℤ :=
  ∑ π : Equiv.Perm (Fin 5), v3D4One m triMatch vCut (permPat5 π p)

/-- **Exact General `v3`-Block PSD Inequality** (covers `mono`, `bi`, `rain` for ALL `m`!). -/
theorem sum_v3_psd_nonneg {n m t : ℕ} (c : BalancedColoring n m t) (hn5 : 5 ≤ n)
    (triMatch : Fin m → Fin m → Fin m → Equiv.Perm (Fin m) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)]
    (vCut : Fin m → Fin m → Fin m → ℤ) :
    0 ≤ ∑ u ∈ U5 n, ((n - 4 : ℤ) * v3S5Raw m triMatch vCut (extractPat5 c u) +
                     v3D4Raw m triMatch vCut (extractPat5 c u)) := by
  have hsingle : 0 ≤ ∑ u ∈ U5 n, ((n - 4 : ℤ) * v3S5One m triMatch vCut (extractPat5 c u) +
                                  v3D4One m triMatch vCut (extractPat5 c u)) := by
    let U3 := (Finset.univ : Finset (Fin 3 → Fin n)).filter (fun w => Function.Injective w)
    let rem3 (w : Fin 3 → Fin n) : Finset (Fin n) :=
      Finset.univ.filter (fun x => x ≠ w 0 ∧ x ≠ w 1 ∧ x ≠ w 2)
    let combine3 (w : Fin 3 → Fin n) (x y : Fin n) : Fin 5 → Fin n := fun i =>
      match i with | 0 => w 0 | 1 => w 1 | 2 => w 2 | 3 => x | 4 => y
    have hsplit : ∑ u ∈ U5 n, ((n - 4 : ℤ) * v3S5One m triMatch vCut (extractPat5 c u) +
                               v3D4One m triMatch vCut (extractPat5 c u)) =
        ∑ w ∈ U3, ∑ x ∈ rem3 w, ∑ y ∈ (rem3 w).erase x,
          ((n - 4 : ℤ) * v3S5One m triMatch vCut (extractPat5 c (combine3 w x y)) +
           v3D4One m triMatch vCut (extractPat5 c (combine3 w x y))) := by
      have hsig : ∀ w : Fin 3 → Fin n,
          ∑ x ∈ rem3 w, ∑ y ∈ (rem3 w).erase x,
            ((n - 4 : ℤ) * v3S5One m triMatch vCut (extractPat5 c (combine3 w x y)) +
             v3D4One m triMatch vCut (extractPat5 c (combine3 w x y))) =
          ∑ xy ∈ (rem3 w).offDiag,
            ((n - 4 : ℤ) * v3S5One m triMatch vCut (extractPat5 c (combine3 w xy.1 xy.2)) +
             v3D4One m triMatch vCut (extractPat5 c (combine3 w xy.1 xy.2))) := by
        intro w
        rw [Finset.sum_sigma' (rem3 w) (fun x => (rem3 w).erase x) (fun x y =>
          (n - 4 : ℤ) * v3S5One m triMatch vCut (extractPat5 c (combine3 w x y)) +
          v3D4One m triMatch vCut (extractPat5 c (combine3 w x y)))]
        refine Finset.sum_nbij (fun p => (p.1, p.2)) ?_ ?_ ?_ ?_
        · intro ⟨x, y⟩ hp
          rw [Finset.mem_sigma, Finset.mem_erase] at hp
          exact Finset.mem_offDiag.mpr ⟨hp.1, hp.2.2, hp.2.1.symm⟩
        · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
        · intro ⟨x, y⟩ hxy
          rw [Finset.mem_coe, Finset.mem_offDiag] at hxy
          exact ⟨⟨x, y⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨hxy.1, Finset.mem_erase.mpr ⟨hxy.2.2.symm, hxy.2.1⟩⟩), rfl⟩
        · intro _ _; rfl
      simp_rw [hsig]
      conv_rhs =>
        rw [Finset.sum_sigma' U3 (fun w => (rem3 w).offDiag) (fun w xy =>
          (n - 4 : ℤ) * v3S5One m triMatch vCut (extractPat5 c (combine3 w xy.1 xy.2)) +
          v3D4One m triMatch vCut (extractPat5 c (combine3 w xy.1 xy.2)))]
      refine Finset.sum_nbij (fun u => ⟨fun i : Fin 3 => u ⟨i.val, by omega⟩, (u 3, u 4)⟩) ?_ ?_ ?_ ?_
      · intro u hu
        rw [U5, mem_filter] at hu
        rw [Finset.mem_sigma]
        refine ⟨mem_filter.mpr ⟨mem_univ _, fun i j h => Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) (hu.2 h))⟩,
                Finset.mem_offDiag.mpr ⟨?_, ?_, hu.2.ne (Fin.ne_of_val_ne (by simp))⟩⟩
        · exact mem_filter.mpr ⟨mem_univ _,
            hu.2.ne (Fin.ne_of_val_ne (by simp)),
            hu.2.ne (Fin.ne_of_val_ne (by simp)),
            hu.2.ne (Fin.ne_of_val_ne (by simp))⟩
        · exact mem_filter.mpr ⟨mem_univ _,
            hu.2.ne (Fin.ne_of_val_ne (by simp)),
            hu.2.ne (Fin.ne_of_val_ne (by simp)),
            hu.2.ne (Fin.ne_of_val_ne (by simp))⟩
      · intro u1 _ u2 _ h
        have h1 := congrArg Sigma.fst h
        have h2 := congrArg Sigma.snd h
        funext i; fin_cases i
        · exact congrFun h1 0
        · exact congrFun h1 1
        · exact congrFun h1 2
        · exact (Prod.mk.inj h2).1
        · exact (Prod.mk.inj h2).2
      · intro ⟨w, ⟨x, y⟩⟩ hmem
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_offDiag] at hmem
        rcases mem_filter.mp hmem.1 with ⟨_, hw⟩
        rcases mem_filter.mp hmem.2.1 with ⟨_, hx0, hx1, hx2⟩
        rcases mem_filter.mp hmem.2.2.1 with ⟨_, hy0, hy1, hy2⟩
        have hxy : x ≠ y := hmem.2.2.2
        have hcomb3_inj : Function.Injective (combine3 w x y) := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp only [combine3] at hij
          all_goals
            first | rfl | exact (hx0 hij).elim | exact (hx1 hij).elim | exact (hx2 hij).elim |
                    exact (hy0 hij).elim | exact (hy1 hij).elim | exact (hy2 hij).elim |
                    exact (hx0 hij.symm).elim | exact (hx1 hij.symm).elim | exact (hx2 hij.symm).elim |
                    exact (hy0 hij.symm).elim | exact (hy1 hij.symm).elim | exact (hy2 hij.symm).elim |
                    exact (hxy hij).elim | exact (hxy hij.symm).elim |
                    (have h' := hw hij; simp at h')
        refine ⟨combine3 w x y, Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hcomb3_inj⟩), ?_⟩
        refine Sigma.ext ?_ (heq_of_eq rfl)
        funext i; fin_cases i <;> rfl
      · intro u _
        have hcomb : combine3 (fun i : Fin 3 => u ⟨i.val, by omega⟩) (u 3) (u 4) = u := by
          funext i; fin_cases i <;> rfl
        rw [hcomb]
    rw [hsplit]
    refine Finset.sum_nonneg fun w hw => ?_
    rcases mem_filter.mp hw with ⟨_, hw_inj⟩
    have hrem3_card : (rem3 w).card = n - 3 := by
      have hset : rem3 w = Finset.univ \ ({w 0, w 1, w 2} : Finset (Fin n)) := by
        ext v; simp [rem3, not_or]
      have h3_card : ({w 0, w 1, w 2} : Finset (Fin n)).card = 3 := by
        simp [hw_inj.ne (show (0 : Fin 3) ≠ 1 by decide),
              hw_inj.ne (show (0 : Fin 3) ≠ 2 by decide),
              hw_inj.ne (show (1 : Fin 3) ≠ 2 by decide)]
      rw [hset]
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({w 0, w 1, w 2} : Finset (Fin n)))
      rw [Finset.card_univ, Fintype.card_fin, h3_card] at this
      omega
    let f (φ : Equiv.Perm (Fin m)) (x : Fin n) : ℤ :=
      vCut (φ (c.color (w 0) x)) (φ (c.color (w 1) x)) (φ (c.color (w 2) x))
    have hrew : ∀ x ∈ rem3 w, ∀ y ∈ (rem3 w).erase x,
        (n - 4 : ℤ) * v3S5One m triMatch vCut (extractPat5 c (combine3 w x y)) +
        v3D4One m triMatch vCut (extractPat5 c (combine3 w x y)) =
        ∑ φ : Equiv.Perm (Fin m),
          if triMatch (c.color (w 0) (w 1)) (c.color (w 0) (w 2)) (c.color (w 1) (w 2)) φ then
            (n - 4 : ℤ) * (f φ x * f φ y) + (f φ x) ^ 2
          else 0 := by
      intro x _ y _
      unfold v3S5One v3D4One extractPat5
      simp only [combine3, Fin.is_lt, and_self, ↓reduceDIte, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun φ _ => ?_
      split_ifs <;> simp [f]
    have hsum_eq : ∑ x ∈ rem3 w, ∑ y ∈ (rem3 w).erase x,
        ((n - 4 : ℤ) * v3S5One m triMatch vCut (extractPat5 c (combine3 w x y)) +
         v3D4One m triMatch vCut (extractPat5 c (combine3 w x y))) =
        ∑ φ : Equiv.Perm (Fin m),
          if triMatch (c.color (w 0) (w 1)) (c.color (w 0) (w 2)) (c.color (w 1) (w 2)) φ then
            (n - 4 : ℤ) * (∑ x ∈ rem3 w, f φ x) ^ 2
          else 0 := by
      calc ∑ x ∈ rem3 w, ∑ y ∈ (rem3 w).erase x,
              ((n - 4 : ℤ) * v3S5One m triMatch vCut (extractPat5 c (combine3 w x y)) +
               v3D4One m triMatch vCut (extractPat5 c (combine3 w x y)))
          = ∑ x ∈ rem3 w, ∑ y ∈ (rem3 w).erase x,
              ∑ φ : Equiv.Perm (Fin m),
                if triMatch (c.color (w 0) (w 1)) (c.color (w 0) (w 2)) (c.color (w 1) (w 2)) φ then
                  (n - 4 : ℤ) * (f φ x * f φ y) + (f φ x) ^ 2
                else 0 := by
            refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hrew x hx y hy
        _ = ∑ φ : Equiv.Perm (Fin m), ∑ x ∈ rem3 w, ∑ y ∈ (rem3 w).erase x,
              if triMatch (c.color (w 0) (w 1)) (c.color (w 0) (w 2)) (c.color (w 1) (w 2)) φ then
                (n - 4 : ℤ) * (f φ x * f φ y) + (f φ x) ^ 2
              else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun φ _ => ?_
            split_ifs with hφ
            · have hsq : (∑ x ∈ rem3 w, f φ x) ^ 2 =
                  ∑ x ∈ rem3 w, ∑ y ∈ (rem3 w).erase x, f φ x * f φ y +
                  ∑ x ∈ rem3 w, (f φ x) ^ 2 := by
                rw [sq, Finset.sum_mul_sum]
                have h1 : ∀ x ∈ rem3 w, ∑ y ∈ rem3 w, f φ x * f φ y =
                    (∑ y ∈ (rem3 w).erase x, f φ x * f φ y) + (f φ x) ^ 2 := by
                  intro x hx
                  rw [← Finset.add_sum_erase _ _ hx, sq, add_comm]
                rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
              rw [hsq, mul_add]
              have hdiag : ∑ x ∈ rem3 w, ∑ _y ∈ (rem3 w).erase x, (f φ x) ^ 2 =
                  (n - 4 : ℤ) * ∑ x ∈ rem3 w, (f φ x) ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [Finset.sum_const, Finset.card_erase_of_mem hx, hrem3_card, nsmul_eq_mul]
                have : ((n - 3 - 1 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
                rw [this]
              rw [← hdiag]
              simp only [Finset.mul_sum, Finset.sum_add_distrib]
            · simp
    rw [hsum_eq]
    refine Finset.sum_nonneg fun φ _ => ?_
    split_ifs
    · exact mul_nonneg (by omega) (sq_nonneg _)
    · exact le_refl 0
  calc (0 : ℤ) ≤ ∑ _π : Equiv.Perm (Fin 5), (0 : ℤ) := by simp
    _ ≤ ∑ π : Equiv.Perm (Fin 5), ∑ u ∈ U5 n,
          ((n - 4 : ℤ) * v3S5One m triMatch vCut (extractPat5 c (u ∘ π)) +
           v3D4One m triMatch vCut (extractPat5 c (u ∘ π))) := by
        refine Finset.sum_le_sum fun π _ => ?_
        rw [sum_U5_comp π (fun u =>
          (n - 4 : ℤ) * v3S5One m triMatch vCut (extractPat5 c u) +
          v3D4One m triMatch vCut (extractPat5 c u))]
        exact hsingle
    _ = ∑ u ∈ U5 n, ((n - 4 : ℤ) * v3S5Raw m triMatch vCut (extractPat5 c u) +
                     v3D4Raw m triMatch vCut (extractPat5 c u)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => by
          simp only [v3S5Raw, v3D4Raw, Finset.mul_sum, Finset.sum_add_distrib, extractPat5_comp]

/-- Single-permutation `v1` terms on `Pat5` (root `0`, pairs `(1,2)` and `(3,4)`). -/
def v1S5One (m : ℕ) (vCut : Fin m → Fin m → Fin m → ℤ) (q : Pat5) : ℤ :=
  if h : q.e0 < m ∧ q.e1 < m ∧ q.e4 < m ∧ q.e2 < m ∧ q.e3 < m ∧ q.e9 < m then
    ∑ φ : Equiv.Perm (Fin m),
      vCut (φ ⟨q.e0, h.1⟩) (φ ⟨q.e1, h.2.1⟩) (φ ⟨q.e4, h.2.2.1⟩) *
      vCut (φ ⟨q.e2, h.2.2.2.1⟩) (φ ⟨q.e3, h.2.2.2.2.1⟩) (φ ⟨q.e9, h.2.2.2.2.2⟩)
  else 0

def v1D4One (m : ℕ) (vCut : Fin m → Fin m → Fin m → ℤ) (q : Pat5) : ℤ :=
  if h : q.e0 < m ∧ q.e1 < m ∧ q.e4 < m ∧ q.e2 < m ∧ q.e5 < m then
    ∑ φ : Equiv.Perm (Fin m),
      vCut (φ ⟨q.e0, h.1⟩) (φ ⟨q.e1, h.2.1⟩) (φ ⟨q.e4, h.2.2.1⟩) *
      vCut (φ ⟨q.e0, h.1⟩) (φ ⟨q.e2, h.2.2.2.1⟩) (φ ⟨q.e5, h.2.2.2.2⟩)
  else 0

def v1D3One (m : ℕ) (vCut : Fin m → Fin m → Fin m → ℤ) (q : Pat5) : ℤ :=
  if h : q.e0 < m ∧ q.e1 < m ∧ q.e4 < m then
    ∑ φ : Equiv.Perm (Fin m),
      (vCut (φ ⟨q.e0, h.1⟩) (φ ⟨q.e1, h.2.1⟩) (φ ⟨q.e4, h.2.2⟩)) ^ 2
  else 0

def v1S5Raw (m : ℕ) (vCut : Fin m → Fin m → Fin m → ℤ) (p : Pat5) : ℤ :=
  ∑ π : Equiv.Perm (Fin 5), v1S5One m vCut (permPat5 π p)

def v1D4Raw (m : ℕ) (vCut : Fin m → Fin m → Fin m → ℤ) (p : Pat5) : ℤ :=
  ∑ π : Equiv.Perm (Fin 5), v1D4One m vCut (permPat5 π p)

def v1D3Raw (m : ℕ) (vCut : Fin m → Fin m → Fin m → ℤ) (p : Pat5) : ℤ :=
  ∑ π : Equiv.Perm (Fin 5), v1D3One m vCut (permPat5 π p)

/-- **Exact `v1`-Block Finite-Graph PSD Inequality** (Pure `sq_nonneg`, Zero Divisions!). -/
theorem sum_v1_psd_nonneg {n m t : ℕ} (c : BalancedColoring n m t) (hn5 : 5 ≤ n)
    (vCut : Fin m → Fin m → Fin m → ℤ)
    (hvsym : ∀ a b d : Fin m, vCut a b d = vCut b a d) :
    let n4 : ℤ := (n : ℤ) - 4
    let c32 : ℤ := (((n - 3) * (n - 4)) / 2 : ℕ)
    0 ≤ ∑ u ∈ U5 n, (n4 * c32 * v1S5Raw m vCut (extractPat5 c u) +
                     4 * c32 * v1D4Raw m vCut (extractPat5 c u) +
                     n4 * v1D3Raw m vCut (extractPat5 c u)) := by
  intro n4 c32
  have hc32_eq : 2 * c32 = ((n : ℤ) - 3) * n4 := by
    have heven : Even ((n - 3) * (n - 4)) := by
      rcases Nat.even_or_odd (n - 3) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n - 4), by rw [hk]; ring⟩
      · have h4 : n - 4 = 2 * k := by omega
        exact ⟨(n - 3) * k, by rw [h4]; ring⟩
    rcases heven with ⟨k, hk⟩
    have hdiv : (n - 3) * (n - 4) / 2 = k := by omega
    dsimp only [c32, n4]
    rw [hdiv]
    zify [show 3 ≤ n by omega, show 4 ≤ n by omega] at hk ⊢
    omega
  have hc32_nonneg : 0 ≤ c32 := by positivity
  have hn4_nonneg : 0 ≤ n4 := by dsimp only [n4]; omega
  have hsingle : 0 ≤ ∑ u ∈ U5 n,
      (n4 * c32 * v1S5One m vCut (extractPat5 c u) +
       4 * c32 * v1D4One m vCut (extractPat5 c u) +
       n4 * v1D3One m vCut (extractPat5 c u)) := by
    let rem1 (v0 : Fin n) : Finset (Fin n) := Finset.univ.erase v0
    let f (v0 : Fin n) (φ : Equiv.Perm (Fin m)) (x y : Fin n) : ℤ :=
      vCut (φ (c.color v0 x)) (φ (c.color v0 y)) (φ (c.color x y))
    have hfsym : ∀ v0 φ x y, f v0 φ x y = f v0 φ y x := fun v0 φ x y => by
      dsimp only [f]; rw [c.symm x y, hvsym]
    have hsq_nonneg : 0 ≤ ∑ v0 : Fin n, ∑ φ : Equiv.Perm (Fin m),
        n4 * c32 * (∑ xy ∈ (rem1 v0).offDiag, f v0 φ xy.1 xy.2) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg hn4_nonneg hc32_nonneg) (sq_nonneg _)
    have hexpand : ∀ v0 : Fin n, ∀ φ : Equiv.Perm (Fin m),
        (∑ xy ∈ (rem1 v0).offDiag, f v0 φ xy.1 xy.2) ^ 2 =
        ∑ p1 ∈ (rem1 v0).offDiag, ∑ p2 ∈ (rem1 v0).offDiag,
          (if p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2 then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0) +
        4 * ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z, ∑ y ∈ ((rem1 v0).erase z).erase x,
          f v0 φ z x * f v0 φ z y +
        2 * ∑ xy ∈ (rem1 v0).offDiag, (f v0 φ xy.1 xy.2) ^ 2 := by
      intro v0 φ
      rw [sq, Finset.sum_mul_sum]
      have hpart : ∀ p1 ∈ (rem1 v0).offDiag, ∑ p2 ∈ (rem1 v0).offDiag, f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 =
          ∑ p2 ∈ (rem1 v0).offDiag,
            ((if p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2 then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0) +
             (if p2.1 = p1.1 ∧ p2.2 ≠ p1.2 then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0) +
             (if p2.2 = p1.1 ∧ p2.1 ≠ p1.2 then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0) +
             (if p2.1 = p1.2 ∧ p2.2 ≠ p1.1 then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0) +
             (if p2.2 = p1.2 ∧ p2.1 ≠ p1.1 then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0) +
             (if (p2.1 = p1.1 ∧ p2.2 = p1.2) ∨ (p2.1 = p1.2 ∧ p2.2 = p1.1) then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0)) := by
        intro p1 hp1
        refine Finset.sum_congr rfl fun p2 hp2 => ?_
        have hne1 : p1.1 ≠ p1.2 := (Finset.mem_offDiag.mp hp1).2.2
        have hne2 : p2.1 ≠ p2.2 := (Finset.mem_offDiag.mp hp2).2.2
        by_cases h11 : p2.1 = p1.1 <;> by_cases h12 : p2.2 = p1.2 <;>
        by_cases h21 : p2.2 = p1.1 <;> by_cases h22 : p2.1 = p1.2
        all_goals
          first
            | exact (hne1 (h11.symm.trans h22)).elim
            | exact (hne1 (h21.symm.trans h12)).elim
            | exact (hne2 (h11.trans h21.symm)).elim
            | exact (hne2 (h22.trans h12.symm)).elim
            | simp [h11, h12, h21, h22, hne1, hne1.symm, Ne.symm]
      rw [Finset.sum_congr rfl hpart]
      simp only [Finset.sum_add_distrib]
      have hov1_1 : ∑ p1 ∈ (rem1 v0).offDiag, ∑ p2 ∈ (rem1 v0).offDiag,
          (if p2.1 = p1.1 ∧ p2.2 ≠ p1.2 then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0) =
          ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z, ∑ y ∈ ((rem1 v0).erase z).erase x, f v0 φ z x * f v0 φ z y := by
        have hL : ∑ p1 ∈ (rem1 v0).offDiag, ∑ p2 ∈ (rem1 v0).offDiag,
              (if p2.1 = p1.1 ∧ p2.2 ≠ p1.2 then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0) =
            ∑ p ∈ ((rem1 v0).offDiag ×ˢ (rem1 v0).offDiag).filter (fun p => p.2.1 = p.1.1 ∧ p.2.2 ≠ p.1.2),
              f v0 φ p.1.1 p.1.2 * f v0 φ p.2.1 p.2.2 := by
          rw [Finset.sum_filter, ← Finset.sum_product']
        have hsigR : ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z, ∑ y ∈ ((rem1 v0).erase z).erase x,
              f v0 φ z x * f v0 φ z y =
            ∑ s ∈ (rem1 v0).sigma (fun z => ((rem1 v0).erase z).sigma (fun x => ((rem1 v0).erase z).erase x)),
              f v0 φ s.1 s.2.1 * f v0 φ s.1 s.2.2 := by
          have h1 : ∀ z, ∑ x ∈ (rem1 v0).erase z, ∑ y ∈ ((rem1 v0).erase z).erase x,
                f v0 φ z x * f v0 φ z y =
              ∑ xy ∈ ((rem1 v0).erase z).sigma (fun x => ((rem1 v0).erase z).erase x),
                f v0 φ z xy.1 * f v0 φ z xy.2 := fun z => Finset.sum_sigma' _ _ _
          have h2 : ∑ z ∈ rem1 v0, ∑ xy ∈ ((rem1 v0).erase z).sigma (fun x => ((rem1 v0).erase z).erase x),
                f v0 φ z xy.1 * f v0 φ z xy.2 =
              ∑ s ∈ (rem1 v0).sigma (fun z => ((rem1 v0).erase z).sigma (fun x => ((rem1 v0).erase z).erase x)),
                f v0 φ s.1 s.2.1 * f v0 φ s.1 s.2.2 := Finset.sum_sigma' _ _ _
          exact (Finset.sum_congr rfl fun z _ => h1 z).trans h2
        rw [hL, hsigR]
        refine Finset.sum_nbij (fun p => ⟨p.1.1, ⟨p.1.2, p.2.2⟩⟩) ?_ ?_ ?_ ?_
        · intro p hp
          rw [mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_offDiag] at hp
          rcases hp with ⟨⟨⟨hz, hx, hzx⟩, ⟨_, hy, hzy⟩⟩, hz', hyx⟩
          exact Finset.mem_sigma.mpr ⟨hz, Finset.mem_sigma.mpr
            ⟨Finset.mem_erase.mpr ⟨hzx.symm, hx⟩,
             Finset.mem_erase.mpr ⟨hyx, Finset.mem_erase.mpr ⟨hz' ▸ hzy.symm, hy⟩⟩⟩⟩
        · intro p1 h1 p2 h2 h
          simp only [Finset.mem_coe, mem_filter] at h1 h2
          rcases p1 with ⟨⟨a1, b1⟩, c1, d1⟩
          rcases p2 with ⟨⟨a2, b2⟩, c2, d2⟩
          simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨rfl, hh⟩
          cases eq_of_heq hh
          dsimp only at h1 h2
          rw [h1.2.1, h2.2.1]
        · intro s hs
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_erase] at hs
          rcases hs with ⟨hz, ⟨hxz, hx⟩, ⟨hyx, hyz, hy⟩⟩
          exact ⟨((s.1, s.2.1), (s.1, s.2.2)), Finset.mem_coe.mpr (mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr ⟨hz, hx, hxz.symm⟩,
              Finset.mem_offDiag.mpr ⟨hz, hy, hyz.symm⟩⟩, rfl, hyx⟩), rfl⟩
        · intro p hp
          simp only [mem_filter] at hp
          dsimp only
          rw [hp.2.1]
      have hov1_2 : ∑ p1 ∈ (rem1 v0).offDiag, ∑ p2 ∈ (rem1 v0).offDiag,
          (if p2.2 = p1.1 ∧ p2.1 ≠ p1.2 then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0) =
          ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z, ∑ y ∈ ((rem1 v0).erase z).erase x, f v0 φ z x * f v0 φ z y := by
        have hs : ∀ p1 p2 : Fin n × Fin n,
            (if p2.2 = p1.1 ∧ p2.1 ≠ p1.2 then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0) =
            (if p2.2 = p1.1 ∧ p2.1 ≠ p1.2 then f v0 φ p1.1 p1.2 * f v0 φ p2.2 p2.1 else 0) := by
          intro p1 p2; rw [hfsym v0 φ p2.1 p2.2]
        simp_rw [hs]
        rw [← hov1_1]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        refine Finset.sum_nbij (fun p2 => (p2.2, p2.1)) ?_ ?_ ?_ ?_
        · intro p2 hp2; rw [Finset.mem_offDiag] at hp2 ⊢; exact ⟨hp2.2.1, hp2.1, hp2.2.2.symm⟩
        · intro a _ b _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · intro p2 hp2; rw [Finset.mem_coe, Finset.mem_offDiag] at hp2
          exact ⟨(p2.2, p2.1), Finset.mem_coe.mpr (Finset.mem_offDiag.mpr ⟨hp2.2.1, hp2.1, hp2.2.2.symm⟩), rfl⟩
        · intro _ _; rfl
      have hov1_3 : ∑ p1 ∈ (rem1 v0).offDiag, ∑ p2 ∈ (rem1 v0).offDiag,
          (if p2.1 = p1.2 ∧ p2.2 ≠ p1.1 then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0) =
          ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z, ∑ y ∈ ((rem1 v0).erase z).erase x, f v0 φ z x * f v0 φ z y := by
        have hs : ∀ p1 p2 : Fin n × Fin n,
            (if p2.1 = p1.2 ∧ p2.2 ≠ p1.1 then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0) =
            (if p2.1 = p1.2 ∧ p2.2 ≠ p1.1 then f v0 φ p1.2 p1.1 * f v0 φ p2.1 p2.2 else 0) := by
          intro p1 p2; rw [hfsym v0 φ p1.1 p1.2]
        simp_rw [hs]
        rw [← hov1_1]
        refine Finset.sum_nbij (fun p1 => (p1.2, p1.1)) ?_ ?_ ?_ ?_
        · intro p1 hp1; rw [Finset.mem_offDiag] at hp1 ⊢; exact ⟨hp1.2.1, hp1.1, hp1.2.2.symm⟩
        · intro a _ b _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · intro p1 hp1; rw [Finset.mem_coe, Finset.mem_offDiag] at hp1
          exact ⟨(p1.2, p1.1), Finset.mem_coe.mpr (Finset.mem_offDiag.mpr ⟨hp1.2.1, hp1.1, hp1.2.2.symm⟩), rfl⟩
        · intro _ _; rfl
      have hov1_4 : ∑ p1 ∈ (rem1 v0).offDiag, ∑ p2 ∈ (rem1 v0).offDiag,
          (if p2.2 = p1.2 ∧ p2.1 ≠ p1.1 then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0) =
          ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z, ∑ y ∈ ((rem1 v0).erase z).erase x, f v0 φ z x * f v0 φ z y := by
        have hs : ∀ p1 p2 : Fin n × Fin n,
            (if p2.2 = p1.2 ∧ p2.1 ≠ p1.1 then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0) =
            (if p2.2 = p1.2 ∧ p2.1 ≠ p1.1 then f v0 φ p1.2 p1.1 * f v0 φ p2.2 p2.1 else 0) := by
          intro p1 p2; rw [hfsym v0 φ p1.1 p1.2, hfsym v0 φ p2.1 p2.2]
        simp_rw [hs]
        rw [← hov1_1]
        refine Finset.sum_nbij (fun p1 => (p1.2, p1.1)) ?_ ?_ ?_ ?_
        · intro p1 hp1; rw [Finset.mem_offDiag] at hp1 ⊢; exact ⟨hp1.2.1, hp1.1, hp1.2.2.symm⟩
        · intro a _ b _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · intro p1 hp1; rw [Finset.mem_coe, Finset.mem_offDiag] at hp1
          exact ⟨(p1.2, p1.1), Finset.mem_coe.mpr (Finset.mem_offDiag.mpr ⟨hp1.2.1, hp1.1, hp1.2.2.symm⟩), rfl⟩
        · intro p1 _
          refine Finset.sum_nbij (fun p2 => (p2.2, p2.1)) ?_ ?_ ?_ ?_
          · intro p2 hp2; rw [Finset.mem_offDiag] at hp2 ⊢; exact ⟨hp2.2.1, hp2.1, hp2.2.2.symm⟩
          · intro a _ b _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
          · intro p2 hp2; rw [Finset.mem_coe, Finset.mem_offDiag] at hp2
            exact ⟨(p2.2, p2.1), Finset.mem_coe.mpr (Finset.mem_offDiag.mpr ⟨hp2.2.1, hp2.1, hp2.2.2.symm⟩), rfl⟩
          · intro _ _; rfl
      have hov2 : ∑ p1 ∈ (rem1 v0).offDiag, ∑ p2 ∈ (rem1 v0).offDiag,
          (if (p2.1 = p1.1 ∧ p2.2 = p1.2) ∨ (p2.1 = p1.2 ∧ p2.2 = p1.1) then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0) =
          2 * ∑ p1 ∈ (rem1 v0).offDiag, (f v0 φ p1.1 p1.2) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p1 hp1 => ?_
        have hne1 : p1.1 ≠ p1.2 := (Finset.mem_offDiag.mp hp1).2.2
        have h1m : p1 ∈ (rem1 v0).offDiag := hp1
        have h2m : (p1.2, p1.1) ∈ (rem1 v0).offDiag := by
          rw [Finset.mem_offDiag] at hp1 ⊢; exact ⟨hp1.2.1, hp1.1, hne1.symm⟩
        have hne_p : p1 ≠ (p1.2, p1.1) := fun h => hne1 (congrArg Prod.fst h)
        have hsum2 : ∑ p2 ∈ (rem1 v0).offDiag,
            (if (p2.1 = p1.1 ∧ p2.2 = p1.2) ∨ (p2.1 = p1.2 ∧ p2.2 = p1.1) then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0) =
            ∑ p2 ∈ ({p1, (p1.2, p1.1)} : Finset (Fin n × Fin n)), f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 := by
          rw [← Finset.sum_filter]
          congr 1; ext p2; simp only [mem_filter, mem_insert, mem_singleton, Prod.ext_iff]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · refine ⟨?_, Or.inl ⟨h1, h2⟩⟩
              rw [show p2 = p1 from Prod.ext h1 h2]; exact h1m
            · refine ⟨?_, Or.inr ⟨h1, h2⟩⟩
              rw [show p2 = (p1.2, p1.1) from Prod.ext h1 h2]; exact h2m
        rw [hsum2, Finset.sum_pair hne_p, hfsym v0 φ p1.2 p1.1]
        ring
      rw [hov1_1, hov1_2, hov1_3, hov1_4, hov2]
      ring
    have hp0 : ∑ v0 : Fin n, ∑ φ : Equiv.Perm (Fin m),
        n4 * c32 * (∑ p1 ∈ (rem1 v0).offDiag, ∑ p2 ∈ (rem1 v0).offDiag,
          (if p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2 then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0)) =
        ∑ u ∈ U5 n, n4 * c32 * v1S5One m vCut (extractPat5 c u) := by
      have hrew : ∀ v0 : Fin n, ∀ φ : Equiv.Perm (Fin m),
          (∑ p1 ∈ (rem1 v0).offDiag, ∑ p2 ∈ (rem1 v0).offDiag,
            (if p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2 then f v0 φ p1.1 p1.2 * f v0 φ p2.1 p2.2 else 0)) =
          ∑ p ∈ ((rem1 v0).offDiag ×ˢ (rem1 v0).offDiag).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2),
            f v0 φ p.1.1 p.1.2 * f v0 φ p.2.1 p.2.2 := by
        intro v0 φ; rw [Finset.sum_filter, ← Finset.sum_product']
      simp_rw [hrew]
      have hswap : ∑ v0 : Fin n, ∑ φ : Equiv.Perm (Fin m),
          n4 * c32 * ∑ p ∈ ((rem1 v0).offDiag ×ˢ (rem1 v0).offDiag).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2),
            f v0 φ p.1.1 p.1.2 * f v0 φ p.2.1 p.2.2 =
          ∑ v0 : Fin n, ∑ p ∈ ((rem1 v0).offDiag ×ˢ (rem1 v0).offDiag).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2),
            n4 * c32 * ∑ φ : Equiv.Perm (Fin m), f v0 φ p.1.1 p.1.2 * f v0 φ p.2.1 p.2.2 := by
        refine Finset.sum_congr rfl fun v0 _ => ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hswap, Finset.sum_sigma']
      refine Finset.sum_nbij (fun ⟨v0, p⟩ => fun i => match i with | 0 => v0 | 1 => p.1.1 | 2 => p.1.2 | 3 => p.2.1 | 4 => p.2.2) ?_ ?_ ?_ ?_
      · rintro ⟨v0, ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩⟩ hp
        rw [Finset.mem_sigma, mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_offDiag] at hp
        rcases hp.2 with ⟨⟨⟨hx1, hy1, h12⟩, ⟨hx2, hy2, h34⟩⟩, h13, h14, h23, h24⟩
        rw [mem_erase] at hx1 hy1 hx2 hy2
        rw [U5, mem_filter]
        refine ⟨mem_univ _, fun i j hij => ?_⟩
        fin_cases i <;> fin_cases j <;> simp only at hij
        all_goals
          first | rfl | exact (hx1.1 hij.symm).elim | exact (hy1.1 hij.symm).elim |
                  exact (hx2.1 hij.symm).elim | exact (hy2.1 hij.symm).elim |
                  exact (hx1.1 hij).elim | exact (hy1.1 hij).elim |
                  exact (hx2.1 hij).elim | exact (hy2.1 hij).elim |
                  exact (h12 hij).elim | exact (h12 hij.symm).elim |
                  exact (h34 hij).elim | exact (h34 hij.symm).elim |
                  exact (h13 hij).elim | exact (h13 hij.symm).elim |
                  exact (h14 hij).elim | exact (h14 hij.symm).elim |
                  exact (h23 hij).elim | exact (h23 hij.symm).elim |
                  exact (h24 hij).elim | exact (h24 hij.symm).elim
      · rintro ⟨v1, p1⟩ _ ⟨v2, p2⟩ _ h
        have hv : v1 = v2 := congrFun h 0
        have ha : p1.1.1 = p2.1.1 := congrFun h 1
        have hb : p1.1.2 = p2.1.2 := congrFun h 2
        have hc : p1.2.1 = p2.2.1 := congrFun h 3
        have hd : p1.2.2 = p2.2.2 := congrFun h 4
        subst hv
        congr 1; exact Prod.ext (Prod.ext ha hb) (Prod.ext hc hd)
      · intro u hu
        rw [Finset.mem_coe, U5, mem_filter] at hu
        refine ⟨⟨u 0, ((u 1, u 2), (u 3, u 4))⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr ⟨mem_erase.mpr ⟨hu.2.ne (by decide), mem_univ _⟩,
            mem_erase.mpr ⟨hu.2.ne (by decide), mem_univ _⟩, hu.2.ne (by decide)⟩,
           Finset.mem_offDiag.mpr ⟨mem_erase.mpr ⟨hu.2.ne (by decide), mem_univ _⟩,
            mem_erase.mpr ⟨hu.2.ne (by decide), mem_univ _⟩, hu.2.ne (by decide)⟩⟩,
           hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide)⟩⟩), ?_⟩
        funext i; fin_cases i <;> rfl
      · rintro ⟨v0, ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩⟩ _
        unfold v1S5One extractPat5
        simp only [Fin.is_lt, and_self, ↓reduceDIte, f]
    have hp1 : ∑ v0 : Fin n, ∑ φ : Equiv.Perm (Fin m),
        n4 * c32 * (4 * ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z, ∑ y ∈ ((rem1 v0).erase z).erase x,
          f v0 φ z x * f v0 φ z y) =
        ∑ u ∈ U5 n, 4 * c32 * v1D4One m vCut (extractPat5 c u) := by
      have hcomm : ∑ v0 : Fin n, ∑ φ : Equiv.Perm (Fin m),
          n4 * c32 * (4 * ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z, ∑ y ∈ ((rem1 v0).erase z).erase x,
            f v0 φ z x * f v0 φ z y) =
          4 * c32 * ∑ v0 : Fin n, ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z, ∑ y ∈ ((rem1 v0).erase z).erase x,
            n4 * ∑ φ : Equiv.Perm (Fin m), f v0 φ z x * f v0 φ z y := by
        have h1 : ∀ v0 : Fin n, ∑ φ : Equiv.Perm (Fin m),
            n4 * c32 * (4 * ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z, ∑ y ∈ ((rem1 v0).erase z).erase x,
              f v0 φ z x * f v0 φ z y) =
            4 * c32 * ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z, ∑ y ∈ ((rem1 v0).erase z).erase x,
              n4 * ∑ φ : Equiv.Perm (Fin m), f v0 φ z x * f v0 φ z y := by
          intro v0
          calc ∑ φ : Equiv.Perm (Fin m), n4 * c32 * (4 * ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z,
                ∑ y ∈ ((rem1 v0).erase z).erase x, f v0 φ z x * f v0 φ z y)
              = (4 * c32) * ∑ φ : Equiv.Perm (Fin m), ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z,
                  ∑ y ∈ ((rem1 v0).erase z).erase x, n4 * (f v0 φ z x * f v0 φ z y) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun φ _ => ?_
                  calc n4 * c32 * (4 * ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z,
                          ∑ y ∈ ((rem1 v0).erase z).erase x, f v0 φ z x * f v0 φ z y)
                      = (4 * c32) * (n4 * ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z,
                          ∑ y ∈ ((rem1 v0).erase z).erase x, f v0 φ z x * f v0 φ z y) := by ring
                    _ = _ := by
                        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
            _ = (4 * c32) * ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z, ∑ y ∈ ((rem1 v0).erase z).erase x,
                  n4 * ∑ φ : Equiv.Perm (Fin m), f v0 φ z x * f v0 φ z y := by
                  congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum]
        calc ∑ v0 : Fin n, ∑ φ : Equiv.Perm (Fin m), n4 * c32 * (4 * ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z,
                ∑ y ∈ ((rem1 v0).erase z).erase x, f v0 φ z x * f v0 φ z y)
            = ∑ v0 : Fin n, 4 * c32 * ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z,
                ∑ y ∈ ((rem1 v0).erase z).erase x, n4 * ∑ φ : Equiv.Perm (Fin m), f v0 φ z x * f v0 φ z y :=
              Finset.sum_congr rfl fun v0 _ => h1 v0
          _ = 4 * c32 * ∑ v0 : Fin n, ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z,
                ∑ y ∈ ((rem1 v0).erase z).erase x, n4 * ∑ φ : Equiv.Perm (Fin m), f v0 φ z x * f v0 φ z y := by
              rw [Finset.mul_sum]
      rw [hcomm]
      have hcard_w : ∀ v0 : Fin n, ∀ z ∈ rem1 v0, ∀ x ∈ (rem1 v0).erase z,
          ∀ y ∈ ((rem1 v0).erase z).erase x,
          ((((rem1 v0).erase z).erase x).erase y).card = n - 4 := by
        intro v0 z hz x hx y hy
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hz,
            Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
        omega
      have hinner : ∑ v0 : Fin n, ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z, ∑ y ∈ ((rem1 v0).erase z).erase x,
          n4 * ∑ φ : Equiv.Perm (Fin m), f v0 φ z x * f v0 φ z y =
          ∑ u ∈ U5 n, v1D4One m vCut (extractPat5 c u) := by
        let g : Fin n → Fin n → Fin n → Fin n → ℤ := fun v0 z x y =>
          ∑ φ : Equiv.Perm (Fin m), f v0 φ z x * f v0 φ z y
        have hrew_n4 : ∑ v0 : Fin n, ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z, ∑ y ∈ ((rem1 v0).erase z).erase x,
            n4 * g v0 z x y =
            ∑ v0 : Fin n, ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z, ∑ y ∈ ((rem1 v0).erase z).erase x,
              ∑ _w ∈ (((rem1 v0).erase z).erase x).erase y, g v0 z x y := by
          refine Finset.sum_congr rfl fun v0 _ => Finset.sum_congr rfl fun z hz =>
            Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
          rw [Finset.sum_const, hcard_w v0 z hz x hx y hy, nsmul_eq_mul]
          have : ((n - 4 : ℕ) : ℤ) = n4 := by dsimp [n4]; omega
          rw [this]
        change (∑ v0 : Fin n, ∑ z ∈ rem1 v0, ∑ x ∈ (rem1 v0).erase z, ∑ y ∈ ((rem1 v0).erase z).erase x,
            n4 * g v0 z x y) = _
        rw [hrew_n4]
        have hsig_w : ∀ v0 z x,
            ∑ y ∈ ((rem1 v0).erase z).erase x, ∑ _w ∈ (((rem1 v0).erase z).erase x).erase y, g v0 z x y =
            ∑ yw ∈ (((rem1 v0).erase z).erase x).sigma (fun y => (((rem1 v0).erase z).erase x).erase y),
              g v0 z x yw.1 := fun v0 z x => Finset.sum_sigma' _ _ _
        simp_rw [hsig_w]
        have hsig_x : ∀ v0 z,
            ∑ x ∈ (rem1 v0).erase z, ∑ yw ∈ (((rem1 v0).erase z).erase x).sigma
                (fun y => (((rem1 v0).erase z).erase x).erase y), g v0 z x yw.1 =
            ∑ xyw ∈ ((rem1 v0).erase z).sigma (fun x => (((rem1 v0).erase z).erase x).sigma
                (fun y => (((rem1 v0).erase z).erase x).erase y)), g v0 z xyw.1 xyw.2.1 :=
          fun v0 z => Finset.sum_sigma' _ _ _
        simp_rw [hsig_x]
        have hsig_z : ∀ v0,
            ∑ z ∈ rem1 v0, ∑ xyw ∈ ((rem1 v0).erase z).sigma (fun x => (((rem1 v0).erase z).erase x).sigma
                (fun y => (((rem1 v0).erase z).erase x).erase y)), g v0 z xyw.1 xyw.2.1 =
            ∑ zxyw ∈ (rem1 v0).sigma (fun z => ((rem1 v0).erase z).sigma (fun x =>
                (((rem1 v0).erase z).erase x).sigma (fun y => (((rem1 v0).erase z).erase x).erase y))),
              g v0 zxyw.1 zxyw.2.1 zxyw.2.2.1 := fun v0 => Finset.sum_sigma' _ _ _
        simp_rw [hsig_z]
        rw [Finset.sum_sigma']
        refine Finset.sum_nbij (fun ⟨v0, ⟨z, ⟨x, ⟨y, w⟩⟩⟩⟩ => fun i =>
            match i with | 0 => v0 | 1 => z | 2 => x | 3 => y | 4 => w) ?_ ?_ ?_ ?_
        · rintro ⟨v0, ⟨z, ⟨x, ⟨y, w⟩⟩⟩⟩ hp
          simp only [Finset.mem_sigma, mem_erase, mem_univ, true_and, and_true, rem1] at hp
          rcases hp with ⟨hz0, ⟨hxz, hx0⟩, ⟨hyx, hyz, hy0⟩, ⟨hwy, hwx, hwz, hw0⟩⟩
          rw [U5, mem_filter]
          refine ⟨mem_univ _, fun i j hij => ?_⟩
          fin_cases i <;> fin_cases j <;> simp only at hij
          all_goals
            first | rfl
                  | exact (hz0 hij.symm).elim | exact (hz0 hij).elim
                  | exact (hx0 hij.symm).elim | exact (hx0 hij).elim
                  | exact (hy0 hij.symm).elim | exact (hy0 hij).elim
                  | exact (hw0 hij.symm).elim | exact (hw0 hij).elim
                  | exact (hxz hij.symm).elim | exact (hxz hij).elim
                  | exact (hyz hij.symm).elim | exact (hyz hij).elim
                  | exact (hwz hij.symm).elim | exact (hwz hij).elim
                  | exact (hyx hij.symm).elim | exact (hyx hij).elim
                  | exact (hwx hij.symm).elim | exact (hwx hij).elim
                  | exact (hwy hij.symm).elim | exact (hwy hij).elim
        · rintro ⟨v1, ⟨z1, ⟨x1, ⟨y1, w1⟩⟩⟩⟩ _ ⟨v2, ⟨z2, ⟨x2, ⟨y2, w2⟩⟩⟩⟩ _ h
          have hv : v1 = v2 := congrFun h 0
          have hz : z1 = z2 := congrFun h 1
          have hx : x1 = x2 := congrFun h 2
          have hy : y1 = y2 := congrFun h 3
          have hw : w1 = w2 := congrFun h 4
          subst hv hz hx hy hw; rfl
        · intro u hu
          rw [Finset.mem_coe, U5, mem_filter] at hu
          refine ⟨⟨u 0, ⟨u 1, ⟨u 2, ⟨u 3, u 4⟩⟩⟩⟩, Finset.mem_coe.mpr ?_, ?_⟩
          · simp only [Finset.mem_sigma, mem_univ, mem_erase, true_and, and_true, rem1]
            exact ⟨hu.2.ne (by decide), ⟨hu.2.ne (by decide), hu.2.ne (by decide)⟩,
              ⟨hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide)⟩,
              ⟨hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide)⟩⟩
          · funext i; fin_cases i <;> rfl
        · rintro ⟨v0, ⟨z, ⟨x, ⟨y, w⟩⟩⟩⟩ _
          unfold v1D4One extractPat5
          simp only [Fin.is_lt, and_self, ↓reduceDIte, g, f]
      rw [hinner, Finset.mul_sum]
    have hp2 : ∑ v0 : Fin n, ∑ φ : Equiv.Perm (Fin m),
        n4 * c32 * (2 * ∑ xy ∈ (rem1 v0).offDiag, (f v0 φ xy.1 xy.2) ^ 2) =
        ∑ u ∈ U5 n, n4 * v1D3One m vCut (extractPat5 c u) := by
      have hcomm : ∑ v0 : Fin n, ∑ φ : Equiv.Perm (Fin m),
          n4 * c32 * (2 * ∑ xy ∈ (rem1 v0).offDiag, (f v0 φ xy.1 xy.2) ^ 2) =
          n4 * ∑ v0 : Fin n, ∑ xy ∈ (rem1 v0).offDiag,
            (2 * c32) * ∑ φ : Equiv.Perm (Fin m), (f v0 φ xy.1 xy.2) ^ 2 := by
        have h1 : ∀ v0 : Fin n, ∑ φ : Equiv.Perm (Fin m),
            n4 * c32 * (2 * ∑ xy ∈ (rem1 v0).offDiag, (f v0 φ xy.1 xy.2) ^ 2) =
            n4 * ∑ xy ∈ (rem1 v0).offDiag,
              (2 * c32) * ∑ φ : Equiv.Perm (Fin m), (f v0 φ xy.1 xy.2) ^ 2 := by
          intro v0
          calc ∑ φ : Equiv.Perm (Fin m), n4 * c32 * (2 * ∑ xy ∈ (rem1 v0).offDiag, (f v0 φ xy.1 xy.2) ^ 2)
              = n4 * ∑ φ : Equiv.Perm (Fin m), ∑ xy ∈ (rem1 v0).offDiag, (2 * c32) * (f v0 φ xy.1 xy.2) ^ 2 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun φ _ => ?_
                  calc n4 * c32 * (2 * ∑ xy ∈ (rem1 v0).offDiag, (f v0 φ xy.1 xy.2) ^ 2)
                      = n4 * ((2 * c32) * ∑ xy ∈ (rem1 v0).offDiag, (f v0 φ xy.1 xy.2) ^ 2) := by ring
                    _ = _ := by congr 1; rw [Finset.mul_sum]
            _ = n4 * ∑ xy ∈ (rem1 v0).offDiag, (2 * c32) * ∑ φ : Equiv.Perm (Fin m), (f v0 φ xy.1 xy.2) ^ 2 := by
                  congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun xy _ => by rw [← Finset.mul_sum]
        calc ∑ v0 : Fin n, ∑ φ : Equiv.Perm (Fin m), n4 * c32 * (2 * ∑ xy ∈ (rem1 v0).offDiag, (f v0 φ xy.1 xy.2) ^ 2)
            = ∑ v0 : Fin n, n4 * ∑ xy ∈ (rem1 v0).offDiag, (2 * c32) * ∑ φ : Equiv.Perm (Fin m), (f v0 φ xy.1 xy.2) ^ 2 :=
              Finset.sum_congr rfl fun v0 _ => h1 v0
          _ = n4 * ∑ v0 : Fin n, ∑ xy ∈ (rem1 v0).offDiag, (2 * c32) * ∑ φ : Equiv.Perm (Fin m), (f v0 φ xy.1 xy.2) ^ 2 := by
              rw [Finset.mul_sum]
      rw [hcomm, hc32_eq]
      have hinner : ∑ v0 : Fin n, ∑ xy ∈ (rem1 v0).offDiag,
          (((n : ℤ) - 3) * n4) * ∑ φ : Equiv.Perm (Fin m), (f v0 φ xy.1 xy.2) ^ 2 =
          ∑ u ∈ U5 n, v1D3One m vCut (extractPat5 c u) := by
        let g2 : Fin n → Fin n → Fin n → ℤ := fun v0 x y =>
          ∑ φ : Equiv.Perm (Fin m), (f v0 φ x y) ^ 2
        have hcard_rem2 : ∀ v0 : Fin n, ∀ xy ∈ (rem1 v0).offDiag,
            (((rem1 v0).erase xy.1).erase xy.2).offDiag.card = (n - 3) * (n - 4) := by
          intro v0 ⟨x, y⟩ hxy
          rw [Finset.mem_offDiag, mem_erase, mem_erase] at hxy
          let S := ((rem1 v0).erase x).erase y
          have hSc : S.card = n - 3 := by
            dsimp only [S, rem1]
            rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hxy.2.2.symm, mem_erase.mpr hxy.2.1⟩),
                Finset.card_erase_of_mem (mem_erase.mpr hxy.1),
                Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
            omega
          rw [Finset.offDiag_card, hSc, ← Nat.mul_sub_one, show n - 3 - 1 = n - 4 by omega]
        have hrew : ∑ v0 : Fin n, ∑ xy ∈ (rem1 v0).offDiag,
            (((n : ℤ) - 3) * n4) * g2 v0 xy.1 xy.2 =
            ∑ v0 : Fin n, ∑ xy ∈ (rem1 v0).offDiag, ∑ _zw ∈ (((rem1 v0).erase xy.1).erase xy.2).offDiag,
              g2 v0 xy.1 xy.2 := by
          refine Finset.sum_congr rfl fun v0 _ => Finset.sum_congr rfl fun xy hxy => ?_
          rw [Finset.sum_const, hcard_rem2 v0 xy hxy, nsmul_eq_mul]
          have hmul : (((n - 3) * (n - 4) : ℕ) : ℤ) = ((n : ℤ) - 3) * n4 := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            dsimp only [n4]; ring
          rw [hmul]
        change (∑ v0 : Fin n, ∑ xy ∈ (rem1 v0).offDiag, (((n : ℤ) - 3) * n4) * g2 v0 xy.1 xy.2) = _
        rw [hrew]
        have hsig2 : ∑ v0 : Fin n, ∑ xy ∈ (rem1 v0).offDiag,
              ∑ _zw ∈ (((rem1 v0).erase xy.1).erase xy.2).offDiag, g2 v0 xy.1 xy.2 =
            ∑ p ∈ Finset.sigma Finset.univ (fun v0 => Finset.sigma (rem1 v0).offDiag
                (fun xy => (((rem1 v0).erase xy.1).erase xy.2).offDiag)),
              g2 p.1 p.2.1.1 p.2.1.2 := by
          have h1 : ∀ v0 : Fin n, ∑ xy ∈ (rem1 v0).offDiag,
                ∑ _zw ∈ (((rem1 v0).erase xy.1).erase xy.2).offDiag, g2 v0 xy.1 xy.2 =
              ∑ q ∈ Finset.sigma (rem1 v0).offDiag (fun xy => (((rem1 v0).erase xy.1).erase xy.2).offDiag),
                g2 v0 q.1.1 q.1.2 := fun v0 => Finset.sum_sigma' _ _ _
          simp_rw [h1]
          exact Finset.sum_sigma' _ _ _
        rw [hsig2]
        refine Finset.sum_nbij (fun ⟨v0, ⟨⟨x, y⟩, ⟨z, w⟩⟩⟩ => fun i =>
            match i with | 0 => v0 | 1 => x | 2 => y | 3 => z | 4 => w) ?_ ?_ ?_ ?_
        · rintro ⟨v0, ⟨⟨x, y⟩, ⟨z, w⟩⟩⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_offDiag, mem_erase, mem_univ, true_and, and_true, rem1] at hp
          rcases hp with ⟨⟨hx0, hy0, hxy⟩, ⟨hzx, hzy, hz0⟩, ⟨hwx, hwy, hw0⟩, hzw⟩
          rw [U5, mem_filter]
          refine ⟨mem_univ _, fun i j hij => ?_⟩
          fin_cases i <;> fin_cases j <;> simp only at hij
          all_goals
            first | rfl | exact (hx0 hij.symm).elim | exact (hy0 hij.symm).elim |
                    exact (hz0 hij.symm).elim | exact (hw0 hij.symm).elim |
                    exact (hx0 hij).elim | exact (hy0 hij).elim |
                    exact (hz0 hij).elim | exact (hw0 hij).elim |
                    exact (hxy hij).elim | exact (hxy hij.symm).elim |
                    exact (hzx hij.symm).elim | exact (hzy hij.symm).elim |
                    exact (hwx hij.symm).elim | exact (hwy hij.symm).elim |
                    exact (hzx hij).elim | exact (hzy hij).elim |
                    exact (hwx hij).elim | exact (hwy hij).elim |
                    exact (hzw hij).elim | exact (hzw hij.symm).elim
        · rintro ⟨v1, ⟨⟨x1, y1⟩, ⟨z1, w1⟩⟩⟩ _ ⟨v2, ⟨⟨x2, y2⟩, ⟨z2, w2⟩⟩⟩ _ h
          have hv : v1 = v2 := congrFun h 0
          have hx : x1 = x2 := congrFun h 1
          have hy : y1 = y2 := congrFun h 2
          have hz : z1 = z2 := congrFun h 3
          have hw : w1 = w2 := congrFun h 4
          subst hv hx hy hz hw; rfl
        · intro u hu
          rw [Finset.mem_coe, U5, mem_filter] at hu
          refine ⟨⟨u 0, ⟨(u 1, u 2), (u 3, u 4)⟩⟩, Finset.mem_coe.mpr ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_offDiag, mem_erase, mem_univ, true_and, rem1]
            exact ⟨⟨⟨hu.2.ne (by decide), trivial⟩, ⟨hu.2.ne (by decide), trivial⟩, hu.2.ne (by decide)⟩,
              ⟨⟨hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide), trivial⟩,
               ⟨hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide), trivial⟩,
               hu.2.ne (by decide)⟩⟩
          · funext i; fin_cases i <;> rfl
        · rintro ⟨v0, ⟨⟨x, y⟩, ⟨z, w⟩⟩⟩ _
          unfold v1D3One extractPat5
          simp only [Fin.is_lt, and_self, ↓reduceDIte, g2, f]
      rw [hinner, Finset.mul_sum]
    have htot : ∑ v0 : Fin n, ∑ φ : Equiv.Perm (Fin m),
        n4 * c32 * (∑ xy ∈ (rem1 v0).offDiag, f v0 φ xy.1 xy.2) ^ 2 =
        ∑ u ∈ U5 n, (n4 * c32 * v1S5One m vCut (extractPat5 c u) +
                     4 * c32 * v1D4One m vCut (extractPat5 c u) +
                     n4 * v1D3One m vCut (extractPat5 c u)) := by
      simp_rw [hexpand, mul_add, Finset.sum_add_distrib, hp0, hp1, hp2]
    linarith
  calc (0 : ℤ) ≤ ∑ _π : Equiv.Perm (Fin 5), (0 : ℤ) := by simp
    _ ≤ ∑ π : Equiv.Perm (Fin 5), ∑ u ∈ U5 n,
          (n4 * c32 * v1S5One m vCut (extractPat5 c (u ∘ π)) +
           4 * c32 * v1D4One m vCut (extractPat5 c (u ∘ π)) +
           n4 * v1D3One m vCut (extractPat5 c (u ∘ π))) := by
        refine Finset.sum_le_sum fun π _ => ?_
        rw [sum_U5_comp π (fun u =>
          n4 * c32 * v1S5One m vCut (extractPat5 c u) +
          4 * c32 * v1D4One m vCut (extractPat5 c u) +
          n4 * v1D3One m vCut (extractPat5 c u))]
        exact hsingle
    _ = ∑ u ∈ U5 n, (n4 * c32 * v1S5Raw m vCut (extractPat5 c u) +
                     4 * c32 * v1D4Raw m vCut (extractPat5 c u) +
                     n4 * v1D3Raw m vCut (extractPat5 c u)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => by
          simp only [v1S5Raw, v1D4Raw, v1D3Raw, Finset.mul_sum, Finset.sum_add_distrib, extractPat5_comp]

end Erdos811
