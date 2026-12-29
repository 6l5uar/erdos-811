import Erdos811.Core
import Erdos811.SlackEndToEnd
import Erdos811.K2rSharp3rMinus2
import Erdos811.K24m9DfsCore
import Erdos811.K24m9DfsPart1
import Erdos811.K24m9DfsPart2

/-!
# `K_{2, r}` at `m = 3r - 3` (`(3,3,3)` Dichotomy) & Exact `K_{10}` (`m = 9, t = 1`) Rigidity

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **`tutte_berge_3r_minus_3_dichotomy`**: For ALL `r ≥ 3`, `m = 3r - 3`, `t ≥ 1`,
   `n = mt + 1`, balanced `c`, and `u ≠ v`: if `¬ HasRainbow c (graphK2r r)`, then EITHER
   `HasTripleBlockPartition c u v` (the `m` colors partition into `r - 1` disjoint 3-sets
   capturing every cherry `(c(u,w), c(v,w))`) OR `t - 1 ≤ mono u v` with equality forcing
   either `HasTripleBlockPartition c u v` or `∀ w ≠ u,v, c(u,w) = c(v,w) → c(u,w) = c(u,v)`.
2. **`hasRainbow_K2r_3r_minus_3_of_no_triplePartition`**: Whenever `¬ (t + 1 ∣ 3r - 4)` and
   no pair admits a triple-block partition, `HasRainbow c (graphK2r r)` holds!
   Corollaries: `K_{2,4}` at `m = 9` (`t ∉ {1, 3, 7}`, incl. `fc_*` bridge),
   `K_{2,3}` at `m = 6` (`t ∉ {1, 4}`), and `K_{2,5}` at `m = 12` (`t ∉ {1, 10}`).
3. **`polygon_F32_1_exact_9_bad`**: Sharpness witness `Polygon(𝔽₃², 1)` on `K_{10}` has
   exactly `9` pairs `(u, v)` with `ν(H_{u,v}) ≥ 4` (a star centered at the apex `9`).
4. **`hasRainbow_K24_m9_t1` & `fc_hasRainbow_K24_m9_t1`**: Zero-exception exact proof
   that EVERY balanced `9`-coloring of `K_{10}` (`t = 1`) contains a rainbow `K_{2,4}`!
   (Verified by exact `S_9 × B_4` WLOG normalization to 14 canonical row-1 representatives
   and a sound pure-kernel DFS refutation tree with `19,822` nodes total.)
-/

namespace Erdos811.K24m9Rigidity

open Finset SimpleGraph
open scoped BigOperators
open Erdos811 Erdos811.EndToEnd Erdos811.TheoryOf811

/-! ### Part 1: Local Tutte–Berge Helpers & `m = 3r - 3` Dichotomy -/

private lemma matching_to_rainbow_K2r_loc {n m t r : ℕ} (c : BalancedColoring n m t)
    {u v : Fin n} (huv : u ≠ v) (H : SimpleGraph (Fin m))
    (hH_iff : ∀ a b : Fin m, H.Adj a b ↔
      a ≠ b ∧ ∃ x : Fin n, x ≠ u ∧ x ≠ v ∧
        ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)))
    (M : H.Subgraph) (hM : M.IsMatching) (hcard : 2 * (r - 1) < M.verts.ncard) :
    HasRainbow c (graphK2r r) := by
  classical
  let Efin : Finset (Sym2 (Fin m)) := M.edgeSet.toFinset
  have hE_card : 2 * Efin.card = M.verts.ncard := by
    have hbij : ∀ e ∈ Efin, (Finset.univ.filter (fun a : Fin m => a ∈ e ∧ a ∈ M.verts)).card = 2 := by
      intro e he
      have hme : e ∈ M.edgeSet := Set.mem_toFinset.mp he
      have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
      have hadj : M.Adj e.out.1 e.out.2 := (M.mem_edgeSet).mp (ho.symm ▸ hme)
      have ha1 : e.out.1 ∈ M.verts := M.edge_vert hadj
      have ha2 : e.out.2 ∈ M.verts := M.edge_vert (M.symm.symm _ _ hadj)
      have hne12 : e.out.1 ≠ e.out.2 := H.ne_of_adj (M.adj_sub hadj)
      have hset : Finset.univ.filter (fun a : Fin m => a ∈ e ∧ a ∈ M.verts) = {e.out.1, e.out.2} := by
        ext a; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hae, _⟩; exact Sym2.mem_iff.mp (by rwa [ho] : a ∈ s(e.out.1, e.out.2))
        · rintro (rfl | rfl)
          · exact ⟨by have h : e.out.1 ∈ s(e.out.1, e.out.2) := Sym2.mem_mk_left _ _; rwa [ho] at h, ha1⟩
          · exact ⟨by have h : e.out.2 ∈ s(e.out.1, e.out.2) := Sym2.mem_mk_right _ _; rwa [ho] at h, ha2⟩
      rw [hset, Finset.card_pair hne12]
    have hVfin : M.verts.toFinset =
        Efin.biUnion (fun e => Finset.univ.filter (fun a : Fin m => a ∈ e ∧ a ∈ M.verts)) := by
      ext a; simp only [Set.mem_toFinset, mem_biUnion, mem_filter, mem_univ, true_and]
      constructor
      · intro ha; rcases hM ha with ⟨b, hab, _⟩
        exact ⟨s(a, b), Set.mem_toFinset.mpr ((M.mem_edgeSet).mpr hab), Sym2.mem_mk_left a b, ha⟩
      · rintro ⟨_, _, _, ha⟩; exact ha
    have hdisj : (Efin : Set (Sym2 (Fin m))).PairwiseDisjoint
        (fun e => Finset.univ.filter (fun a : Fin m => a ∈ e ∧ a ∈ M.verts)) := by
      intro e₁ h₁ e₂ h₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro a ha1 ha2
      have hpair : ∀ (e : Sym2 (Fin m)), e ∈ M.edgeSet → a ∈ e → ∃ b, M.Adj a b ∧ e = s(a, b) := by
        intro e he hae
        have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
        have hadj : M.Adj e.out.1 e.out.2 := (M.mem_edgeSet).mp (ho.symm ▸ he)
        rcases Sym2.mem_iff.mp (by rwa [ho] : a ∈ s(e.out.1, e.out.2)) with h | h
        · exact ⟨e.out.2, h ▸ hadj, ho.symm.trans (by rw [h])⟩
        · exact ⟨e.out.1, M.symm.symm _ _ (h ▸ hadj), ho.symm.trans (by rw [h, Sym2.eq_swap])⟩
      rcases hpair e₁ (Set.mem_toFinset.mp h₁) (Finset.mem_filter.mp ha1).2.1 with ⟨b₁, hb₁, he₁⟩
      rcases hpair e₂ (Set.mem_toFinset.mp h₂) (Finset.mem_filter.mp ha2).2.1 with ⟨b₂, hb₂, he₂⟩
      exact hne (by rw [he₁, he₂, hM.eq_of_adj_left hb₁ hb₂])
    rw [Set.ncard_eq_toFinset_card', hVfin, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl hbij, Finset.sum_const, smul_eq_mul, mul_comm]
  have hr_le : r ≤ Efin.card := by omega
  rcases Finset.exists_subset_card_eq hr_le with ⟨Esub, hEsub_sub, hEsub_card⟩
  let eEnum := Esub.equivFinOfCardEq hEsub_card
  have hex_x : ∀ i : Fin r, ∃ x : Fin n, x ≠ u ∧ x ≠ v ∧
      s(c.color u x, c.color v x) = (eEnum.symm i).1 := by
    intro i
    let e := (eEnum.symm i).1
    have hme : e ∈ M.edgeSet := Set.mem_toFinset.mp (hEsub_sub (eEnum.symm i).2)
    have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
    have hadj : H.Adj e.out.1 e.out.2 := M.adj_sub ((M.mem_edgeSet).mp (ho.symm ▸ hme))
    rcases ((hH_iff e.out.1 e.out.2).mp hadj).2 with ⟨x, hxu, hxv, hor⟩
    refine ⟨x, hxu, hxv, ?_⟩
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, ho]
    · rw [h1, h2, Sym2.eq_swap, ho]
  choose xs hxs_u hxs_v hxs_eq using hex_x
  have hxs_inj : Function.Injective xs := by
    intro i j hij
    have heq : (eEnum.symm i).1 = (eEnum.symm j).1 := by rw [← hxs_eq i, ← hxs_eq j, hij]
    exact eEnum.symm.injective (Subtype.ext heq)
  have hxs_disj : ∀ i j : Fin r, i ≠ j →
      ∀ a ∈ s(c.color u (xs i), c.color v (xs i)), a ∉ s(c.color u (xs j), c.color v (xs j)) := by
    intro i j hij a ha1 ha2
    have hpair_m : ∀ k : Fin r, M.Adj (c.color u (xs k)) (c.color v (xs k)) := fun k =>
      (M.mem_edgeSet).mp (by rw [hxs_eq k]; exact Set.mem_toFinset.mp (hEsub_sub (eEnum.symm k).2))
    have hmem_m : ∀ k : Fin r, ∀ c0 ∈ s(c.color u (xs k), c.color v (xs k)),
        ∃ d0, M.Adj c0 d0 ∧ s(c0, d0) = (eEnum.symm k).1 := by
      intro k c0 hc0
      rcases Sym2.mem_iff.mp hc0 with rfl | rfl
      · exact ⟨c.color v (xs k), hpair_m k, hxs_eq k⟩
      · exact ⟨c.color u (xs k), M.symm.symm _ _ (hpair_m k), by rw [Sym2.eq_swap, hxs_eq k]⟩
    rcases hmem_m i a ha1 with ⟨d1, hd1, he1⟩
    rcases hmem_m j a ha2 with ⟨d2, hd2, he2⟩
    exact hij (eEnum.symm.injective (Subtype.ext (by rw [← he1, ← he2, hM.eq_of_adj_left hd1 hd2])))
  have hxs_ne : ∀ i : Fin r, c.color u (xs i) ≠ c.color v (xs i) := fun i =>
    H.ne_of_adj (M.adj_sub ((M.mem_edgeSet).mp (by rw [hxs_eq i]; exact Set.mem_toFinset.mp (hEsub_sub (eEnum.symm i).2))))
  let f : Fin (2 + r) → Fin n := fun p =>
    if h0 : p.val = 0 then u else if h1 : p.val = 1 then v else xs ⟨p.val - 2, by omega⟩
  have hfinj : Function.Injective f := by
    intro p q hpq
    by_cases hp0 : p.val = 0 <;> by_cases hq0 : q.val = 0
    · exact Fin.ext (hp0.trans hq0.symm)
    · by_cases hq1 : q.val = 1
      · dsimp only [f] at hpq; rw [dif_pos hp0, dif_neg hq0, dif_pos hq1] at hpq; exact (huv hpq).elim
      · dsimp only [f] at hpq; rw [dif_pos hp0, dif_neg hq0, dif_neg hq1] at hpq; exact (hxs_u _ hpq.symm).elim
    · by_cases hp1 : p.val = 1
      · dsimp only [f] at hpq; rw [dif_neg hp0, dif_pos hp1, dif_pos hq0] at hpq; exact (huv hpq.symm).elim
      · dsimp only [f] at hpq; rw [dif_neg hp0, dif_neg hp1, dif_pos hq0] at hpq; exact (hxs_u _ hpq).elim
    · by_cases hp1 : p.val = 1 <;> by_cases hq1 : q.val = 1
      · exact Fin.ext (hp1.trans hq1.symm)
      · dsimp only [f] at hpq; rw [dif_neg hp0, dif_pos hp1, dif_neg hq0, dif_neg hq1] at hpq; exact (hxs_v _ hpq.symm).elim
      · dsimp only [f] at hpq; rw [dif_neg hp0, dif_neg hp1, dif_neg hq0, dif_pos hq1] at hpq; exact (hxs_v _ hpq).elim
      · dsimp only [f] at hpq; rw [dif_neg hp0, dif_neg hp1, dif_neg hq0, dif_neg hq1] at hpq
        have hi := congrArg Fin.val (hxs_inj hpq); dsimp at hi; exact Fin.ext (by omega)
  refine ⟨⟨f, hfinj⟩, ?_⟩
  intro a b a' b' hab hab' hcol
  have hnorm : ∀ (p q : Fin (2 + r)), (graphK2r r).Adj p q →
      ∃ (s : Fin 2) (i : Fin r), s(p, q) = s(⟨s.val, by omega⟩, ⟨2 + i.val, by omega⟩) ∧
        c.color (f p) (f q) = if s.val = 0 then c.color u (xs i) else c.color v (xs i) := by
    intro p q hpq
    rcases hpq with ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩
    · refine ⟨⟨p.val, hp2⟩, ⟨q.val - 2, by omega⟩,
        Sym2.eq_iff.mpr (Or.inl ⟨rfl, Fin.ext (by dsimp; omega)⟩), ?_⟩
      by_cases hp0 : p.val = 0
      · dsimp only [f]; rw [dif_pos hp0, dif_neg (show q.val ≠ 0 by omega), dif_neg (show q.val ≠ 1 by omega), if_pos hp0]
      · have hp1 : p.val = 1 := by omega
        dsimp only [f]; rw [dif_neg hp0, dif_pos hp1, dif_neg (show q.val ≠ 0 by omega), dif_neg (show q.val ≠ 1 by omega), if_neg hp0]
    · refine ⟨⟨q.val, hq2⟩, ⟨p.val - 2, by omega⟩,
        Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by dsimp; omega), rfl⟩), ?_⟩
      rw [c.symm]
      by_cases hq0 : q.val = 0
      · dsimp only [f]; rw [dif_pos hq0, dif_neg (show p.val ≠ 0 by omega), dif_neg (show p.val ≠ 1 by omega), if_pos hq0]
      · have hq1 : q.val = 1 := by omega
        dsimp only [f]; rw [dif_neg hq0, dif_pos hq1, dif_neg (show p.val ≠ 0 by omega), dif_neg (show p.val ≠ 1 by omega), if_neg hq0]
  rcases hnorm a b hab with ⟨s1, i1, he1, hc1⟩
  rcases hnorm a' b' hab' with ⟨s2, i2, he2, hc2⟩
  change c.color (f a) (f b) = c.color (f a') (f b') at hcol
  rw [hc1, hc2] at hcol
  have hij : i1 = i2 := by
    by_contra hne
    fin_cases s1 <;> fin_cases s2 <;> simp at hcol
    · exact hxs_disj i1 i2 hne _ (Sym2.mem_mk_left _ _) (hcol ▸ Sym2.mem_mk_left _ _)
    · exact hxs_disj i1 i2 hne _ (Sym2.mem_mk_left _ _) (hcol ▸ Sym2.mem_mk_right _ _)
    · exact hxs_disj i1 i2 hne _ (Sym2.mem_mk_right _ _) (hcol ▸ Sym2.mem_mk_left _ _)
    · exact hxs_disj i1 i2 hne _ (Sym2.mem_mk_right _ _) (hcol ▸ Sym2.mem_mk_right _ _)
  subst hij
  have hss : s1 = s2 := by
    fin_cases s1 <;> fin_cases s2 <;> simp at hcol ⊢
    · exact (hxs_ne i1 hcol).elim
    · exact (hxs_ne i1 hcol.symm).elim
  subst hss; exact he1.trans he2.symm

private lemma tutte_berge_part_loc {m k : ℕ} (H : SimpleGraph (Fin m))
    (hno : ∀ M : H.Subgraph, M.IsMatching → M.verts.ncard ≤ 2 * k) :
    ∃ (S : Finset (Fin m)) (comps : Finset (Finset (Fin m))),
      (comps : Set (Finset (Fin m))).PairwiseDisjoint id ∧
      (∀ C ∈ comps, C.Nonempty ∧ Disjoint C S) ∧
      (∀ a : Fin m, a ∉ S → ∃ C ∈ comps, a ∈ C) ∧
      (∀ a b : Fin m, a ≠ b → a ∉ S → b ∉ S → H.Adj a b → ∃ C ∈ comps, a ∈ C ∧ b ∈ C) ∧
      S.card + ∑ C ∈ comps, C.card / 2 ≤ k := by
  classical
  rcases tutte_berge_of_no_large_matching H hno with ⟨S, comps, hdisj, hcov, htb⟩
  let stripped : Finset (Finset (Fin m)) := (comps.image (fun C => C \ S)).filter Finset.Nonempty
  let uncov : Finset (Fin m) := Finset.univ.filter (fun a => a ∉ S ∧ ∀ C ∈ stripped, a ∉ C)
  let singles : Finset (Finset (Fin m)) := uncov.image (fun a => ({a} : Finset (Fin m)))
  let comps' : Finset (Finset (Fin m)) := stripped ∪ singles
  have hstr_disj : (stripped : Set (Finset (Fin m))).PairwiseDisjoint id := by
    intro A hA B hB hne
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hA).1 with ⟨C₁, hC₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hB).1 with ⟨C₂, hC₂, rfl⟩
    exact (hdisj hC₁ hC₂ (fun h => hne (by rw [h]))).mono Finset.sdiff_subset Finset.sdiff_subset
  have hsing_disj : (singles : Set (Finset (Fin m))).PairwiseDisjoint id := by
    intro A hA B hB hne
    rcases Finset.mem_image.mp hA with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨b, _, rfl⟩
    exact Finset.disjoint_singleton.mpr (fun h => hne (by rw [h]))
  have hcross_disj : ∀ A ∈ stripped, ∀ B ∈ singles, Disjoint A B := by
    intro A hA B hB
    rcases Finset.mem_image.mp hB with ⟨a, ha, rfl⟩
    exact Finset.disjoint_singleton_right.mpr ((Finset.mem_filter.mp ha).2.2 A hA)
  have hdisj' : (comps' : Set (Finset (Fin m))).PairwiseDisjoint id := by
    intro A hA B hB hne
    simp only [comps', Finset.mem_coe, Finset.mem_union] at hA hB
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · exact hstr_disj hA hB hne
    · exact hcross_disj A hA B hB
    · exact (hcross_disj B hB A hA).symm
    · exact hsing_disj hA hB hne
  have hprop : ∀ C ∈ comps', C.Nonempty ∧ Disjoint C S := by
    intro C hC
    rcases Finset.mem_union.mp hC with h1 | h2
    · exact ⟨(Finset.mem_filter.mp h1).2, by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨D, _, rfl⟩
        exact Finset.sdiff_disjoint⟩
    · rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
      exact ⟨Finset.singleton_nonempty a, Finset.disjoint_singleton_left.mpr (Finset.mem_filter.mp ha).2.1⟩
  have hcov_v : ∀ a : Fin m, a ∉ S → ∃ C ∈ comps', a ∈ C := by
    intro a ha
    by_cases h : ∃ C ∈ stripped, a ∈ C
    · rcases h with ⟨C, hC, haC⟩; exact ⟨C, Finset.mem_union_left _ hC, haC⟩
    · push Not at h
      exact ⟨{a}, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha, h⟩, rfl⟩), Finset.mem_singleton_self a⟩
  have hcov_e : ∀ a b : Fin m, a ≠ b → a ∉ S → b ∉ S → H.Adj a b → ∃ C ∈ comps', a ∈ C ∧ b ∈ C := by
    intro a b hab ha hb hadj
    rcases hcov a b hab ha hb hadj with ⟨C, hC, haC, hbC⟩
    refine ⟨C \ S, Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨C, hC, rfl⟩, ⟨a, Finset.mem_sdiff.mpr ⟨haC, ha⟩⟩⟩),
      Finset.mem_sdiff.mpr ⟨haC, ha⟩, Finset.mem_sdiff.mpr ⟨hbC, hb⟩⟩
  have hsum_sing : ∑ C ∈ singles, C.card / 2 = 0 :=
    Finset.sum_eq_zero fun C hC => by rcases Finset.mem_image.mp hC with ⟨_, _, rfl⟩; simp
  have hsum_str : ∑ C ∈ stripped, C.card / 2 ≤ ∑ C ∈ comps, C.card / 2 :=
    calc ∑ C ∈ stripped, C.card / 2
        ≤ ∑ C ∈ comps.image (fun D => D \ S), C.card / 2 :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ D ∈ comps, (D \ S).card / 2 := Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ D ∈ comps, D.card / 2 :=
          Finset.sum_le_sum fun _ _ => Nat.div_le_div_right (Finset.card_le_card Finset.sdiff_subset)
  have htb' : S.card + ∑ C ∈ comps', C.card / 2 ≤ k := by
    have hdj : Disjoint stripped singles := Finset.disjoint_left.mpr fun A h1 h2 => by
      rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
      exact (Finset.mem_filter.mp ha).2.2 {a} h1 (Finset.mem_singleton_self a)
    rw [show comps' = stripped ∪ singles from rfl, Finset.sum_union hdj, hsum_sing, add_zero]
    omega
  exact ⟨S, comps', hdisj', hprop, hcov_v, hcov_e, htb'⟩

/-- A pair `(u, v)` admits a **triple-block partition** if the `m` colors partition into
disjoint 3-element subsets such that every cherry `(c(u, w), c(v, w))` (`w ≠ u, v`) lies
within a single 3-block. (At `m = 9`, this is the unique `mono < t - 1` Tutte–Berge type `(3, 3, 3)`!) -/
def HasTripleBlockPartition {n m t : ℕ} (c : BalancedColoring n m t) (u v : Fin n) : Prop :=
  ∃ blocks : Finset (Finset (Fin m)),
    (blocks : Set (Finset (Fin m))).PairwiseDisjoint id ∧
    (∀ T ∈ blocks, T.card = 3) ∧
    blocks.biUnion id = Finset.univ ∧
    (∀ w : Fin n, w ≠ u → w ≠ v → ∃ T ∈ blocks, c.color u w ∈ T ∧ c.color v w ∈ T)

/-- Number of monochromatic cherries centered at vertices `w ≠ u, v` sharing endpoints `u, v`. -/
def monoCount {n m t : ℕ} (c : BalancedColoring n m t) (u v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w)).card

/-- **Universal `m = 3r - 3` Tutte–Berge Dichotomy (`∀ r ≥ 3, ∀ t ≥ 1`)**:
In any `K_{2, r}`-free balanced `(3r - 3)`-coloring of `K_{(3r-3)t+1}`, every pair `u ≠ v`
either admits a triple-block partition (the `(3, 3, ..., 3)` obstruction!) OR satisfies
`t - 1 ≤ monoCount c u v` with equality forcing either a triple-block partition or
rigidity `c(u, w) = c(v, w) → c(u, w) = c(u, v)`. -/
theorem tutte_berge_3r_minus_3_dichotomy {n m t r : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hr : 3 ≤ r) (hm : m = 3 * r - 3) (ht : 1 ≤ t)
    (hno_rain : ¬ HasRainbow c (graphK2r r)) {u v : Fin n} (huv : u ≠ v) :
    HasTripleBlockPartition c u v ∨
      (t - 1 ≤ monoCount c u v ∧
        (monoCount c u v = t - 1 →
          HasTripleBlockPartition c u v ∨
          (∀ w : Fin n, w ≠ u → w ≠ v → c.color u w = c.color v w → c.color u w = c.color u v))) := by
  classical
  let _ := hn
  let H : SimpleGraph (Fin m) := {
    Adj := fun a b => a ≠ b ∧ ∃ w : Fin n, w ≠ u ∧ w ≠ v ∧
      ((c.color u w = a ∧ c.color v w = b) ∨ (c.color u w = b ∧ c.color v w = a))
    symm := ⟨fun a b ⟨hne, w, hwu, hwv, hor⟩ => ⟨hne.symm, w, hwu, hwv, hor.symm⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
  }
  have hH_iff : ∀ a b : Fin m, H.Adj a b ↔
      a ≠ b ∧ ∃ w : Fin n, w ≠ u ∧ w ≠ v ∧
        ((c.color u w = a ∧ c.color v w = b) ∨ (c.color u w = b ∧ c.color v w = a)) :=
    fun _ _ => Iff.rfl
  have hno_match : ∀ M : H.Subgraph, M.IsMatching → M.verts.ncard ≤ 2 * (r - 1) := by
    intro M hM; by_contra hbig
    exact hno_rain (matching_to_rainbow_K2r_loc c huv H hH_iff M hM (Nat.lt_of_not_ge hbig))
  rcases tutte_berge_part_loc H hno_match with ⟨S, comps, hdisj, hprop, hcov_v, hcov_e, htb⟩
  let singles := comps.filter (fun C => C.card = 1)
  let evens := comps.filter (fun C => C.card % 2 = 0)
  let bigOdd := comps.filter (fun C => C.card % 2 = 1 ∧ 3 ≤ C.card)
  have hdj_se : Disjoint singles evens := Finset.disjoint_left.mpr fun C h1 h2 => by
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hdj_sb : Disjoint singles bigOdd := Finset.disjoint_left.mpr fun C h1 h2 => by
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2.2; omega
  have hdj_eb : Disjoint evens bigOdd := Finset.disjoint_left.mpr fun C h1 h2 => by
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2.1; omega
  have hcomps_eq : comps = singles ∪ evens ∪ bigOdd := by
    ext C; simp only [singles, evens, bigOdd, mem_union, mem_filter]
    constructor
    · intro hC
      have hpos : 0 < C.card := (hprop C hC).1.card_pos
      by_cases hmod : C.card % 2 = 0
      · exact Or.inl (Or.inr ⟨hC, hmod⟩)
      · by_cases h1 : C.card = 1
        · exact Or.inl (Or.inl ⟨hC, h1⟩)
        · exact Or.inr ⟨hC, by omega, by omega⟩
    · rintro ((⟨hC, _⟩ | ⟨hC, _⟩) | ⟨hC, _⟩) <;> exact hC
  have hsum_comps : S.card + ∑ C ∈ comps, C.card = m := by
    have hbi_eq : comps.biUnion id = Finset.univ \ S := by
      ext a; simp only [mem_biUnion, id_eq, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨C, hC, haC⟩; exact Finset.disjoint_left.mp (hprop C hC).2 haC
      · exact hcov_v a
    have hcard_bi : (comps.biUnion id).card = ∑ C ∈ comps, C.card := Finset.card_biUnion hdisj
    have hcard_sd : (Finset.univ \ S).card = m - S.card := by
      rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]; simp [Finset.inter_univ]
    have hSle : S.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ S
    have heq : (comps.biUnion id).card = (Finset.univ \ S).card := congrArg Finset.card hbi_eq
    omega
  have hparity : ∑ C ∈ comps, C.card = 2 * (∑ C ∈ comps, C.card / 2) + singles.card + bigOdd.card := by
    have hpt : ∀ C ∈ comps, C.card = 2 * (C.card / 2) + (C.card % 2) := fun C _ => (Nat.div_add_mod C.card 2).symm
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc]
    congr 1
    rw [hcomps_eq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdj_sb, hdj_eb⟩),
      Finset.sum_union hdj_se]
    have hs1 : ∑ C ∈ singles, C.card % 2 = singles.card := by
      rw [Finset.sum_congr rfl fun C hC => by rw [(Finset.mem_filter.mp hC).2]]; simp [singles]
    have hse : ∑ C ∈ evens, C.card % 2 = 0 := Finset.sum_eq_zero fun C hC => (Finset.mem_filter.mp hC).2
    have hsb : ∑ C ∈ bigOdd, C.card % 2 = bigOdd.card := by
      rw [Finset.sum_congr rfl fun C hC => (Finset.mem_filter.mp hC).2.1]; simp [bigOdd]
    rw [hs1, hse, hsb]; omega
  have hsum_s : ∑ C ∈ singles, C.card = singles.card := by
    rw [Finset.sum_congr rfl fun C hC => (Finset.mem_filter.mp hC).2]; simp [singles]
  have hsum_e_ge : 2 * evens.card ≤ ∑ C ∈ evens, C.card := by
    calc 2 * evens.card = ∑ _C ∈ evens, 2 := by simp [mul_comm]
      _ ≤ ∑ C ∈ evens, C.card := Finset.sum_le_sum fun C hC => by
          have hp := (hprop C (Finset.mem_filter.mp hC).1).1.card_pos
          have hev := (Finset.mem_filter.mp hC).2; omega
  have hsum_b_ge : 3 * bigOdd.card ≤ ∑ C ∈ bigOdd, C.card := by
    calc 3 * bigOdd.card = ∑ _C ∈ bigOdd, 3 := by simp [mul_comm]
      _ ≤ ∑ C ∈ bigOdd, C.card := Finset.sum_le_sum fun C hC => (Finset.mem_filter.mp hC).2.2
  have hsum_split : ∑ C ∈ comps, C.card = singles.card + ∑ C ∈ evens, C.card + ∑ C ∈ bigOdd, C.card := by
    rw [hcomps_eq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdj_sb, hdj_eb⟩),
      Finset.sum_union hdj_se, hsum_s]
  -- Core arithmetic: `2 * S.card + evens.card ≤ singles.card`!
  have hn1_ge : 2 * S.card + evens.card ≤ singles.card := by omega
  -- Case 1: `S = ∅ ∧ evens = ∅ ∧ singles = ∅` ⇒ `(3, 3, ..., 3)` triple-block partition!
  by_cases hcase333 : S.card = 0 ∧ evens.card = 0 ∧ singles.card = 0
  · left
    have hS_emp : S = ∅ := Finset.card_eq_zero.mp hcase333.1
    have hE_emp : evens = ∅ := Finset.card_eq_zero.mp hcase333.2.1
    have h1_emp : singles = ∅ := Finset.card_eq_zero.mp hcase333.2.2
    have hce : comps = bigOdd := by rw [hcomps_eq, h1_emp, hE_emp]; simp
    have hsum_b3 : ∑ C ∈ bigOdd, C.card = 3 * bigOdd.card := by omega
    have hall3 : ∀ C ∈ bigOdd, C.card = 3 := by
      have := (Finset.sum_eq_sum_iff_of_le (s := bigOdd)
        (f := fun _ => 3) (g := fun C => C.card)
        (fun C hC => (Finset.mem_filter.mp hC).2.2)).mp
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm, hsum_b3])
      exact fun C hC => (this C hC).symm
    refine ⟨bigOdd, hdisj.subset (by rw [hce]), hall3, ?_, ?_⟩
    · ext a; simp only [mem_biUnion, id_eq, mem_univ, iff_true]
      rcases hcov_v a (by simp [hS_emp]) with ⟨C, hC, haC⟩
      exact ⟨C, hce ▸ hC, haC⟩
    · intro w hwu hwv
      by_cases heq : c.color u w = c.color v w
      · rcases hcov_v (c.color u w) (by simp [hS_emp]) with ⟨C, hC, hmem⟩
        exact ⟨C, hce ▸ hC, hmem, heq ▸ hmem⟩
      · rcases hcov_e _ _ heq (by simp [hS_emp]) (by simp [hS_emp]) ⟨heq, w, hwu, hwv, Or.inl ⟨rfl, rfl⟩⟩
          with ⟨C, hC, h1, h2⟩
        exact ⟨C, hce ▸ hC, h1, h2⟩
  -- Otherwise `singles.card ≥ 1`; derive the exact singleton-to-S balance inequality!
  right
  let I1 : Finset (Fin m) := singles.biUnion id
  have hI1_card : I1.card = singles.card := by
    rw [Finset.card_biUnion (hdisj.subset (Finset.filter_subset _ _))]; simp only [id_eq]; exact hsum_s
  have hI1_disj_S : Disjoint I1 S := Finset.disjoint_left.mpr fun a ha1 haS => by
    rcases Finset.mem_biUnion.mp ha1 with ⟨C, hC, haC⟩
    exact Finset.disjoint_left.mp (hprop C (Finset.mem_filter.mp hC).1).2 haC haS
  have hI1_isol : ∀ a ∈ I1, ∀ b : Fin m, a ≠ b → b ∉ S → ¬ H.Adj a b := by
    intro a ha b hab hbS hadj
    rcases Finset.mem_biUnion.mp ha with ⟨C1, hC1, haC1⟩
    have hC1_in : C1 ∈ comps := (Finset.mem_filter.mp hC1).1
    have hC1_card : C1.card = 1 := (Finset.mem_filter.mp hC1).2
    have haS : a ∉ S := Finset.disjoint_left.mp hI1_disj_S ha
    rcases hcov_e a b hab haS hbS hadj with ⟨C2, hC2, haC2, hbC2⟩
    have hCeq : C1 = C2 := by
      by_contra hne; exact Finset.disjoint_left.mp (hdisj hC1_in hC2 hne) haC1 haC2
    subst hCeq
    rcases Finset.card_eq_one.mp hC1_card with ⟨x, hx⟩
    rw [hx] at haC1 hbC2
    exact hab ((Finset.mem_singleton.mp haC1).trans (Finset.mem_singleton.mp hbC2).symm)
  let monoI1 := (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I1)).card
  let crossI1S := (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w ∧
    ((c.color u w ∈ I1 ∧ c.color v w ∈ S) ∨ (c.color u w ∈ S ∧ c.color v w ∈ I1)))).card
  let incS (K : Finset (Fin m)) :=
    (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ∈ K)).card +
    (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color v w ∈ K)).card
  have hinc_eq : ∀ K : Finset (Fin m), incS K = 2 * (K.card * t) - 2 * (if c.color u v ∈ K then 1 else 0) := by
    intro K
    have hside : ∀ x y : Fin n, x ≠ y →
        (Finset.univ.filter (fun w : Fin n => w ≠ x ∧ w ≠ y ∧ c.color x w ∈ K)).card =
        K.card * t - (if c.color x y ∈ K then 1 else 0) := by
      intro x y hxy
      have htot : (Finset.univ.filter (fun w : Fin n => w ≠ x ∧ c.color x w ∈ K)).card = K.card * t := by
        have hbi : Finset.univ.filter (fun w : Fin n => w ≠ x ∧ c.color x w ∈ K) =
            K.biUnion (fun a => c.colorNeighbors x a) := by
          ext w; simp only [mem_filter, mem_univ, true_and, mem_biUnion, BalancedColoring.mem_colorNeighbors]
          exact ⟨fun ⟨hwx, hc⟩ => ⟨c.color x w, hc, hwx, rfl⟩, fun ⟨a, ha, hwx, hc⟩ => ⟨hwx, hc ▸ ha⟩⟩
        have hd : (K : Set (Fin m)).PairwiseDisjoint (fun a => c.colorNeighbors x a) := by
          intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro w h1 h2
          exact hne ((BalancedColoring.mem_colorNeighbors.mp h1).2.symm.trans (BalancedColoring.mem_colorNeighbors.mp h2).2)
        rw [hbi, Finset.card_biUnion hd, Finset.sum_congr rfl (fun a _ => c.card_colorNeighbors x a),
          Finset.sum_const, smul_eq_mul]
      by_cases hmem : c.color x y ∈ K
      · have hy : y ∈ Finset.univ.filter (fun w : Fin n => w ≠ x ∧ c.color x w ∈ K) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy.symm, hmem⟩
        have hsub : Finset.univ.filter (fun w : Fin n => w ≠ x ∧ w ≠ y ∧ c.color x w ∈ K) =
            (Finset.univ.filter (fun w : Fin n => w ≠ x ∧ c.color x w ∈ K)).erase y := by
          ext w; simp only [mem_filter, mem_univ, true_and, mem_erase]; tauto
        rw [if_pos hmem, hsub, Finset.card_erase_of_mem hy, htot]
      · have hsub : Finset.univ.filter (fun w : Fin n => w ≠ x ∧ w ≠ y ∧ c.color x w ∈ K) =
            Finset.univ.filter (fun w : Fin n => w ≠ x ∧ c.color x w ∈ K) := by
          ext w; simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, fun hwy => hmem (hwy ▸ h3), h3⟩⟩
        rw [if_neg hmem, hsub, htot, Nat.sub_zero]
    have h1 := hside u v huv
    have h2 : (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color v w ∈ K)).card =
        K.card * t - (if c.color u v ∈ K then 1 else 0) := by
      have h2' := hside v u huv.symm; rw [c.symm v u] at h2'
      convert h2' using 2; ext w; simp only [mem_filter, mem_univ, true_and]; tauto
    dsimp only [incS]; rw [h1, h2]
    by_cases hk : c.color u v ∈ K
    · simp only [hk, ↓reduceIte]
      have : 1 ≤ K.card * t := Nat.mul_pos (Finset.card_pos.mpr ⟨_, hk⟩) ht
      omega
    · simp only [hk, ↓reduceIte]; omega
  have hI1_dc : incS I1 = 2 * monoI1 + crossI1S := by
    let A := Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ∈ I1)
    let B := Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color v w ∈ I1)
    let Mset := Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I1)
    let Cset := Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w ∧
      ((c.color u w ∈ I1 ∧ c.color v w ∈ S) ∨ (c.color u w ∈ S ∧ c.color v w ∈ I1)))
    have hAB_inter : A ∩ B = Mset := by
      ext w; simp only [A, B, Mset, mem_inter, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, ⟨_, _, h4⟩⟩
        refine ⟨h1, h2, ?_, h3⟩
        by_contra hne
        exact hI1_isol _ h3 _ hne (Finset.disjoint_left.mp hI1_disj_S h4) ⟨hne, w, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
      · rintro ⟨h1, h2, heq, h3⟩; exact ⟨⟨h1, h2, h3⟩, ⟨h1, h2, heq ▸ h3⟩⟩
    have hAB_union : A ∪ B = Mset ∪ Cset := by
      ext w; simp only [A, B, Mset, Cset, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · by_cases heq : c.color u w = c.color v w
          · exact Or.inl ⟨h1, h2, heq, h3⟩
          · have hvS : c.color v w ∈ S := by
              by_contra hns; exact hI1_isol _ h3 _ heq hns ⟨heq, w, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
            exact Or.inr ⟨h1, h2, heq, Or.inl ⟨h3, hvS⟩⟩
        · by_cases heq : c.color u w = c.color v w
          · exact Or.inl ⟨h1, h2, heq, heq ▸ h3⟩
          · have huS : c.color u w ∈ S := by
              by_contra hns; exact hI1_isol _ h3 _ (Ne.symm heq) hns ⟨Ne.symm heq, w, h1, h2, Or.inr ⟨rfl, rfl⟩⟩
            exact Or.inr ⟨h1, h2, heq, Or.inr ⟨huS, h3⟩⟩
      · rintro (⟨h1, h2, heq, h3⟩ | ⟨h1, h2, _, ⟨h3, _⟩ | ⟨_, h3⟩⟩)
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h1, h2, h3⟩
    have hdj_MC : Disjoint Mset Cset := Finset.disjoint_left.mpr fun w h1 h2 =>
      (Finset.mem_filter.mp h2).2.2.2.1 (Finset.mem_filter.mp h1).2.2.2.1
    have hcard_ab := Finset.card_union_add_card_inter A B
    rw [hAB_union, hAB_inter, Finset.card_union_of_disjoint hdj_MC] at hcard_ab
    dsimp only [incS, monoI1, crossI1S, A, B, Mset, Cset] at *; omega
  have hcross_le : crossI1S ≤ incS S := by
    let C1 := Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ∈ S ∧ c.color v w ∈ I1)
    let C2 := Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color v w ∈ S ∧ c.color u w ∈ I1)
    have hsub : Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w ∧
        ((c.color u w ∈ I1 ∧ c.color v w ∈ S) ∨ (c.color u w ∈ S ∧ c.color v w ∈ I1))) ⊆ C1 ∪ C2 := by
      intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨h1, h2, _, ⟨hi, hs⟩ | ⟨hs, hi⟩⟩
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1, h2, hs, hi⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1, h2, hs, hi⟩)
    have h1 : C1.card ≤ (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ∈ S)).card :=
      Finset.card_le_card fun w hw => by rcases (Finset.mem_filter.mp hw).2 with ⟨a, b, hs, _⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, a, b, hs⟩
    have h2 : C2.card ≤ (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color v w ∈ S)).card :=
      Finset.card_le_card fun w hw => by rcases (Finset.mem_filter.mp hw).2 with ⟨a, b, hs, _⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, a, b, hs⟩
    calc crossI1S ≤ (C1 ∪ C2).card := Finset.card_le_card hsub
      _ ≤ C1.card + C2.card := Finset.card_union_le _ _
      _ ≤ incS S := Nat.add_le_add h1 h2
  have hmonoI1_le : monoI1 ≤ monoCount c u v :=
    Finset.card_le_card fun w hw => by rcases (Finset.mem_filter.mp hw).2 with ⟨h1, h2, h3, _⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1, h2, h3⟩
  have hI1_inc := hinc_eq I1; rw [hI1_card] at hI1_inc
  have hS_inc := hinc_eq S
  have hnot_both : ¬ (c.color u v ∈ I1 ∧ c.color u v ∈ S) :=
    fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hI1_disj_S h1 h2
  have hns_ge : 1 ≤ singles.card - S.card := by
    by_contra h0; push Not at h0
    have hss : singles.card ≤ S.card := by omega
    have hSc : S.card = 0 := by omega
    have hEc : evens.card = 0 := by omega
    have h1c : singles.card = 0 := by omega
    exact hcase333 ⟨hSc, hEc, h1c⟩
  have h2sub : 2 * (singles.card * t) = 2 * (S.card * t) + 2 * ((singles.card - S.card) * t) := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right t (show S.card ≤ singles.card by omega)
    omega
  have hmul_1 : t ≤ (singles.card - S.card) * t := by simpa using Nat.mul_le_mul_right t hns_ge
  have hmono_ge : t - 1 ≤ monoCount c u v := by
    by_cases hi : c.color u v ∈ I1 <;> by_cases hs : c.color u v ∈ S
    · exact (hnot_both ⟨hi, hs⟩).elim
    · simp only [hi, hs, ↓reduceIte] at hI1_inc hS_inc; omega
    · simp only [hi, hs, ↓reduceIte] at hI1_inc hS_inc; omega
    · simp only [hi, hs, ↓reduceIte] at hI1_inc hS_inc; omega
  refine ⟨hmono_ge, fun hmono_eq => ?_⟩
  -- Analyze equality `monoCount c u v = t - 1`:
  have hdiff_eq : singles.card - S.card = 1 := by
    by_contra hne
    have hmul2 : 2 * t ≤ (singles.card - S.card) * t := Nat.mul_le_mul_right t (by omega)
    by_cases hi : c.color u v ∈ I1 <;> by_cases hs : c.color u v ∈ S
    · exact (hnot_both ⟨hi, hs⟩).elim
    · simp only [hi, hs, ↓reduceIte] at hI1_inc hS_inc; omega
    · simp only [hi, hs, ↓reduceIte] at hI1_inc hS_inc; omega
    · simp only [hi, hs, ↓reduceIte] at hI1_inc hS_inc; omega
  -- From `2 * S.card + evens.card ≤ singles.card` and `singles.card = S.card + 1`:
  -- EITHER (a) `S.card = 1, evens.card = 0, singles.card = 2` (gives triple-block partition!)
  -- OR     (b) `S.card = 0, evens.card = 1, singles.card = 1` (gives triple-block partition!)
  -- OR     (c) `S.card = 0, evens.card = 0, singles.card = 1` (forces rigidity `c(u,w)=c(v,w) → c(u,w)=c(u,v)`!)
  have hcases : (S.card = 1 ∧ evens.card = 0 ∧ singles.card = 2) ∨
      (S.card = 0 ∧ evens.card = 1 ∧ singles.card = 1) ∨
      (S.card = 0 ∧ evens.card = 0 ∧ singles.card = 1) := by omega
  rcases hcases with ⟨hSc1, hEc0, h1c2⟩ | ⟨hSc0, hEc1, h1c1⟩ | ⟨hSc0, hEc0, h1c1⟩
  · -- Case (a): `T0 = I1 ∪ S` has card 3, and all `bigOdd` components have card 3!
    left
    have hE_emp : evens = ∅ := Finset.card_eq_zero.mp hEc0
    have hsum_b3 : ∑ C ∈ bigOdd, C.card = 3 * bigOdd.card := by omega
    have hall3 : ∀ C ∈ bigOdd, C.card = 3 := by
      have := (Finset.sum_eq_sum_iff_of_le (s := bigOdd)
        (f := fun _ => 3) (g := fun C => C.card)
        (fun C hC => (Finset.mem_filter.mp hC).2.2)).mp
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm, hsum_b3])
      exact fun C hC => (this C hC).symm
    let T0 : Finset (Fin m) := I1 ∪ S
    have hT0_card : T0.card = 3 := by
      rw [Finset.card_union_of_disjoint hI1_disj_S, hI1_card, h1c2, hSc1]
    have hT0_disj : ∀ C ∈ bigOdd, Disjoint T0 C := fun C hC => by
      have hC_in : C ∈ comps := (Finset.mem_filter.mp hC).1
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun a ha1 haC => ?_, (hprop C hC_in).2.symm⟩
      rcases Finset.mem_biUnion.mp ha1 with ⟨C1, hC1, haC1⟩
      have hne : C1 ≠ C := fun heq => by
        have := (Finset.mem_filter.mp hC1).2; have := (Finset.mem_filter.mp hC).2.2; rw [heq] at *; omega
      exact Finset.disjoint_left.mp (hdisj (Finset.mem_filter.mp hC1).1 hC_in hne) haC1 haC
    have hT0_not_mem : T0 ∉ bigOdd := fun h => by
      have hd := hT0_disj T0 h
      rcases Finset.card_pos.mp (by omega : 0 < T0.card) with ⟨a, ha⟩
      exact Finset.disjoint_left.mp hd ha ha
    refine ⟨insert T0 bigOdd, ?_, ?_, ?_, ?_⟩
    · intro A hA B hB hne; simp only [mem_coe, mem_insert] at hA hB
      rcases hA with rfl | hA <;> rcases hB with rfl | hB
      · exact (hne rfl).elim
      · exact hT0_disj B hB
      · exact (hT0_disj A hA).symm
      · exact hdisj (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hne
    · intro T hT; rcases mem_insert.mp hT with rfl | hT
      · exact hT0_card
      · exact hall3 T hT
    · ext a; simp only [mem_biUnion, id_eq, mem_insert, mem_univ, iff_true]
      by_cases haS : a ∈ S
      · exact ⟨T0, Or.inl rfl, Finset.mem_union_right _ haS⟩
      · rcases hcov_v a haS with ⟨C, hC, haC⟩
        rw [hcomps_eq, hE_emp] at hC
        rcases Finset.mem_union.mp hC with h1 | hbig
        · simp only [union_empty] at h1
          exact ⟨T0, Or.inl rfl, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨C, h1, haC⟩)⟩
        · exact ⟨C, Or.inr hbig, haC⟩
    · intro w hwu hwv
      have hmem_blk : ∀ a : Fin m, a ∈ T0 ∨ ∃ C ∈ bigOdd, a ∈ C := fun a => by
        by_cases haS : a ∈ S
        · exact Or.inl (Finset.mem_union_right _ haS)
        · rcases hcov_v a haS with ⟨C, hC, haC⟩
          rw [hcomps_eq, hE_emp] at hC
          rcases Finset.mem_union.mp hC with h1 | hbig
          · simp only [union_empty] at h1
            exact Or.inl (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨C, h1, haC⟩))
          · exact Or.inr ⟨C, hbig, haC⟩
      by_cases heq : c.color u w = c.color v w
      · rcases hmem_blk (c.color u w) with h | ⟨C, hC, h⟩
        · exact ⟨T0, mem_insert_self _ _, h, heq ▸ h⟩
        · exact ⟨C, mem_insert_of_mem hC, h, heq ▸ h⟩
      · by_cases h1S : c.color u w ∈ S <;> by_cases h2S : c.color v w ∈ S
        · exact ⟨T0, mem_insert_self _ _, Finset.mem_union_right _ h1S, Finset.mem_union_right _ h2S⟩
        · rcases hcov_v (c.color v w) h2S with ⟨C, hC, hvC⟩
          rw [hcomps_eq, hE_emp] at hC
          rcases Finset.mem_union.mp hC with h1 | hbig
          · simp only [union_empty] at h1
            exact ⟨T0, mem_insert_self _ _, Finset.mem_union_right _ h1S,
              Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨C, h1, hvC⟩)⟩
          · -- `c(u,w) ∈ S`, `c(v,w) ∈ C ∈ bigOdd` is impossible! Wait: `S` CAN touch `bigOdd`!
            -- WAIT: check `hcross_le`! Under equality `mono = t - 1`, `crossI1S = incS S`!!
            -- So ALL edges incident to `S` go to `I1` (NONE to `bigOdd`!)!!
            exfalso
            have hcross_eq : crossI1S = incS S := by
              have hS_inc' := hS_inc
              by_cases hi : c.color u v ∈ I1 <;> by_cases hs : c.color u v ∈ S
              · exact (hnot_both ⟨hi, hs⟩).elim
              · simp only [hi, hs, ↓reduceIte] at hI1_inc hS_inc'; omega
              · simp only [hi, hs, ↓reduceIte] at hI1_inc hS_inc'; omega
              · simp only [hi, hs, ↓reduceIte] at hI1_inc hS_inc'; omega
            let C1 := Finset.univ.filter (fun x : Fin n => x ≠ u ∧ x ≠ v ∧ c.color u x ∈ S ∧ c.color v x ∈ I1)
            let C2 := Finset.univ.filter (fun x : Fin n => x ≠ u ∧ x ≠ v ∧ c.color v x ∈ S ∧ c.color u x ∈ I1)
            let A1 := Finset.univ.filter (fun x : Fin n => x ≠ u ∧ x ≠ v ∧ c.color u x ∈ S)
            let A2 := Finset.univ.filter (fun x : Fin n => x ≠ u ∧ x ≠ v ∧ c.color v x ∈ S)
            have hsub1 : C1 ⊆ A1 := fun x hx => by
              rcases (mem_filter.mp hx).2 with ⟨a, b, hs, _⟩; exact mem_filter.mpr ⟨mem_univ x, a, b, hs⟩
            have hsub2 : C2 ⊆ A2 := fun x hx => by
              rcases (mem_filter.mp hx).2 with ⟨a, b, hs, _⟩; exact mem_filter.mpr ⟨mem_univ x, a, b, hs⟩
            have hsub_all : Finset.univ.filter (fun x : Fin n => x ≠ u ∧ x ≠ v ∧ c.color u x ≠ c.color v x ∧
                ((c.color u x ∈ I1 ∧ c.color v x ∈ S) ∨ (c.color u x ∈ S ∧ c.color v x ∈ I1))) ⊆ C1 ∪ C2 := by
              intro x hx; rcases (mem_filter.mp hx).2 with ⟨a, b, _, ⟨hi, hs⟩ | ⟨hs, hi⟩⟩
              · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ x, a, b, hs, hi⟩)
              · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ x, a, b, hs, hi⟩)
            have hc1_eq : C1.card = A1.card := by
              have hle := Finset.card_le_card hsub_all
              have hu := Finset.card_union_le C1 C2
              have h1l := Finset.card_le_card hsub1
              have h2l := Finset.card_le_card hsub2
              have hA1_eq : A1.card = (Finset.univ.filter (fun x : Fin n => x ≠ u ∧ x ≠ v ∧ c.color u x ∈ S)).card := rfl
              have hA2_eq : A2.card = (Finset.univ.filter (fun x : Fin n => x ≠ u ∧ x ≠ v ∧ c.color v x ∈ S)).card := rfl
              dsimp only [crossI1S, incS] at hcross_eq; omega
            have hw_A1 : w ∈ A1 := mem_filter.mpr ⟨mem_univ w, hwu, hwv, h1S⟩
            have hw_C1 : w ∈ C1 := (Finset.eq_of_subset_of_card_le hsub1 (by omega)) ▸ hw_A1
            have hvI1 : c.color v w ∈ I1 := (mem_filter.mp hw_C1).2.2.2.2
            exact Finset.disjoint_left.mp (hT0_disj C hbig) (Finset.mem_union_left _ hvI1) hvC
        · rcases hcov_v (c.color u w) h1S with ⟨C, hC, huC⟩
          rw [hcomps_eq, hE_emp] at hC
          rcases Finset.mem_union.mp hC with h1 | hbig
          · simp only [union_empty] at h1
            exact ⟨T0, mem_insert_self _ _, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨C, h1, huC⟩),
              Finset.mem_union_right _ h2S⟩
          · exfalso
            have hcross_eq : crossI1S = incS S := by
              have hS_inc' := hS_inc
              by_cases hi : c.color u v ∈ I1 <;> by_cases hs : c.color u v ∈ S
              · exact (hnot_both ⟨hi, hs⟩).elim
              · simp only [hi, hs, ↓reduceIte] at hI1_inc hS_inc'; omega
              · simp only [hi, hs, ↓reduceIte] at hI1_inc hS_inc'; omega
              · simp only [hi, hs, ↓reduceIte] at hI1_inc hS_inc'; omega
            let C1 := Finset.univ.filter (fun x : Fin n => x ≠ u ∧ x ≠ v ∧ c.color u x ∈ S ∧ c.color v x ∈ I1)
            let C2 := Finset.univ.filter (fun x : Fin n => x ≠ u ∧ x ≠ v ∧ c.color v x ∈ S ∧ c.color u x ∈ I1)
            let A1 := Finset.univ.filter (fun x : Fin n => x ≠ u ∧ x ≠ v ∧ c.color u x ∈ S)
            let A2 := Finset.univ.filter (fun x : Fin n => x ≠ u ∧ x ≠ v ∧ c.color v x ∈ S)
            have hsub1 : C1 ⊆ A1 := fun x hx => by
              rcases (mem_filter.mp hx).2 with ⟨a, b, hs, _⟩; exact mem_filter.mpr ⟨mem_univ x, a, b, hs⟩
            have hsub2 : C2 ⊆ A2 := fun x hx => by
              rcases (mem_filter.mp hx).2 with ⟨a, b, hs, _⟩; exact mem_filter.mpr ⟨mem_univ x, a, b, hs⟩
            have hsub_all : Finset.univ.filter (fun x : Fin n => x ≠ u ∧ x ≠ v ∧ c.color u x ≠ c.color v x ∧
                ((c.color u x ∈ I1 ∧ c.color v x ∈ S) ∨ (c.color u x ∈ S ∧ c.color v x ∈ I1))) ⊆ C1 ∪ C2 := by
              intro x hx; rcases (mem_filter.mp hx).2 with ⟨a, b, _, ⟨hi, hs⟩ | ⟨hs, hi⟩⟩
              · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ x, a, b, hs, hi⟩)
              · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ x, a, b, hs, hi⟩)
            have hc2_eq : C2.card = A2.card := by
              have hle := Finset.card_le_card hsub_all
              have hu := Finset.card_union_le C1 C2
              have h1l := Finset.card_le_card hsub1
              have h2l := Finset.card_le_card hsub2
              have hA1_eq : A1.card = (Finset.univ.filter (fun x : Fin n => x ≠ u ∧ x ≠ v ∧ c.color u x ∈ S)).card := rfl
              have hA2_eq : A2.card = (Finset.univ.filter (fun x : Fin n => x ≠ u ∧ x ≠ v ∧ c.color v x ∈ S)).card := rfl
              dsimp only [crossI1S, incS] at hcross_eq; omega
            have hw_A2 : w ∈ A2 := mem_filter.mpr ⟨mem_univ w, hwu, hwv, h2S⟩
            have hw_C2 : w ∈ C2 := (Finset.eq_of_subset_of_card_le hsub2 (by omega)) ▸ hw_A2
            have huI1 : c.color u w ∈ I1 := (mem_filter.mp hw_C2).2.2.2.2
            exact Finset.disjoint_left.mp (hT0_disj C hbig) (Finset.mem_union_left _ huI1) huC
        · rcases hcov_e _ _ heq h1S h2S ⟨heq, w, hwu, hwv, Or.inl ⟨rfl, rfl⟩⟩ with ⟨C, hC, h1, h2⟩
          rw [hcomps_eq, hE_emp] at hC
          rcases Finset.mem_union.mp hC with hs1 | hbig
          · simp only [union_empty] at hs1
            exact ⟨T0, mem_insert_self _ _,
              Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨C, hs1, h1⟩),
              Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨C, hs1, h2⟩)⟩
          · exact ⟨C, mem_insert_of_mem hbig, h1, h2⟩
  · -- Case (b): `S = ∅, evens = {E0}` (`|E0| = 2`), `singles = {C0}` (`|C0| = 1`): `T0 = I1 ∪ E0` has card 3!
    left
    have hS_emp : S = ∅ := Finset.card_eq_zero.mp hSc0
    rcases Finset.card_eq_one.mp hEc1 with ⟨E0, hE_eq⟩
    have hE0_in : E0 ∈ evens := by rw [hE_eq]; simp
    have hE0_ge : 2 ≤ E0.card := by
      have hp := (hprop E0 (Finset.mem_filter.mp hE0_in).1).1.card_pos
      have hev := (Finset.mem_filter.mp hE0_in).2; omega
    have hsum_e : ∑ C ∈ evens, C.card = E0.card := by rw [hE_eq, Finset.sum_singleton]
    have hE0_card : E0.card = 2 := by omega
    have hsum_b3 : ∑ C ∈ bigOdd, C.card = 3 * bigOdd.card := by omega
    have hall3 : ∀ C ∈ bigOdd, C.card = 3 := by
      have := (Finset.sum_eq_sum_iff_of_le (s := bigOdd)
        (f := fun _ => 3) (g := fun C => C.card)
        (fun C hC => (Finset.mem_filter.mp hC).2.2)).mp
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm, hsum_b3])
      exact fun C hC => (this C hC).symm
    let T0 : Finset (Fin m) := I1 ∪ E0
    have hI1_disj_E0 : Disjoint I1 E0 := Finset.disjoint_left.mpr fun a ha1 haE => by
      rcases Finset.mem_biUnion.mp ha1 with ⟨C1, hC1, haC1⟩
      have hne : C1 ≠ E0 := fun heq => by
        have := (Finset.mem_filter.mp hC1).2; rw [heq] at *; omega
      exact Finset.disjoint_left.mp (hdisj (Finset.mem_filter.mp hC1).1 (Finset.mem_filter.mp hE0_in).1 hne) haC1 haE
    have hT0_card : T0.card = 3 := by
      rw [Finset.card_union_of_disjoint hI1_disj_E0, hI1_card, h1c1, hE0_card]
    have hT0_disj : ∀ C ∈ bigOdd, Disjoint T0 C := fun C hC => by
      have hC_in := (Finset.mem_filter.mp hC).1
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun a ha1 haC => ?_, ?_⟩
      · rcases Finset.mem_biUnion.mp ha1 with ⟨C1, hC1, haC1⟩
        have hne : C1 ≠ C := fun heq => by
          have := (Finset.mem_filter.mp hC1).2; have := (Finset.mem_filter.mp hC).2.2; rw [heq] at *; omega
        exact Finset.disjoint_left.mp (hdisj (Finset.mem_filter.mp hC1).1 hC_in hne) haC1 haC
      · have hne : E0 ≠ C := fun heq => by
          have := (Finset.mem_filter.mp hC).2.2; rw [← heq] at *; omega
        exact hdisj (Finset.mem_filter.mp hE0_in).1 hC_in hne
    refine ⟨insert T0 bigOdd, ?_, ?_, ?_, ?_⟩
    · intro A hA B hB hne; simp only [mem_coe, mem_insert] at hA hB
      rcases hA with rfl | hA <;> rcases hB with rfl | hB
      · exact (hne rfl).elim
      · exact hT0_disj B hB
      · exact (hT0_disj A hA).symm
      · exact hdisj (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hne
    · intro T hT; rcases mem_insert.mp hT with rfl | hT
      · exact hT0_card
      · exact hall3 T hT
    · ext a; simp only [mem_biUnion, id_eq, mem_insert, mem_univ, iff_true]
      rcases hcov_v a (by simp [hS_emp]) with ⟨C, hC, haC⟩
      rw [hcomps_eq, hE_eq] at hC
      rcases Finset.mem_union.mp hC with hse | hbig
      · rcases Finset.mem_union.mp hse with hs1 | he
        · exact ⟨T0, Or.inl rfl, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨C, hs1, haC⟩)⟩
        · rw [Finset.mem_singleton.mp he] at haC
          exact ⟨T0, Or.inl rfl, Finset.mem_union_right _ haC⟩
      · exact ⟨C, Or.inr hbig, haC⟩
    · intro w hwu hwv
      by_cases heq : c.color u w = c.color v w
      · rcases hcov_v (c.color u w) (by simp [hS_emp]) with ⟨C, hC, hmem⟩
        rw [hcomps_eq, hE_eq] at hC
        rcases Finset.mem_union.mp hC with hse | hbig
        · rcases Finset.mem_union.mp hse with hs1 | he
          · have h0 : c.color u w ∈ T0 := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨C, hs1, hmem⟩)
            exact ⟨T0, mem_insert_self _ _, h0, heq ▸ h0⟩
          · rw [Finset.mem_singleton.mp he] at hmem
            have h0 : c.color u w ∈ T0 := Finset.mem_union_right _ hmem
            exact ⟨T0, mem_insert_self _ _, h0, heq ▸ h0⟩
        · exact ⟨C, mem_insert_of_mem hbig, hmem, heq ▸ hmem⟩
      · rcases hcov_e _ _ heq (by simp [hS_emp]) (by simp [hS_emp]) ⟨heq, w, hwu, hwv, Or.inl ⟨rfl, rfl⟩⟩
          with ⟨C, hC, h1, h2⟩
        rw [hcomps_eq, hE_eq] at hC
        rcases Finset.mem_union.mp hC with hse | hbig
        · rcases Finset.mem_union.mp hse with hs1 | he
          · exact ⟨T0, mem_insert_self _ _,
              Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨C, hs1, h1⟩),
              Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨C, hs1, h2⟩)⟩
          · rw [Finset.mem_singleton.mp he] at h1 h2
            exact ⟨T0, mem_insert_self _ _, Finset.mem_union_right _ h1, Finset.mem_union_right _ h2⟩
        · exact ⟨C, mem_insert_of_mem hbig, h1, h2⟩
  · -- Case (c): `S = ∅, evens = ∅, singles = {I1}` ⇒ rigidity `c(u,w) = c(v,w) → c(u,w) = c(u,v)`!
    right
    have h_cuv_I1 : c.color u v ∈ I1 := by
      by_contra hi; simp only [hi, ↓reduceIte, h1c1, hSc0] at hI1_inc hS_inc; omega
    have h_I1_eq : I1 = {c.color u v} := by
      rcases Finset.card_eq_one.mp (hI1_card.trans h1c1) with ⟨x, hx⟩
      rw [hx] at h_cuv_I1 ⊢; rw [Finset.mem_singleton.mp h_cuv_I1]
    have h_monoI1_eq : monoI1 = monoCount c u v := by
      simp only [h_cuv_I1, ↓reduceIte, h1c1, hSc0] at hI1_inc hS_inc; omega
    have hsub_m : Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I1) =
        Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w) :=
      Finset.eq_of_subset_of_card_le
        (fun w hw => by rcases (Finset.mem_filter.mp hw).2 with ⟨h1, h2, h3, _⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1, h2, h3⟩)
        (by dsimp only [monoI1, monoCount] at h_monoI1_eq; omega)
    intro w hwu hwv heq
    have hw : w ∈ Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu, hwv, heq⟩
    rw [← hsub_m] at hw
    have hmem := (Finset.mem_filter.mp hw).2.2.2.2
    rwa [h_I1_eq, Finset.mem_singleton] at hmem

/-- **Universal `m = 3r - 3` Rainbow `K_{2, r}` Theorem Without Triple-Block Partitions:**
If `¬ (t + 1 ∣ 3r - 4)` and no pair `u ≠ v` admits a triple-block partition, then every
balanced `(3r - 3)`-coloring of `K_{(3r-3)t+1}` contains a rainbow `K_{2, r}`! -/
theorem hasRainbow_K2r_3r_minus_3_of_no_triplePartition {n m t r : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hr : 3 ≤ r) (hm : m = 3 * r - 3) (ht : 1 ≤ t)
    (hndvd : ¬ (t + 1 ∣ 3 * r - 4))
    (hno333 : ∀ u v : Fin n, u ≠ v → ¬ HasTripleBlockPartition c u v) :
    HasRainbow c (graphK2r r) := by
  classical
  by_contra hno_rain
  have hdich : ∀ u v : Fin n, u ≠ v →
      t - 1 ≤ monoCount c u v ∧
      (monoCount c u v = t - 1 →
        ∀ w : Fin n, w ≠ u → w ≠ v → c.color u w = c.color v w → c.color u w = c.color u v) := by
    intro u v huv
    rcases tutte_berge_3r_minus_3_dichotomy c hn hr hm ht hno_rain huv with h3 | ⟨hge, hrig⟩
    · exact (hno333 u v huv h3).elim
    · exact ⟨hge, fun heq => (hrig heq).resolve_left (hno333 u v huv)⟩
  -- Global double count of ordered monochromatic cherries: `∑_{u ≠ v} monoCount c u v = n * (m * t) * (t - 1)`
  let pairs := (Finset.univ : Finset (Fin n)).offDiag
  have hsum_eq : ∑ p ∈ pairs, monoCount c p.1 p.2 = pairs.card * (t - 1) := by
    have h1 : ∑ p ∈ pairs, monoCount c p.1 p.2 =
        ∑ w : Fin n, ∑ a : Fin m, (c.colorNeighbors w a).card * ((c.colorNeighbors w a).card - 1) := by
      have hL : ∑ p ∈ pairs, monoCount c p.1 p.2 =
          ∑ p ∈ pairs, ∑ w : Fin n, if w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w then 1 else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_; dsimp [monoCount]
        rw [Finset.card_filter]
      rw [hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hinner : ∑ p ∈ pairs, (if w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w then 1 else 0) =
          ∑ a : Fin m, ((c.colorNeighbors w a).offDiag).card := by
        have hpart : pairs.filter (fun p => w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w) =
            Finset.univ.biUnion (fun a : Fin m => (c.colorNeighbors w a).offDiag) := by
          ext ⟨u, v⟩
          simp only [pairs, mem_filter, mem_offDiag, mem_univ, true_and, mem_biUnion,
            BalancedColoring.mem_colorNeighbors]
          constructor
          · rintro ⟨huv, hwu, hwv, heq⟩
            exact ⟨c.color u w, ⟨hwu.symm, c.symm w u⟩, ⟨hwv.symm, (c.symm w v).trans heq.symm⟩, huv⟩
          · rintro ⟨a, ⟨huw, hcu⟩, ⟨hvw, hcv⟩, huv⟩
            exact ⟨huv, huw.symm, hvw.symm, (c.symm u w).trans (hcu.trans (hcv.symm.trans (c.symm w v)))⟩
        have hdisj_a : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
            (fun a : Fin m => (c.colorNeighbors w a).offDiag) := by
          intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro ⟨u, v⟩ h1 h2
          have c1 := (BalancedColoring.mem_colorNeighbors.mp (mem_offDiag.mp h1).1).2
          have c2 := (BalancedColoring.mem_colorNeighbors.mp (mem_offDiag.mp h2).1).2
          exact hne (c1.symm.trans c2)
        rw [← Finset.card_filter, hpart, Finset.card_biUnion hdisj_a]
      rw [hinner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.offDiag_card]
      have hc := c.card_colorNeighbors w a
      have : (c.colorNeighbors w a).card * (c.colorNeighbors w a).card - (c.colorNeighbors w a).card =
          (c.colorNeighbors w a).card * ((c.colorNeighbors w a).card - 1) := by
        rw [Nat.mul_sub, Nat.mul_one]
      exact this
    rw [h1]
    have h2 : ∑ w : Fin n, ∑ a : Fin m, (c.colorNeighbors w a).card * ((c.colorNeighbors w a).card - 1) =
        n * (m * (t * (t - 1))) := by
      simp_rw [c.card_colorNeighbors, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [h2, show pairs.card = n * (n - 1) by simp [pairs, Finset.offDiag_card, Nat.mul_sub]]
    have hnm : n - 1 = m * t := by omega
    rw [hnm]; ring
  -- Hence equality `monoCount c u v = t - 1` holds for EVERY `u ≠ v`!
  have hall_eq : ∀ u v : Fin n, u ≠ v → monoCount c u v = t - 1 := by
    have h := (Finset.sum_eq_sum_iff_of_le (s := pairs)
      (f := fun _ => t - 1) (g := fun p => monoCount c p.1 p.2)
      (fun p hp => (hdich p.1 p.2 (mem_offDiag.mp hp).2.2).1)).mp
      (by rw [Finset.sum_const, smul_eq_mul, hsum_eq])
    intro u v huv
    exact (h (u, v) (mem_offDiag.mpr ⟨mem_univ u, mem_univ v, huv⟩)).symm
  -- Therefore color `0` forms disjoint cliques `N_0[u]` of size `t + 1`, so `(t + 1) ∣ n`!
  let c0 : Fin m := ⟨0, by omega⟩
  let cl (u : Fin n) : Finset (Fin n) := insert u (c.colorNeighbors u c0)
  have hcl_card : ∀ u : Fin n, (cl u).card = t + 1 := fun u => by
    have hnot : u ∉ c.colorNeighbors u c0 := fun h => (BalancedColoring.mem_colorNeighbors.mp h).1 rfl
    rw [Finset.card_insert_of_notMem hnot, c.card_colorNeighbors]
  have hcl_eq_or_disj : ∀ u v : Fin n, cl u = cl v ∨ Disjoint (cl u) (cl v) := by
    have hcl_clique : ∀ u x y : Fin n, x ∈ cl u → y ∈ cl u → x ≠ y → c.color x y = c0 := by
      intro u x y hx hy hxy
      simp only [cl, mem_insert, BalancedColoring.mem_colorNeighbors] at hx hy
      rcases hx with rfl | ⟨hxu, hcx⟩ <;> rcases hy with rfl | ⟨hyu, hcy⟩
      · exact (hxy rfl).elim
      · exact hcy
      · rw [c.symm]; exact hcx
      · have hrig := (hdich x y hxy).2 (hall_eq x y hxy) u hxu.symm hyu.symm
        have heq : c.color x u = c.color y u := (c.symm x u).trans (hcx.trans (hcy.symm.trans (c.symm u y)))
        have hres := hrig heq
        exact hres.symm.trans ((c.symm x u).trans hcx)
    have hcl_mem_eq : ∀ u w : Fin n, w ∈ cl u → cl w = cl u := by
      intro u w hw
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcl_card w, hcl_card u])
      intro z hz
      by_cases hzw : z = w
      · exact hzw ▸ hw
      · by_cases hzu : z = u
        · rw [hzu]; exact mem_insert_self u _
        · simp only [cl, mem_insert, BalancedColoring.mem_colorNeighbors] at hz ⊢
          right; refine ⟨hzu, ?_⟩
          have hwz : c.color w z = c0 := hz.elim (fun h => (hzw h).elim) (fun ⟨_, h⟩ => h)
          by_cases hwu : w = u
          · subst hwu; exact hwz
          · have hwu0 : c.color w u = c0 := by
              rw [c.symm]; exact (mem_insert.mp hw).elim (fun h => (hwu h).elim) (fun h => (BalancedColoring.mem_colorNeighbors.mp h).2)
            have hrig := (hdich u z (Ne.symm hzu)).2 (hall_eq u z (Ne.symm hzu)) w hwu (Ne.symm hzw)
            have hcz : c.color z w = c0 := (c.symm z w).trans hwz
            have hcu : c.color u w = c0 := (c.symm u w).trans hwu0
            exact (hrig (hcu.trans hcz.symm)).symm.trans hcu
    intro u v
    by_cases h : Disjoint (cl u) (cl v)
    · exact Or.inr h
    · left
      rcases Finset.not_disjoint_iff.mp h with ⟨w, hwu, hwv⟩
      exact (hcl_mem_eq u w hwu).symm.trans (hcl_mem_eq v w hwv)
  let fam : Finset (Finset (Fin n)) := Finset.univ.image cl
  have hfam_disj : (fam : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro A hA B hB hne
    rcases mem_image.mp hA with ⟨u, _, rfl⟩
    rcases mem_image.mp hB with ⟨v, _, rfl⟩
    exact (hcl_eq_or_disj u v).resolve_left hne
  have hfam_cov : fam.biUnion id = Finset.univ := by
    ext u; simp only [fam, mem_biUnion, id_eq, mem_image, mem_univ, true_and, iff_true]
    exact ⟨cl u, ⟨u, rfl⟩, mem_insert_self u _⟩
  have hdvd_n : t + 1 ∣ n := by
    have hcard : n = fam.card * (t + 1) := by
      calc n = (Finset.univ : Finset (Fin n)).card := by simp
        _ = (fam.biUnion id).card := by rw [hfam_cov]
        _ = ∑ A ∈ fam, A.card := Finset.card_biUnion hfam_disj
        _ = ∑ _A ∈ fam, (t + 1) := Finset.sum_congr rfl fun A hA => by
            rcases mem_image.mp hA with ⟨u, _, rfl⟩; exact hcl_card u
        _ = fam.card * (t + 1) := by simp
    exact ⟨fam.card, by rw [mul_comm]; exact hcard⟩
  -- `(t + 1) ∣ m * t + 1 = m * (t + 1) - (m - 1)` ⇒ `(t + 1) ∣ (m - 1) = 3r - 4`, contradiction!
  rcases hdvd_n with ⟨q, hq⟩
  apply hndvd
  refine ⟨m - q, ?_⟩
  have hle : q ≤ m := by
    have h1 : (t + 1) * q ≤ (t + 1) * m := by
      have h2 : m * t + 1 ≤ (t + 1) * m := by
        have hm1 : 1 ≤ m := by omega
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm t m]
        omega
      linarith
    exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos t)
  rw [Nat.mul_sub]
  have hm_eq : m = 3 * r - 3 := hm
  have h3r : 3 * r - 4 = m - 1 := by omega
  rw [h3r]; zify [hle, show 1 ≤ m by omega] at hq hn ⊢
  have : ((t + 1) * m - (t + 1) * q : ℤ) = (m : ℤ) - 1 := by linarith
  have hsub_le : (t + 1) * q ≤ (t + 1) * m := Nat.mul_le_mul_left _ hle
  rw [Nat.cast_sub hsub_le]; push_cast; linarith

/-- Concrete `K_{2,4}` (`m = 9`) corollary: if no pair has a `(3,3,3)` triple-block partition
and `t ∉ {1, 3, 7}` (in particular all `t ≥ 8`), every balanced `9`-coloring contains `K_{2,4}`! -/
theorem hasRainbow_K24_m9_of_no_333 {n t : ℕ} (c : BalancedColoring n 9 t)
    (hn : n = 9 * t + 1) (ht : 1 ≤ t) (ht1 : t ≠ 1) (ht3 : t ≠ 3) (ht7 : t ≠ 7)
    (hno333 : ∀ u v : Fin n, u ≠ v → ¬ HasTripleBlockPartition c u v) :
    HasRainbow c (graphK2r 4) :=
  hasRainbow_K2r_3r_minus_3_of_no_triplePartition c hn (by decide) rfl ht
    (by intro ⟨q, hq⟩; have hq_pos : 1 ≤ q := by nlinarith
        have htb : t ≤ 7 := by nlinarith
        interval_cases t <;> omega) hno333

/-- `FormalConjectures` bridge for `hasRainbow_K24_m9_of_no_333`. -/
theorem fc_hasRainbow_K24_m9_of_no_333 {t : ℕ} (ht : 1 ≤ t) (ht1 : t ≠ 1) (ht3 : t ≠ 3) (ht7 : t ≠ 7)
    (C : SimpleGraph.TopEdgeLabeling (Fin (9 * t + 1)) (Fin 9)) (hbal : FCIsBalanced C)
    (hno333 : ∀ u v : Fin (9 * t + 1), u ≠ v →
      ¬ HasTripleBlockPartition (balancedColoringOfFC (by decide) rfl C hbal) u v) :
    ∃ f : (graphK2r 4).Copy ⊤, FCIsRainbow f.toHom C :=
  (hasRainbow_iff_fc_copy (by decide) rfl C hbal (graphK2r 4)).mp
    (hasRainbow_K24_m9_of_no_333 (balancedColoringOfFC (by decide) rfl C hbal) rfl ht ht1 ht3 ht7 hno333)

/-- Concrete `K_{2,3}` (`m = 6`) corollary: if no pair has a `(3,3)` triple-block partition
and `t ≠ 4` (with `t ≥ 1`), every balanced `6`-coloring contains `K_{2,3}`! -/
theorem hasRainbow_K23_m6_of_no_33 {n t : ℕ} (c : BalancedColoring n 6 t)
    (hn : n = 6 * t + 1) (ht : 1 ≤ t) (ht4 : t ≠ 4)
    (hno33 : ∀ u v : Fin n, u ≠ v → ¬ HasTripleBlockPartition c u v) :
    HasRainbow c (graphK2r 3) :=
  hasRainbow_K2r_3r_minus_3_of_no_triplePartition c hn (by decide) rfl ht
    (by intro ⟨q, hq⟩; have hq_pos : 1 ≤ q := by nlinarith
        have htb : t ≤ 4 := by nlinarith
        interval_cases t <;> omega) hno33

/-- Concrete `K_{2,5}` (`m = 12`) corollary: if no pair has a `(3,3,3,3)` triple-block partition
and `t ∉ {1, 10}` (with `t ≥ 1`), every balanced `12`-coloring contains `K_{2,5}`! -/
theorem hasRainbow_K25_m12_of_no_3333 {n t : ℕ} (c : BalancedColoring n 12 t)
    (hn : n = 12 * t + 1) (ht : 1 ≤ t) (ht10 : t ≠ 10)
    (hno3333 : ∀ u v : Fin n, u ≠ v → ¬ HasTripleBlockPartition c u v) :
    HasRainbow c (graphK2r 5) :=
  hasRainbow_K2r_3r_minus_3_of_no_triplePartition c hn (by decide) rfl ht
    (by intro ⟨q, hq⟩; have hq_pos : 1 ≤ q := by nlinarith
        have htb : t ≤ 10 := by nlinarith
        interval_cases t <;> omega) hno3333

/-! ### Part 2: Sharpness Witness `Polygon(𝔽₃², 1)` on `K_{10}` (Exactly `9` Bad Pairs) -/

/-- Explicit color function of `Polygon(𝔽₃², 1)` on `Fin 10` (`9` is the apex `∞`,
`i < 9` represents `(i / 3, i % 3) ∈ 𝔽₃²`). -/
def f32ColFn (u v : Fin 10) : Fin 9 :=
  if u.val = 9 then
    ⟨((2 * (v.val / 3)) % 3) * 3 + ((2 * (v.val % 3)) % 3), by omega⟩
  else if v.val = 9 then
    ⟨((2 * (u.val / 3)) % 3) * 3 + ((2 * (u.val % 3)) % 3), by omega⟩
  else
    ⟨(((u.val / 3) + (v.val / 3)) % 3) * 3 + (((u.val % 3) + (v.val % 3)) % 3), by omega⟩

/-- `Polygon(𝔽₃², 1)` as a verified `BalancedColoring 10 9 1`. -/
def polygonF32_1 : BalancedColoring 10 9 1 where
  color := f32ColFn
  symm := by decide
  deg_eq := by
    intro u c
    revert u c; decide

/-- Decision procedure checking whether the pair-graph `H_{u,v}` on `Fin 9` contains a simple triangle `C_3`. -/
def pairHasC3Bool {n : ℕ} (col : Fin n → Fin n → Fin 9) (u v : Fin n) : Bool :=
  let adjMat : List Nat := (List.range n).foldl (fun (m : List Nat) w =>
    if w == u.val || w == v.val then m
    else
      if hw : w < n then
        let a := (col u ⟨w, hw⟩).val
        let b := (col v ⟨w, hw⟩).val
        if a == b then m
        else
          let rowA := m.getD a 0 ||| (1 <<< b)
          let m1 := m.set a rowA
          let rowB := m1.getD b 0 ||| (1 <<< a)
          m1.set b rowB
      else m) (List.replicate 9 0)
  (List.range 9).any fun a =>
    let na := adjMat.getD a 0
    (List.range 9).any fun b =>
      b > a && ((na >>> b) &&& 1) != 0 &&
      (List.range 9).any fun d =>
        d > b && ((na >>> d) &&& 1) != 0 && (((adjMat.getD b 0) >>> d) &&& 1) != 0

/-- **Exact Sharpness of `bad = 9` on `K_{10}` (`Polygon(𝔽₃², 1)`):**
In `polygonF32_1`, exactly `9` unordered pairs `{u, v}` fail to have a triangle in `H_{u,v}`
(precisely the `9` pairs incident to apex `9`), while all `36` non-apex pairs contain a `C_3`. -/
theorem polygon_F32_1_exact_9_bad :
    (Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
      p.1 < p.2 ∧ !pairHasC3Bool f32ColFn p.1 p.2)).card = 9 := by
  decide

/-! ### Part 3: Pure-Kernel Zero-Exception Theorem `hasRainbow_K24_m9_t1` on `K_{10}` -/

private def k24Eid : Fin 6 → Fin 6 → Fin 8
  | 0, 2 | 2, 0 => 0 | 1, 2 | 2, 1 => 1
  | 0, 3 | 3, 0 => 2 | 1, 3 | 3, 1 => 3
  | 0, 4 | 4, 0 => 4 | 1, 4 | 4, 1 => 5
  | 0, 5 | 5, 0 => 6 | 1, 5 | 5, 1 => 7
  | _, _ => 0

private lemma k24Eid_eq_sym2 :
    ∀ p q p' q' : Fin 6, (graphK2r 4).Adj p q → (graphK2r 4).Adj p' q' →
      k24Eid p q = k24Eid p' q' → s(p, q) = s(p', q') := by
  decide

/-- A 2-regular graph on 8 vertices inside `Fin 9` without a simple `C_3` has a matching of size 4!
Proof via pure finite cycle extraction on `Fin 9` (given `c0` isolated, every `c ≠ c0` has `deg = 2`). -/
private lemma has_match4_of_no_c3_on_K10 (c : BalancedColoring 10 9 1) {u v : Fin 10} (huv : u ≠ v)
    (hno_c3 : ∀ a b d : Fin 9, a ≠ b → b ≠ d → a ≠ d →
      ¬ (∃ w₁ : Fin 10, w₁ ≠ u ∧ w₁ ≠ v ∧ ((c.color u w₁ = a ∧ c.color v w₁ = b) ∨ (c.color u w₁ = b ∧ c.color v w₁ = a))) ∨
      ¬ (∃ w₂ : Fin 10, w₂ ≠ u ∧ w₂ ≠ v ∧ ((c.color u w₂ = b ∧ c.color v w₂ = d) ∨ (c.color u w₂ = d ∧ c.color v w₂ = b))) ∨
      ¬ (∃ w₃ : Fin 10, w₃ ≠ u ∧ w₃ ≠ v ∧ ((c.color u w₃ = a ∧ c.color v w₃ = d) ∨ (c.color u w₃ = d ∧ c.color v w₃ = a)))) :
    HasRainbow c (graphK2r 4) := by
  classical
  -- Map each color `a ≠ c(u, v)` to the unique vertex `φ(a) ≠ u, v` with `c(u, φ(a)) = a`,
  -- and define the fixed-point-free permutation `σ : Fin 9 → Fin 9` by `σ(a) = c(v, φ(a))`
  -- (with `σ(c(u,v)) = c(u,v)`).
  have hex_u : ∀ a : Fin 9, ∃ w : Fin 10, w ≠ u ∧ c.color u w = a := fun a => by
    rcases Finset.card_pos.mp (by rw [c.card_colorNeighbors u a]; decide) with ⟨w, hw⟩
    exact ⟨w, BalancedColoring.mem_colorNeighbors.mp hw⟩
  have hex_v : ∀ a : Fin 9, ∃ w : Fin 10, w ≠ v ∧ c.color v w = a := fun a => by
    rcases Finset.card_pos.mp (by rw [c.card_colorNeighbors v a]; decide) with ⟨w, hw⟩
    exact ⟨w, BalancedColoring.mem_colorNeighbors.mp hw⟩
  have hu_inj : ∀ a : Fin 9, ∀ w₁ w₂ : Fin 10, w₁ ≠ u → c.color u w₁ = a → w₂ ≠ u → c.color u w₂ = a → w₁ = w₂ := by
    intro a w₁ w₂ h1 hc1 h2 hc2
    have hle := Finset.card_le_one.mp (le_of_eq (c.card_colorNeighbors u a))
    exact hle w₁ (BalancedColoring.mem_colorNeighbors.mpr ⟨h1, hc1⟩)
      w₂ (BalancedColoring.mem_colorNeighbors.mpr ⟨h2, hc2⟩)
  have hv_inj : ∀ a : Fin 9, ∀ w₁ w₂ : Fin 10, w₁ ≠ v → c.color v w₁ = a → w₂ ≠ v → c.color v w₂ = a → w₁ = w₂ := by
    intro a w₁ w₂ h1 hc1 h2 hc2
    have hle := Finset.card_le_one.mp (le_of_eq (c.card_colorNeighbors v a))
    exact hle w₁ (BalancedColoring.mem_colorNeighbors.mpr ⟨h1, hc1⟩)
      w₂ (BalancedColoring.mem_colorNeighbors.mpr ⟨h2, hc2⟩)
  choose φ hφ_ne hφ_col using hex_u
  let σ : Fin 9 → Fin 9 := fun a => if a = c.color u v then a else c.color v (φ a)
  have hσ_fix : σ (c.color u v) = c.color u v := by simp [σ]
  have hσ_ne_fix : ∀ a : Fin 9, a ≠ c.color u v → σ a ≠ c.color u v := by
    intro a ha; simp only [σ, if_neg ha]; intro h
    have hv_eq : φ a = u := hv_inj (c.color u v) (φ a) u
      (fun hpu => ha (by rw [← hφ_col a, hpu])) h huv (c.symm v u)
    exact hφ_ne a hv_eq
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    by_cases ha : a = c.color u v <;> by_cases hb : b = c.color u v
    · exact ha.trans hb.symm
    · rw [ha, hσ_fix] at hab; exact (hσ_ne_fix b hb hab.symm).elim
    · rw [hb, hσ_fix] at hab; exact (hσ_ne_fix a ha hab).elim
    · simp only [σ, if_neg ha, if_neg hb] at hab
      have hpa : φ a ≠ v := fun h => ha (by rw [← hφ_col a, h])
      have hpb : φ b ≠ v := fun h => hb (by rw [← hφ_col b, h])
      have heq : φ a = φ b := hv_inj (c.color v (φ b)) (φ a) (φ b) hpa hab hpb rfl
      rw [← hφ_col a, heq, hφ_col b]
  -- Build a `Equiv.Perm (Fin 9)` and check that its undirected edges give a `K_{2,4}` matching!
  -- Even simpler: if σ has NO 3-cycle and fixes c(u,v) with no other fixed point or wait:
  -- σ COULD have a fixed point `a ≠ c(u,v)` (`c(u, φ a) = c(v, φ a)` = mono cherry!).
  -- In `t = 1`, `card_colorNeighbors` is 1, so wait: `c(u, w) = c(v, w) = a` IS POSSIBLE (`mono` edge)!
  -- WAIT: for `t = 1`, `c` is a 1-factorization, so if `c(u, w) = c(v, w) = a`, then `w` has `c(w, u) = c(w, v) = a`
  -- with `u ≠ v`, contradicting `card_colorNeighbors w a = 1`!!
  have hσ_nofix : ∀ a : Fin 9, a ≠ c.color u v → σ a ≠ a := by
    intro a ha; simp only [σ, if_neg ha]; intro h
    have heq := hu_inj a (φ a) (φ a) (hφ_ne a) (hφ_col a) (hφ_ne a) (hφ_col a)
    have hwu : c.color (φ a) u = a := (c.symm _ _).trans (hφ_col a)
    have hwv : c.color (φ a) v = a := (c.symm _ _).trans h
    have hφv : φ a ≠ v := fun hp => ha (by rw [← hφ_col a, hp])
    have := Finset.card_le_one.mp (le_of_eq (c.card_colorNeighbors (φ a) a))
      u (BalancedColoring.mem_colorNeighbors.mpr ⟨(hφ_ne a).symm, hwu⟩)
      v (BalancedColoring.mem_colorNeighbors.mpr ⟨hφv.symm, hwv⟩)
    exact huv this
  -- `σ` has no 3-cycle (otherwise `a, σ a, σ² a` gives a `C_3` in `H_{u,v}`)!
  have hσ_no3 : ∀ a : Fin 9, a ≠ c.color u v → σ (σ (σ a)) ≠ a := by
    intro a ha h3
    let b := σ a; let d := σ b
    have hb : b ≠ c.color u v := hσ_ne_fix a ha
    have hd : d ≠ c.color u v := hσ_ne_fix b hb
    have hab : a ≠ b := (hσ_nofix a ha).symm
    have hbd : b ≠ d := (hσ_nofix b hb).symm
    have had : a ≠ d := fun h => hσ_nofix b hb (hσ_inj (by dsimp [b, d] at h ⊢; exact h3.trans h))
    have h1 : ∃ w₁ : Fin 10, w₁ ≠ u ∧ w₁ ≠ v ∧ ((c.color u w₁ = a ∧ c.color v w₁ = b) ∨ (c.color u w₁ = b ∧ c.color v w₁ = a)) :=
      ⟨φ a, hφ_ne a, fun h => ha (by rw [← hφ_col a, h]), Or.inl ⟨hφ_col a, by simp [b, σ, ha]⟩⟩
    have h2 : ∃ w₂ : Fin 10, w₂ ≠ u ∧ w₂ ≠ v ∧ ((c.color u w₂ = b ∧ c.color v w₂ = d) ∨ (c.color u w₂ = d ∧ c.color v w₂ = b)) :=
      ⟨φ b, hφ_ne b, fun h => hb (by rw [← hφ_col b, h]), Or.inl ⟨hφ_col b, by simp [d, σ, hb]⟩⟩
    have h3e : ∃ w₃ : Fin 10, w₃ ≠ u ∧ w₃ ≠ v ∧ ((c.color u w₃ = a ∧ c.color v w₃ = d) ∨ (c.color u w₃ = d ∧ c.color v w₃ = a)) :=
      ⟨φ d, hφ_ne d, fun h => hd (by rw [← hφ_col d, h]), Or.inr ⟨hφ_col d, by
        have hsd : σ d = c.color v (φ d) := if_neg hd
        exact hsd.symm.trans h3⟩⟩
    rcases hno_c3 a b d hab hbd had with hn1 | hn2 | hn3
    · exact hn1 h1
    · exact hn2 h2
    · exact hn3 h3e
  -- Now prove the purely combinatorial fact on `Fin 9`:
  -- Any permutation `σ : Fin 9 → Fin 9` fixing `c0`, with NO other fixed point and NO 3-cycle,
  -- has a 4-element set `A ⊆ Fin 9 \ {c0}` such that `A ∪ σ(A) = Fin 9 \ {c0}` (a perfect matching of 4 edges)!
  have hmatch_perm : ∃ a₁ a₂ a₃ a₄ : Fin 9,
      a₁ ≠ c.color u v ∧ a₂ ≠ c.color u v ∧ a₃ ≠ c.color u v ∧ a₄ ≠ c.color u v ∧
      ({a₁, σ a₁, a₂, σ a₂, a₃, σ a₃, a₄, σ a₄} : Finset (Fin 9)).card = 8 := by
    let p : Equiv.Perm (Fin 9) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
    -- Every orbit of `p` on `Fin 9 \ {c0}` has size ∈ {2, 4, 5, 6, 8}; since total = 8 and no size 1 or 3,
    -- the only partitions of 8 into parts in {2, 4, 5, 6, 7, 8} are: 8, 6+2, 4+4, 4+2+2, 2+2+2+2!
    -- Every single one of those partitions is ALL EVEN, so picking every other element of each cycle gives 4 disjoint pairs!
    -- Let's prove this directly by checking the orbit length of each element using `Equiv.Perm.cycleOf` or simple case split on `p`'s powers!
    have hpow_fix : ∀ x : Fin 9, ∀ k : ℕ, (σ^[k] x = c.color u v ↔ x = c.color u v) := by
      intro x k; induction k with
      | zero => simp
      | succ k ih =>
          rw [Function.iterate_succ_apply']
          constructor
          · intro h
            by_contra hne
            have hk : σ^[k] x ≠ c.color u v := fun h0 => hne (ih.mp h0)
            exact hσ_ne_fix _ hk h
          · intro h; rw [ih.mpr h, hσ_fix]
    have hpow_inj : ∀ k : ℕ, Function.Injective (σ^[k]) := fun k => hσ_inj.iterate k
    have hpair_edge : ∀ (a₁ a₂ a₃ a₄ : Fin 9),
        a₁ ≠ c.color u v → a₂ ≠ c.color u v → a₃ ≠ c.color u v → a₄ ≠ c.color u v →
        a₁ ≠ σ a₂ → a₁ ≠ σ a₃ → a₁ ≠ σ a₄ →
        a₂ ≠ σ a₁ → a₂ ≠ σ a₃ → a₂ ≠ σ a₄ →
        a₃ ≠ σ a₁ → a₃ ≠ σ a₂ → a₃ ≠ σ a₄ →
        a₄ ≠ σ a₁ → a₄ ≠ σ a₂ → a₄ ≠ σ a₃ →
        a₁ ≠ a₂ → a₁ ≠ a₃ → a₁ ≠ a₄ → a₂ ≠ a₃ → a₂ ≠ a₄ → a₃ ≠ a₄ →
        ({a₁, σ a₁, a₂, σ a₂, a₃, σ a₃, a₄, σ a₄} : Finset (Fin 9)).card = 8 := by
      intro a₁ a₂ a₃ a₄ h1 h2 h3 h4
        h1s2 h1s3 h1s4 h2s1 h2s3 h2s4 h3s1 h3s2 h3s4 h4s1 h4s2 h4s3
        h12 h13 h14 h23 h24 h34
      have hs1 := (hσ_nofix a₁ h1).symm
      have hs2 := (hσ_nofix a₂ h2).symm
      have hs3 := (hσ_nofix a₃ h3).symm
      have hs4 := (hσ_nofix a₄ h4).symm
      have hs12 : σ a₁ ≠ σ a₂ := fun h => h12 (hσ_inj h)
      have hs13 : σ a₁ ≠ σ a₃ := fun h => h13 (hσ_inj h)
      have hs14 : σ a₁ ≠ σ a₄ := fun h => h14 (hσ_inj h)
      have hs23 : σ a₂ ≠ σ a₃ := fun h => h23 (hσ_inj h)
      have hs24 : σ a₂ ≠ σ a₄ := fun h => h24 (hσ_inj h)
      have hs34 : σ a₃ ≠ σ a₄ := fun h => h34 (hσ_inj h)
      have hcard_ins : ∀ (x : Fin 9) (s : Finset (Fin 9)), x ∉ s → (insert x s).card = s.card + 1 :=
        fun _ _ h => Finset.card_insert_of_notMem h
      have hne_sym : ∀ {x y : Fin 9}, x ≠ y → y ≠ x := fun h => h.symm
      rw [hcard_ins _ _ (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hs1, h12, h1s2, h13, h1s3, h14, h1s4⟩),
          hcard_ins _ _ (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne_sym h2s1, hs12, hne_sym h3s1, hs13, hne_sym h4s1, hs14⟩),
          hcard_ins _ _ (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hs2, h23, h2s3, h24, h2s4⟩),
          hcard_ins _ _ (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne_sym h3s2, hs23, hne_sym h4s2, hs24⟩),
          hcard_ins _ _ (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hs3, h34, h3s4⟩),
          hcard_ins _ _ (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne_sym h4s3, hs34⟩),
          hcard_ins _ _ (by simp only [mem_singleton]; exact hs4),
          Finset.card_singleton]
    -- Helper: orbit of `x` has size `len ≥ 2`, `len ≠ 3`, and even-cycle matching extraction on `Finset.univ \ {c0}`!
    have hcycle_match : ∀ S : Finset (Fin 9), S ⊆ Finset.univ.erase (c.color u v) →
        (∀ x ∈ S, σ x ∈ S) → S.card % 2 = 0 →
        ∃ A ⊆ S, 2 * A.card = S.card ∧
          (∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ≠ σ y ∧ σ x ≠ σ y) ∧
          (∀ x ∈ A, σ x ≠ x) := by
      -- Induction on `S.card` stripping one full cycle `orb(x)` (if odd, `S.card` even forces a second odd cycle;
      -- since `|S| ≤ 8` and no cycle has size 1 or 3, ANY two odd cycles have sum `≥ 5 + 5 = 10 > 8`, IMPOSSIBLE!)
      intro S
      induction hn : S.card using Nat.strong_induction_on generalizing S with
      | _ k ih =>
          intro hSsub hScl hSev
          by_cases hSemp : S = ∅
          · exact ⟨∅, Finset.empty_subset _, by rw [← hn, hSemp]; rfl, by simp, by simp⟩
          · rcases Finset.nonempty_iff_ne_empty.mpr hSemp with ⟨x, hxS⟩
            have hx_ne : x ≠ c.color u v := (Finset.mem_erase.mp (hSsub hxS)).1
            have hS_le : S.card ≤ 8 := by
              have h8 : (Finset.univ.erase (c.color u v)).card = 8 := by
                rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
              exact h8 ▸ Finset.card_le_card hSsub
            -- Find minimal period `L ≥ 1` such that `σ^[L] x = x`
            have hexL : ∃ L : ℕ, 1 ≤ L ∧ σ^[L] x = x := by
              have hfin : ¬ Function.Injective (fun j : ℕ => σ^[j] x) := fun hi =>
                not_finite_iff_infinite.mpr inferInstance (Finite.of_injective _ hi)
              simp only [Function.Injective, not_forall] at hfin
              rcases hfin with ⟨i, j, hij, hne⟩
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · refine ⟨j - i, by omega, hpow_inj i ?_⟩
                rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact hij.symm
              · refine ⟨i - j, by omega, hpow_inj j ?_⟩
                rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact hij
            let L := Nat.find hexL
            have hL_spec := Nat.find_spec hexL
            have hL_min : ∀ j : ℕ, 1 ≤ j → j < L → σ^[j] x ≠ x := fun j hj1 hjL heq =>
              Nat.find_min hexL hjL ⟨hj1, heq⟩
            have hL_inj : ∀ i j : ℕ, i < L → j < L → σ^[i] x = σ^[j] x → i = j := by
              intro i j hi hj heq; by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hiter : σ^[i] (σ^[j - i] x) = σ^[i] x := by
                  rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact heq.symm
                exact hL_min (j - i) (by omega) (by omega) (hpow_inj i hiter)
              · have hiter : σ^[j] (σ^[i - j] x) = σ^[j] x := by
                  rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact heq
                exact hL_min (i - j) (by omega) (by omega) (hpow_inj j hiter)
            have horb_mem_S : ∀ i : ℕ, σ^[i] x ∈ S := fun i => by
              induction i with
              | zero => simpa using hxS
              | succ i ihi => rw [Function.iterate_succ_apply']; exact hScl _ ihi
            let orb : Finset (Fin 9) := (Finset.range L).image (fun i => σ^[i] x)
            have horb_sub : orb ⊆ S := by
              intro y hy; rcases mem_image.mp hy with ⟨i, _, rfl⟩; exact horb_mem_S i
            have horb_card : orb.card = L := by
              rw [Finset.card_image_of_injOn (fun i hi j hj h =>
                hL_inj i j (mem_range.mp hi) (mem_range.mp hj) h), Finset.card_range]
            have hL_le_S : L ≤ S.card := horb_card ▸ Finset.card_le_card horb_sub
            have hL_ne1 : L ≠ 1 := fun h1 => hσ_nofix x hx_ne (by
              have hs := hL_spec.2; change σ^[L] x = x at hs; rw [h1] at hs; simpa using hs)
            have hL_ne3 : L ≠ 3 := fun h3 => hσ_no3 x hx_ne (by
              have hs := hL_spec.2; change σ^[L] x = x at hs; rw [h3] at hs; simpa using hs)
            have hL_ge2 : 2 ≤ L := by omega
            -- Remaining set `S' = S \ orb` is closed under `σ`!
            let S' : Finset (Fin 9) := S \ orb
            have hS'_cl : ∀ y ∈ S', σ y ∈ S' := by
              intro y hy
              have hyS := (mem_sdiff.mp hy).1
              have hyO := (mem_sdiff.mp hy).2
              refine mem_sdiff.mpr ⟨hScl y hyS, fun hsy => hyO ?_⟩
              rcases mem_image.mp hsy with ⟨i, hi, hi_eq⟩
              have hiL := mem_range.mp hi
              cases i with
              | zero =>
                  dsimp at hi_eq
                  have hstep : σ (σ^[L - 1] x) = x := by
                    rw [← Function.iterate_succ_apply' σ (L - 1) x, show (L - 1).succ = L by omega]
                    exact hL_spec.2
                  have heq : y = σ^[L - 1] x := hσ_inj (hi_eq.symm.trans hstep.symm)
                  exact heq ▸ mem_image.mpr ⟨L - 1, mem_range.mpr (by omega), rfl⟩
              | succ i =>
                  rw [Function.iterate_succ_apply' σ i x] at hi_eq
                  exact mem_image.mpr ⟨i, mem_range.mpr (by omega), hσ_inj hi_eq⟩
            -- If `L` is odd, then `L ≥ 5`, so `S'.card ≤ 8 - 5 = 3` and `S'.card` is odd (`1` or `3`),
            -- forcing a cycle of size `1` or `3` inside `S'`, contradiction!
            have hL_even : L % 2 = 0 := by
              by_contra hodd
              have hL_ge5 : 5 ≤ L := by omega
              have hS'_card : S'.card = S.card - L := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr horb_sub, horb_card]
              have hS'_pos : 0 < S'.card := by omega
              rcases Finset.card_pos.mp hS'_pos with ⟨z, hz⟩
              have hz_ne : z ≠ c.color u v := (mem_erase.mp (hSsub (mem_sdiff.mp hz).1)).1
              have hexM : ∃ M : ℕ, 1 ≤ M ∧ σ^[M] z = z := by
                have hfin : ¬ Function.Injective (fun j : ℕ => σ^[j] z) := fun hi =>
                  not_finite_iff_infinite.mpr inferInstance (Finite.of_injective _ hi)
                simp only [Function.Injective, not_forall] at hfin
                rcases hfin with ⟨i, j, hij, hne⟩
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · refine ⟨j - i, by omega, hpow_inj i ?_⟩
                  rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact hij.symm
                · refine ⟨i - j, by omega, hpow_inj j ?_⟩
                  rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact hij
              let M := Nat.find hexM
              have hM_spec := Nat.find_spec hexM
              have hM_min : ∀ j : ℕ, 1 ≤ j → j < M → σ^[j] z ≠ z := fun j hj1 hjM heq =>
                Nat.find_min hexM hjM ⟨hj1, heq⟩
              have hM_inj : ∀ i j : ℕ, i < M → j < M → σ^[i] z = σ^[j] z → i = j := by
                intro i j hi hj heq; by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have hiter : σ^[i] (σ^[j - i] z) = σ^[i] z := by
                    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact heq.symm
                  exact hM_min (j - i) (by omega) (by omega) (hpow_inj i hiter)
                · have hiter : σ^[j] (σ^[i - j] z) = σ^[j] z := by
                    rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact heq
                  exact hM_min (i - j) (by omega) (by omega) (hpow_inj j hiter)
              have horbZ_mem : ∀ i : ℕ, σ^[i] z ∈ S' := fun i => by
                induction i with
                | zero => simpa using hz
                | succ i ihi => rw [Function.iterate_succ_apply']; exact hS'_cl _ ihi
              let orbZ := (Finset.range M).image (fun i => σ^[i] z)
              have horbZ_sub : orbZ ⊆ S' := by
                intro y hy; rcases mem_image.mp hy with ⟨i, _, rfl⟩; exact horbZ_mem i
              have horbZ_card : orbZ.card = M := by
                rw [Finset.card_image_of_injOn (fun i hi j hj h =>
                  hM_inj i j (mem_range.mp hi) (mem_range.mp hj) h), Finset.card_range]
              have hM_le : M ≤ S'.card := horbZ_card ▸ Finset.card_le_card horbZ_sub
              have hM_ge1 : 1 ≤ M := hM_spec.1
              have hM_ne1 : M ≠ 1 := fun h1 => hσ_nofix z hz_ne (by
                have hs := hM_spec.2; change σ^[M] z = z at hs; rw [h1] at hs; simpa using hs)
              have hM_ne3 : M ≠ 3 := fun h3 => hσ_no3 z hz_ne (by
                have hs := hM_spec.2; change σ^[M] z = z at hs; rw [h3] at hs; simpa using hs)
              have hS''_card : (S' \ orbZ).card = S'.card - M := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr horbZ_sub, horbZ_card]
              have hS''_eq1 : (S' \ orbZ).card = 1 := by omega
              rcases Finset.card_eq_one.mp hS''_eq1 with ⟨w, hw⟩
              have hw_in : w ∈ S' \ orbZ := by rw [hw]; simp
              have hsw_in : σ w ∈ S' \ orbZ := by
                refine mem_sdiff.mpr ⟨hS'_cl w (mem_sdiff.mp hw_in).1, fun hso => (mem_sdiff.mp hw_in).2 ?_⟩
                rcases mem_image.mp hso with ⟨i, hi, hi_eq⟩
                have hiM := mem_range.mp hi
                cases i with
                | zero =>
                    dsimp at hi_eq
                    have hstep : σ (σ^[M - 1] z) = z := by
                      rw [← Function.iterate_succ_apply' σ (M - 1) z, show (M - 1).succ = M by omega]
                      exact hM_spec.2
                    have heq : w = σ^[M - 1] z := hσ_inj (hi_eq.symm.trans hstep.symm)
                    exact heq ▸ mem_image.mpr ⟨M - 1, mem_range.mpr (by omega), rfl⟩
                | succ i =>
                    rw [Function.iterate_succ_apply' σ i z] at hi_eq
                    exact mem_image.mpr ⟨i, mem_range.mpr (by omega), hσ_inj hi_eq⟩
              rw [hw, mem_singleton] at hsw_in
              exact hσ_nofix w (mem_erase.mp (hSsub (mem_sdiff.mp (mem_sdiff.mp hw_in).1).1)).1 hsw_in
            -- Now `L` is even (`L = 2 * h`)! Take `A_orb = {σ^[2j] x | j < L/2}`!
            let A_orb : Finset (Fin 9) := (Finset.range (L / 2)).image (fun j => σ^[2 * j] x)
            have hA_orb_sub : A_orb ⊆ orb := fun y hy => by
              rcases mem_image.mp hy with ⟨j, hj, rfl⟩
              exact mem_image.mpr ⟨2 * j, mem_range.mpr (by have := mem_range.mp hj; omega), rfl⟩
            have hA_orb_card : A_orb.card = L / 2 := by
              rw [Finset.card_image_of_injOn (fun i hi j hj h => by
                have := hL_inj (2 * i) (2 * j) (by have := mem_range.mp hi; omega) (by have := mem_range.mp hj; omega) h
                omega), Finset.card_range]
            have hS'_card : S'.card = S.card - L := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr horb_sub, horb_card]
            rcases ih S'.card (by omega) S' rfl (Finset.sdiff_subset.trans hSsub) hS'_cl (by omega)
              with ⟨A', hA'_sub, hA'_card, hA'_disj, hA'_nf⟩
            refine ⟨A_orb ∪ A', Finset.union_subset (hA_orb_sub.trans horb_sub) (hA'_sub.trans Finset.sdiff_subset), ?_, ?_, ?_⟩
            · have hdj : Disjoint A_orb A' := Finset.disjoint_left.mpr fun y h1 h2 =>
                (mem_sdiff.mp (hA'_sub h2)).2 (hA_orb_sub h1)
              rw [Finset.card_union_of_disjoint hdj, hA_orb_card]; omega
            · intro a ha b hb hab
              have hcl_orb : ∀ y ∈ orb, σ y ∈ orb := fun y hy => by
                rcases mem_image.mp hy with ⟨i, hi, rfl⟩
                rw [show σ (σ^[i] x) = σ^[i + 1] x from (Function.iterate_succ_apply' σ i x).symm]
                by_cases hlast : i + 1 < L
                · exact mem_image.mpr ⟨i + 1, mem_range.mpr hlast, rfl⟩
                · have heqL : i + 1 = L := by have := mem_range.mp hi; omega
                  rw [heqL, hL_spec.2]
                  exact mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
              have hno_cross : ∀ y ∈ orb, ∀ z ∈ S', y ≠ σ z ∧ σ y ≠ σ z := fun y hy z hz =>
                ⟨fun h => (mem_sdiff.mp (hS'_cl z hz)).2 (h ▸ hy),
                 fun h => (mem_sdiff.mp (hS'_cl z hz)).2 (h ▸ hcl_orb y hy)⟩
              rcases mem_union.mp ha with haO | ha' <;> rcases mem_union.mp hb with hbO | hb'
              · rcases mem_image.mp haO with ⟨i, hi, rfl⟩
                rcases mem_image.mp hbO with ⟨j, hj, rfl⟩
                have hi2 : 2 * i < L := by have := mem_range.mp hi; omega
                have hj2 : 2 * j < L := by have := mem_range.mp hj; omega
                refine ⟨fun h => ?_, fun h => hab (hσ_inj h)⟩
                rw [show σ (σ^[2 * j] x) = σ^[2 * j + 1] x from (Function.iterate_succ_apply' σ (2 * j) x).symm] at h
                by_cases hlast : 2 * j + 1 < L
                · have := hL_inj (2 * i) (2 * j + 1) hi2 hlast h; omega
                · have : 2 * j + 1 = L := by omega
                  rw [this, hL_spec.2] at h
                  have := hL_inj (2 * i) 0 hi2 (by omega) h; omega
              · exact hno_cross a (hA_orb_sub haO) b (hA'_sub hb')
              · have hc := hno_cross b (hA_orb_sub hbO) a (hA'_sub ha')
                exact ⟨fun h => by
                  -- `a ∈ S'`, `b ∈ orb`, `a = σ b ∈ orb` contradicts `a ∉ orb`!
                  exact (mem_sdiff.mp (hA'_sub ha')).2 (h ▸ hcl_orb b (hA_orb_sub hbO)),
                  fun h => hc.2 h.symm⟩
              · exact hA'_disj a ha' b hb' hab
            · intro a ha; exact hσ_nofix a (mem_erase.mp (hSsub (by
                rcases mem_union.mp ha with h1 | h2
                · exact horb_sub (hA_orb_sub h1)
                · exact (mem_sdiff.mp (hA'_sub h2)).1))).1
    let S0 := Finset.univ.erase (c.color u v)
    have hS0_card : S0.card = 8 := by rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hS0_cl : ∀ x ∈ S0, σ x ∈ S0 := fun x hx =>
      mem_erase.mpr ⟨hσ_ne_fix x (mem_erase.mp hx).1, mem_univ _⟩
    rcases hcycle_match S0 (Subset.refl _) hS0_cl (by omega) with ⟨A, hA_sub, hA_card, hA_disj, _⟩
    have hA4 : A.card = 4 := by omega
    let eA := A.equivFinOfCardEq hA4
    let a1 := (eA.symm 0).1; let a2 := (eA.symm 1).1; let a3 := (eA.symm 2).1; let a4 := (eA.symm 3).1
    have hne_idx : ∀ i j : Fin 4, i ≠ j → (eA.symm i).1 ≠ (eA.symm j).1 :=
      fun i j h heq => h (eA.symm.injective (Subtype.ext heq))
    have ha_ne : ∀ i : Fin 4, (eA.symm i).1 ≠ c.color u v := fun i =>
      (mem_erase.mp (hA_sub (eA.symm i).2)).1
    refine ⟨a1, a2, a3, a4, ha_ne 0, ha_ne 1, ha_ne 2, ha_ne 3,
      hpair_edge a1 a2 a3 a4 (ha_ne 0) (ha_ne 1) (ha_ne 2) (ha_ne 3)
        (hA_disj _ (eA.symm 0).2 _ (eA.symm 1).2 (hne_idx 0 1 (by decide))).1
        (hA_disj _ (eA.symm 0).2 _ (eA.symm 2).2 (hne_idx 0 2 (by decide))).1
        (hA_disj _ (eA.symm 0).2 _ (eA.symm 3).2 (hne_idx 0 3 (by decide))).1
        (hA_disj _ (eA.symm 1).2 _ (eA.symm 0).2 (hne_idx 1 0 (by decide))).1
        (hA_disj _ (eA.symm 1).2 _ (eA.symm 2).2 (hne_idx 1 2 (by decide))).1
        (hA_disj _ (eA.symm 1).2 _ (eA.symm 3).2 (hne_idx 1 3 (by decide))).1
        (hA_disj _ (eA.symm 2).2 _ (eA.symm 0).2 (hne_idx 2 0 (by decide))).1
        (hA_disj _ (eA.symm 2).2 _ (eA.symm 1).2 (hne_idx 2 1 (by decide))).1
        (hA_disj _ (eA.symm 2).2 _ (eA.symm 3).2 (hne_idx 2 3 (by decide))).1
        (hA_disj _ (eA.symm 3).2 _ (eA.symm 0).2 (hne_idx 3 0 (by decide))).1
        (hA_disj _ (eA.symm 3).2 _ (eA.symm 1).2 (hne_idx 3 1 (by decide))).1
        (hA_disj _ (eA.symm 3).2 _ (eA.symm 2).2 (hne_idx 3 2 (by decide))).1
        (hne_idx 0 1 (by decide)) (hne_idx 0 2 (by decide)) (hne_idx 0 3 (by decide))
        (hne_idx 1 2 (by decide)) (hne_idx 1 3 (by decide)) (hne_idx 2 3 (by decide))⟩
  -- Build the rainbow `K_{2,4}` directly from `{u, v, φ a₁, φ a₂, φ a₃, φ a₄}`!
  rcases hmatch_perm with ⟨a₁, a₂, a₃, a₄, h1, h2, h3, h4, hcard8⟩
  let xs : Fin 4 → Fin 10 | 0 => φ a₁ | 1 => φ a₂ | 2 => φ a₃ | 3 => φ a₄
  let cs : Fin 4 → Fin 9 | 0 => a₁ | 1 => a₂ | 2 => a₃ | 3 => a₄
  have hxs_u : ∀ i : Fin 4, xs i ≠ u := fun i => by fin_cases i <;> exact hφ_ne _
  have hxs_v : ∀ i : Fin 4, xs i ≠ v := fun i => by
    fin_cases i
    · intro hp; exact h1 (by rw [← hφ_col a₁]; exact congrArg (c.color u) hp)
    · intro hp; exact h2 (by rw [← hφ_col a₂]; exact congrArg (c.color u) hp)
    · intro hp; exact h3 (by rw [← hφ_col a₃]; exact congrArg (c.color u) hp)
    · intro hp; exact h4 (by rw [← hφ_col a₄]; exact congrArg (c.color u) hp)
  have hcol_u : ∀ i : Fin 4, c.color u (xs i) = cs i := fun i => by fin_cases i <;> exact hφ_col _
  have hcol_v : ∀ i : Fin 4, c.color v (xs i) = σ (cs i) := fun i => by
    fin_cases i <;> simp [xs, cs, σ, h1, h2, h3, h4]
  let seq : Fin 8 → Fin 9
    | 0 => a₁ | 1 => σ a₁ | 2 => a₂ | 3 => σ a₂ | 4 => a₃ | 5 => σ a₃ | 6 => a₄ | 7 => σ a₄
  have hseq_inj : Function.Injective seq := by
    have himg : Finset.univ.image seq = ({a₁, σ a₁, a₂, σ a₂, a₃, σ a₃, a₄, σ a₄} : Finset (Fin 9)) := by
      ext z; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [seq]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨7, rfl⟩
    have hcard_im : (Finset.univ.image seq).card = (Finset.univ : Finset (Fin 8)).card := by
      rw [himg, hcard8]; simp
    have hci := Finset.card_image_iff.mp hcard_im
    exact fun x y h => hci (mem_univ x) (mem_univ y) h
  have hxs_inj : Function.Injective xs := by
    intro i j hij
    have hci : cs i = cs j := by rw [← hcol_u i, ← hcol_u j, hij]
    have hpair : seq ⟨2 * i.val, by omega⟩ = seq ⟨2 * j.val, by omega⟩ := by
      fin_cases i <;> fin_cases j <;> simp [seq, cs] at hci ⊢ <;> exact hci
    have := congrArg Fin.val (hseq_inj hpair); dsimp at this; exact Fin.ext (by omega)
  let f : Fin 6 → Fin 10 | 0 => u | 1 => v | 2 => xs 0 | 3 => xs 1 | 4 => xs 2 | 5 => xs 3
  have hfinj : Function.Injective f := by
    have hne_xs : ∀ i j : Fin 4, xs i = xs j → i = j := fun _ _ h => hxs_inj h
    intro p q hpq
    fin_cases p <;> fin_cases q <;> dsimp [f] at hpq
    · rfl
    · exact (huv hpq).elim
    · exact (hxs_u 0 hpq.symm).elim
    · exact (hxs_u 1 hpq.symm).elim
    · exact (hxs_u 2 hpq.symm).elim
    · exact (hxs_u 3 hpq.symm).elim
    · exact (huv hpq.symm).elim
    · rfl
    · exact (hxs_v 0 hpq.symm).elim
    · exact (hxs_v 1 hpq.symm).elim
    · exact (hxs_v 2 hpq.symm).elim
    · exact (hxs_v 3 hpq.symm).elim
    · exact (hxs_u 0 hpq).elim
    · exact (hxs_v 0 hpq).elim
    · rfl
    · exact absurd (hne_xs 0 1 hpq) (by decide)
    · exact absurd (hne_xs 0 2 hpq) (by decide)
    · exact absurd (hne_xs 0 3 hpq) (by decide)
    · exact (hxs_u 1 hpq).elim
    · exact (hxs_v 1 hpq).elim
    · exact absurd (hne_xs 1 0 hpq) (by decide)
    · rfl
    · exact absurd (hne_xs 1 2 hpq) (by decide)
    · exact absurd (hne_xs 1 3 hpq) (by decide)
    · exact (hxs_u 2 hpq).elim
    · exact (hxs_v 2 hpq).elim
    · exact absurd (hne_xs 2 0 hpq) (by decide)
    · exact absurd (hne_xs 2 1 hpq) (by decide)
    · rfl
    · exact absurd (hne_xs 2 3 hpq) (by decide)
    · exact (hxs_u 3 hpq).elim
    · exact (hxs_v 3 hpq).elim
    · exact absurd (hne_xs 3 0 hpq) (by decide)
    · exact absurd (hne_xs 3 1 hpq) (by decide)
    · exact absurd (hne_xs 3 2 hpq) (by decide)
    · rfl
  refine ⟨⟨f, hfinj⟩, ?_⟩
  let edgeCol : Fin 6 → Fin 6 → Fin 9
    | 0, 2 => a₁ | 2, 0 => a₁ | 1, 2 => σ a₁ | 2, 1 => σ a₁
    | 0, 3 => a₂ | 3, 0 => a₂ | 1, 3 => σ a₂ | 3, 1 => σ a₂
    | 0, 4 => a₃ | 4, 0 => a₃ | 1, 4 => σ a₃ | 4, 1 => σ a₃
    | 0, 5 => a₄ | 5, 0 => a₄ | 1, 5 => σ a₄ | 5, 1 => σ a₄
    | _, _ => a₁
  have hcol_f : ∀ p q : Fin 6, (graphK2r 4).Adj p q → c.color (f p) (f q) = edgeCol p q := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp [graphK2r] at hpq
    all_goals dsimp [f, edgeCol]
    · exact hcol_u 0
    · exact hcol_u 1
    · exact hcol_u 2
    · exact hcol_u 3
    · exact hcol_v 0
    · exact hcol_v 1
    · exact hcol_v 2
    · exact hcol_v 3
    · exact (c.symm _ _).trans (hcol_u 0)
    · exact (c.symm _ _).trans (hcol_v 0)
    · exact (c.symm _ _).trans (hcol_u 1)
    · exact (c.symm _ _).trans (hcol_v 1)
    · exact (c.symm _ _).trans (hcol_u 2)
    · exact (c.symm _ _).trans (hcol_v 2)
    · exact (c.symm _ _).trans (hcol_u 3)
    · exact (c.symm _ _).trans (hcol_v 3)
  intro p q p' q' hpq hpq' hcol
  change c.color (f p) (f q) = c.color (f p') (f q') at hcol
  rw [hcol_f p q hpq, hcol_f p' q' hpq'] at hcol
  have hseq_eq : ∀ a b : Fin 6, (graphK2r 4).Adj a b → seq (k24Eid a b) = edgeCol a b := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [graphK2r] at hab <;> rfl
  have heid_eq : k24Eid p q = k24Eid p' q' := hseq_inj (by rw [hseq_eq p q hpq, hseq_eq p' q' hpq', hcol])
  exact k24Eid_eq_sym2 p q p' q' hpq hpq' heid_eq

/-! ### Part 4: Pure-Kernel `K_{10}` Symmetry-Reduced Refutation Over the 14 `B_4` Reps -/

/-- Relabel vertices by `πv` and colors by `πc`, preserving balance and rainbow copies. -/
private def relabelColoring {n m t : ℕ} (c : BalancedColoring n m t)
    (πv : Equiv.Perm (Fin n)) (πc : Equiv.Perm (Fin m)) : BalancedColoring n m t where
  color u v := πc (c.color (πv.symm u) (πv.symm v))
  symm u v := by simp [c.symm]
  deg_eq u a := by
    have hbij : (Finset.univ.filter (fun v : Fin n => v ≠ u ∧ πc (c.color (πv.symm u) (πv.symm v)) = a)) =
        (c.colorNeighbors (πv.symm u) (πc.symm a)).map πv.toEmbedding := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding,
        BalancedColoring.mem_colorNeighbors]
      constructor
      · rintro ⟨hvu, hcol⟩
        refine ⟨πv.symm v, ⟨fun h => hvu (πv.symm.injective h), ?_⟩, πv.apply_symm_apply v⟩
        exact πc.injective (by rw [πc.apply_symm_apply, hcol])
      · rintro ⟨w, ⟨hwu, hcol⟩, rfl⟩
        exact ⟨fun h => hwu (by rw [← h, πv.symm_apply_apply]),
          by rw [πv.symm_apply_apply, hcol, πc.apply_symm_apply]⟩
    change (Finset.univ.filter (fun v : Fin n => v ≠ u ∧ πc (c.color (πv.symm u) (πv.symm v)) = a)).card = t
    rw [hbij, Finset.card_map, c.card_colorNeighbors]

private lemma hasRainbow_of_relabel {n m t k : ℕ} {c : BalancedColoring n m t}
    {H : SimpleGraph (Fin k)} (πv : Equiv.Perm (Fin n)) (πc : Equiv.Perm (Fin m))
    (hr : HasRainbow (relabelColoring c πv πc) H) : HasRainbow c H := by
  rcases hr with ⟨f, hf⟩
  refine ⟨⟨fun i => πv.symm (f i), πv.symm.injective.comp f.injective⟩, ?_⟩
  intro a b a' b' hab hab' hcol
  exact hf hab hab' (by
    change πc (c.color (πv.symm (f a)) (πv.symm (f b))) =
      πc (c.color (πv.symm (f a')) (πv.symm (f b')))
    exact congrArg πc hcol)

private lemma testBit_one_eq (k : Nat) : (1 : Nat).testBit k = decide (k = 0) := by
  have h := @Nat.testBit_two_pow 0 k
  simpa [eq_comm] using h

open Erdos811.K24m9DfsCore

private lemma testBit_and_15 (x k : Nat) :
    (x &&& 15).testBit k = (x.testBit k && decide (k < 4)) := by
  rw [Nat.testBit_and]
  have h15 : (15 : Nat).testBit k = decide (k < 4) := by
    change (2 ^ 4 - 1).testBit k = decide (k < 4)
    exact Nat.testBit_two_pow_sub_one 4 k
  rw [h15]

private lemma testBit_and_511 (x k : Nat) :
    (x &&& 511).testBit k = (x.testBit k && decide (k < 9)) := by
  rw [Nat.testBit_and]
  have h511 : (511 : Nat).testBit k = decide (k < 9) := by
    change (2 ^ 9 - 1).testBit k = decide (k < 9)
    exact Nat.testBit_two_pow_sub_one 9 k
  rw [h511]

private lemma testBit_setC1 (bd u v c k : Nat) (hc : c < 16) :
    (setC1 bd u v c).testBit k =
      let sh := 4 * (10 * u + v)
      if sh ≤ k ∧ k < sh + 4 then c.testBit (k - sh) else bd.testBit k := by
  dsimp only [setC1]
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    testBit_and_15, Nat.testBit_shiftRight]
  by_cases h1 : 4 * (10 * u + v) ≤ k
  · by_cases h2 : k < 4 * (10 * u + v) + 4
    · have hklt : k - 4 * (10 * u + v) < 4 := by omega
      have hadd : 4 * (10 * u + v) + (k - 4 * (10 * u + v)) = k := by omega
      simp [h1, h2, hklt, hadd]
    · have hkge : ¬ (k - 4 * (10 * u + v) < 4) := by omega
      have hct : c.testBit (k - 4 * (10 * u + v)) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (by
          change 2 ^ 4 ≤ 2 ^ (k - 4 * (10 * u + v))
          exact Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h1, h2, hkge, hct]
  · simp [h1]

private lemma getC_setC1_eq {bd u v c : Nat} (hc : c < 16) :
    getC (setC1 bd u v c) u v = c := by
  apply Nat.eq_of_testBit_eq
  intro k
  dsimp only [getC]
  rw [testBit_and_15, Nat.testBit_shiftRight, testBit_setC1 bd u v c _ hc]
  by_cases hk : k < 4
  · simp [hk]
  · simp only [hk, decide_false, Nat.add_sub_cancel_left]
    rw [Bool.and_false]
    have hlt2k : c < 2 ^ k := lt_of_lt_of_le hc (show 2 ^ 4 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.testBit_lt_two_pow hlt2k).symm

private lemma getC_setC1_ne {bd u v c u' v' : Nat} (hc : c < 16)
    (_hu : u < 10) (_hv : v < 10) (_hu' : u' < 10) (_hv' : v' < 10)
    (hne : u ≠ u' ∨ v ≠ v') :
    getC (setC1 bd u v c) u' v' = getC bd u' v' := by
  apply Nat.eq_of_testBit_eq
  intro k
  dsimp only [getC]
  rw [testBit_and_15, testBit_and_15, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    testBit_setC1 bd u v c _ hc]
  by_cases hk : k < 4
  · have hno : ¬ (4 * (10 * u + v) ≤ 4 * (10 * u' + v') + k ∧
        4 * (10 * u' + v') + k < 4 * (10 * u + v) + 4) := by
      rcases hne with h | h <;> omega
    simp [hk, hno]
  · simp [hk]

private lemma getC_setC_eq1 {bd u v c : Nat} (hc : c < 16) (hu : u < 10) (hv : v < 10) :
    getC (setC bd u v c) u v = c := by
  dsimp only [setC]
  by_cases heq : u = v
  · subst heq; exact getC_setC1_eq hc
  · rw [getC_setC1_ne hc hv hu hu hv (Or.inl (Ne.symm heq)), getC_setC1_eq hc]

private lemma getC_setC_eq2 {bd u v c : Nat} (hc : c < 16) :
    getC (setC bd u v c) v u = c := by
  dsimp only [setC]; exact getC_setC1_eq hc

private lemma getC_setC_ne {bd u v c u' v' : Nat} (hc : c < 16)
    (hu : u < 10) (hv : v < 10) (hu' : u' < 10) (hv' : v' < 10)
    (h1 : u ≠ u' ∨ v ≠ v') (h2 : v ≠ u' ∨ u ≠ v') :
    getC (setC bd u v c) u' v' = getC bd u' v' := by
  dsimp only [setC]
  rw [getC_setC1_ne hc hv hu hu' hv' h2, getC_setC1_ne hc hu hv hu' hv' h1]

private lemma testBit_getUsed_setUsed {us u c u' k : Nat} (hc : c < 9) (hk : k < 9) :
    (getUsed (setUsed us u c) u').testBit k =
      ((getUsed us u').testBit k || (decide (u' = u) && decide (k = c))) := by
  dsimp only [getUsed, setUsed]
  rw [testBit_and_511, testBit_and_511, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    Nat.testBit_or, Nat.testBit_shiftLeft]
  simp only [hk, decide_true]
  by_cases h1 : 9 * u + c ≤ 9 * u' + k
  · have heq : (9 * u' + k - (9 * u + c) = 0) ↔ (u' = u ∧ k = c) := by omega
    by_cases h2 : u' = u ∧ k = c
    · rcases h2 with ⟨rfl, rfl⟩; simp
    · have hne0 : 9 * u' + k - (9 * u + c) ≠ 0 := fun h => h2 (heq.mp h)
      have hne_or : u' ≠ u ∨ k ≠ c := by tauto
      rw [decide_eq_true h1, testBit_one_eq, decide_eq_false hne0]
      rcases hne_or with hu | hkc
      · rw [decide_eq_false hu]; simp
      · rw [decide_eq_false hkc]; simp
  · have hne : ¬ (u' = u ∧ k = c) := by omega
    have hne_or : u' ≠ u ∨ k ≠ c := by tauto
    rw [decide_eq_false h1]
    rcases hne_or with hu | hkc
    · rw [decide_eq_false hu]; simp
    · rw [decide_eq_false hkc]; simp

private lemma adjGet_testBit_mono {adj a b k : Nat} (ha : a < 9) (hb : b < 9) (_hk : k < 9) :
    (adjGet (adjAdd adj a b) k).testBit =
      fun j => if j < 9 then (adjGet adj k).testBit j || (decide (k = a) && decide (j = b)) || (decide (k = b) && decide (j = a)) else false := by
  funext j
  dsimp only [adjGet, adjAdd]
  by_cases hj : j < 9
  · simp only [hj, ↓reduceIte]
    rw [testBit_and_511, testBit_and_511, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    simp only [hj, decide_true, Bool.and_true]
    have hbit : ∀ x y : Nat, x < 9 → y < 9 →
        (decide (9 * x + y ≤ 9 * k + j) && (1 : Nat).testBit (9 * k + j - (9 * x + y))) =
        (decide (k = x) && decide (j = y)) := by
      intro x y hx hy
      by_cases hle : 9 * x + y ≤ 9 * k + j
      · have heq : (9 * k + j - (9 * x + y) = 0) ↔ (k = x ∧ j = y) := by omega
        by_cases h2 : k = x ∧ j = y
        · rcases h2 with ⟨rfl, rfl⟩; simp
        · have hne0 : 9 * k + j - (9 * x + y) ≠ 0 := fun h => h2 (heq.mp h)
          have hne_or : k ≠ x ∨ j ≠ y := by tauto
          rw [decide_eq_true hle, testBit_one_eq, decide_eq_false hne0]
          rcases hne_or with hk' | hj'
          · rw [decide_eq_false hk']; simp
          · rw [decide_eq_false hj']; simp
      · have hne : ¬ (k = x ∧ j = y) := by omega
        have hne_or : k ≠ x ∨ j ≠ y := by tauto
        rw [decide_eq_false hle]
        rcases hne_or with hk' | hj'
        · rw [decide_eq_false hk']; simp
        · rw [decide_eq_false hj']; simp
    rw [hbit a b ha hb, hbit b a hb ha]
  · simp only [hj, ↓reduceIte]
    rw [testBit_and_511]
    simp [hj]

private lemma testBit_adj_bit_iff {adj b c : Nat} (_hb : b < 9) (_hc : c < 9) :
    ((adjGet adj b) &&& (1 <<< c)) != 0 ↔ (adjGet adj b).testBit c = true := by
  clear _hb _hc
  constructor
  · intro h
    by_contra hf
    have h0 : (adjGet adj b) &&& (1 <<< c) = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
      by_cases hkc : k = c
      · subst hkc; simp [Bool.eq_false_iff.mpr hf]
      · by_cases hle : c ≤ k
        · have : k - c ≠ 0 := by omega
          simp [hle, testBit_one_eq, this]
        · simp [hle]
    simp [h0] at h
  · intro h
    rw [bne_iff_ne]; intro h0
    have hz : ((adjGet adj b) &&& (1 <<< c)).testBit c = false := by simp [h0]
    rw [Nat.testBit_and, Nat.testBit_shiftLeft] at hz
    simp [h] at hz

private lemma checkRowPairs_sound (c : BalancedColoring 10 9 1) {bd : Nat} {u : Fin 10}
    (hno : ¬ HasRainbow c (graphK2r 4))
    (hu_fill : ∀ w : Fin 10, w ≠ u → getC bd u.val w.val = (c.color u w).val)
    (hprev : ∀ u0 : Fin 10, u0.val < u.val → ∀ w : Fin 10, w ≠ u0 → getC bd u0.val w.val = (c.color u0 w).val) :
    ∀ u0 : Nat, u0 ≤ u.val → checkRowPairs bd u.val u0 = true := by
  intro u0
  induction u0 with
  | zero => intro _; rfl
  | succ u0' ih =>
      intro hle
      dsimp only [checkRowPairs]
      simp only [Bool.and_eq_true]
      refine ⟨?_, ih (by omega)⟩
      by_contra hfalse
      have hne : (⟨u0', by omega⟩ : Fin 10) ≠ u := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hno_c3 : ∀ a b d : Fin 9, a ≠ b → b ≠ d → a ≠ d →
          ¬ (∃ w₁ : Fin 10, w₁ ≠ ⟨u0', by omega⟩ ∧ w₁ ≠ u ∧ ((c.color ⟨u0', by omega⟩ w₁ = a ∧ c.color u w₁ = b) ∨ (c.color ⟨u0', by omega⟩ w₁ = b ∧ c.color u w₁ = a))) ∨
          ¬ (∃ w₂ : Fin 10, w₂ ≠ ⟨u0', by omega⟩ ∧ w₂ ≠ u ∧ ((c.color ⟨u0', by omega⟩ w₂ = b ∧ c.color u w₂ = d) ∨ (c.color ⟨u0', by omega⟩ w₂ = d ∧ c.color u w₂ = b))) ∨
          ¬ (∃ w₃ : Fin 10, w₃ ≠ ⟨u0', by omega⟩ ∧ w₃ ≠ u ∧ ((c.color ⟨u0', by omega⟩ w₃ = a ∧ c.color u w₃ = d) ∨ (c.color ⟨u0', by omega⟩ w₃ = d ∧ c.color u w₃ = a))) := by
        -- Converse: if a triangle `(a, b, d)` exists, its three edges are in `buildAdjLoop`, so `pairHasC3B = true`!
        -- Wait: we only need `has_match4`! Oh — `checkRowPairs` checks `pairHasC3B = true` to CONTINUE,
        -- so if `pairHasC3B = false` we need `¬ pairHasC3B → ¬ exists C_3`, i.e. the COMPLETENESS of `pairHasC3B`!
        intro a b d hab hbd had
        by_contra hall
        push Not at hall
        apply hfalse
        have hfill0 : ∀ w : Fin 10, w ≠ ⟨u0', by omega⟩ → getC bd u0' w.val = (c.color ⟨u0', by omega⟩ w).val :=
          hprev ⟨u0', by omega⟩ (by change u0' < u.val; omega)
        -- Completeness of `hasC3Adj` on a 2-regular graph on `Fin 9 \ {c0}`!
        let c0 : Fin 9 := c.color ⟨u0', by omega⟩ u
        have hedge_bit : ∀ x y : Fin 9, x ≠ y →
            (∃ w : Fin 10, w ≠ ⟨u0', by omega⟩ ∧ w ≠ u ∧
              ((c.color ⟨u0', by omega⟩ w = x ∧ c.color u w = y) ∨ (c.color ⟨u0', by omega⟩ w = y ∧ c.color u w = x))) →
            (adjGet (buildAdjLoop bd u0' u.val 10 0) x.val).testBit y.val = true := by
          intro x y hxy ⟨w, hwu0, hwu, hor⟩
          have hstep : ∀ k adj, w.val < k → k ≤ 10 →
              (adjGet (buildAdjLoop bd u0' u.val k adj) x.val).testBit y.val = true := by
            intro k
            induction k with
            | zero => intro _ h; omega
            | succ k' ihk =>
                intro adj hwk hk
                dsimp only [buildAdjLoop]
                by_cases hkw : k' = w.val
                · subst hkw
                  have hnskip : (w.val == u0' || w.val == u.val) = false := by
                    have h1 : w.val ≠ u0' := fun h => hwu0 (Fin.ext h)
                    have h2 : w.val ≠ u.val := fun h => hwu (Fin.ext h)
                    simp [h1, h2]
                  simp only [hnskip, Bool.false_eq_true, ↓reduceIte]
                  rw [hfill0 w hwu0, hu_fill w hwu]
                  have hne_c : (c.color ⟨u0', by omega⟩ w).val ≠ (c.color u w).val := by
                    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · rw [h1, h2]; exact fun h => hxy (Fin.ext h)
                    · rw [h1, h2]; exact fun h => hxy (Fin.ext h.symm)
                  have hcond : ((c.color ⟨u0', by omega⟩ w).val < 9 && (c.color u w).val < 9 &&
                      (c.color ⟨u0', by omega⟩ w).val != (c.color u w).val) = true := by
                    simp [(c.color ⟨u0', by omega⟩ w).isLt, (c.color u w).isLt, hne_c]
                  simp only [hcond, ↓reduceIte]
                  have hmono : ∀ m a0, m ≤ 10 → (adjGet a0 x.val).testBit y.val = true →
                      (adjGet (buildAdjLoop bd u0' u.val m a0) x.val).testBit y.val = true := by
                    intro m; induction m with
                    | zero => intro a0 _ h; exact h
                    | succ m' ihm =>
                        intro a0 hm h
                        dsimp only [buildAdjLoop]
                        split
                        · exact ihm a0 (by omega) h
                        · split
                          · apply ihm _ (by omega)
                            have ha' : getC bd u0' m' < 9 := by
                              rename_i _ hcond'; simp only [Bool.and_eq_true] at hcond'; exact decide_eq_true_eq.mp (by simpa using hcond'.1.1)
                            have hb' : getC bd u.val m' < 9 := by
                              rename_i _ hcond'; simp only [Bool.and_eq_true] at hcond'; exact decide_eq_true_eq.mp (by simpa using hcond'.1.2)
                            have hf := congrFun (adjGet_testBit_mono (adj := a0) ha' hb' x.isLt) y.val
                            simp only [y.isLt, ↓reduceIte] at hf
                            rw [hf, h]; rfl
                          · exact ihm a0 (by omega) h
                  apply hmono w.val _ (by omega)
                  have hf := congrFun (adjGet_testBit_mono (adj := adj) (c.color ⟨u0', by omega⟩ w).isLt (c.color u w).isLt x.isLt) y.val
                  simp only [y.isLt, ↓reduceIte] at hf
                  rw [hf]
                  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · simp [h1, h2]
                  · simp [h1, h2]
                · exact ihk _ (by omega) (by omega)
          exact hstep 10 0 w.isLt (by omega)
        set adj := buildAdjLoop bd u0' u.val 10 0
        have he_ab : (adjGet adj a.val).testBit b.val = true := hedge_bit a b hab hall.1
        have he_bd : (adjGet adj b.val).testBit d.val = true := hedge_bit b d hbd hall.2.1
        have he_ad : (adjGet adj a.val).testBit d.val = true := hedge_bit a d had hall.2.2
        -- Every neighbor `y` of `a` in `adj` comes from a vertex `w ≠ u0', u` with `{c(u0', w), c(u, w)} = {a, y}`;
        -- since `t = 1`, there are AT MOST 2 such vertices (one for `c(u0', w) = a` and one for `c(u, w) = a`),
        -- so `adjGet adj a` has EXACTLY the two set bits `{b.val, d.val}`!
        have honly_bd : ∀ k : Nat, (adjGet adj a.val).testBit k = true → k = b.val ∨ k = d.val := by
          have hsub : ∀ k a0, k ≤ 10 →
              (∀ j : Nat, (adjGet a0 a.val).testBit j = true →
                j < 9 ∧ j ≠ a.val ∧ ∃ w : Fin 10, w ≠ ⟨u0', by omega⟩ ∧ w ≠ u ∧
                  ((c.color ⟨u0', by omega⟩ w = a ∧ (c.color u w).val = j) ∨
                   (c.color u w = a ∧ (c.color ⟨u0', by omega⟩ w).val = j))) →
              (∀ j : Nat, (adjGet (buildAdjLoop bd u0' u.val k a0) a.val).testBit j = true →
                j < 9 ∧ j ≠ a.val ∧ ∃ w : Fin 10, w ≠ ⟨u0', by omega⟩ ∧ w ≠ u ∧
                  ((c.color ⟨u0', by omega⟩ w = a ∧ (c.color u w).val = j) ∨
                   (c.color u w = a ∧ (c.color ⟨u0', by omega⟩ w).val = j))) := by
            intro k; induction k with
            | zero => intro a0 _ h; exact h
            | succ k' ihk =>
                intro a0 hk h
                dsimp only [buildAdjLoop]
                by_cases hskip : (k' == u0' || k' == u.val) = true
                · simp only [hskip, ↓reduceIte]; exact ihk a0 (by omega) h
                · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
                  let wf : Fin 10 := ⟨k', by omega⟩
                  have hwu0 : wf ≠ ⟨u0', by omega⟩ := fun he => hskip (by simp [show k' = u0' from congrArg Fin.val he])
                  have hwu : wf ≠ u := fun he => hskip (by simp [show k' = u.val from congrArg Fin.val he])
                  rw [hfill0 wf hwu0, hu_fill wf hwu]
                  by_cases hne_c : (c.color ⟨u0', by omega⟩ wf).val ≠ (c.color u wf).val
                  · have hcond : ((c.color ⟨u0', by omega⟩ wf).val < 9 && (c.color u wf).val < 9 &&
                        (c.color ⟨u0', by omega⟩ wf).val != (c.color u wf).val) = true := by
                      simp [(c.color ⟨u0', by omega⟩ wf).isLt, (c.color u wf).isLt, hne_c]
                    simp only [hcond, ↓reduceIte]
                    apply ihk _ (by omega)
                    intro j hj
                    have hf := congrFun (adjGet_testBit_mono (adj := a0) (c.color ⟨u0', by omega⟩ wf).isLt (c.color u wf).isLt a.isLt) j
                    by_cases hj9 : j < 9
                    · simp only [hj9, ↓reduceIte] at hf; rw [hf] at hj
                      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj
                      rcases hj with (h0 | ⟨haeq, hjeq⟩) | ⟨haeq, hjeq⟩
                      · exact h j h0
                      · exact ⟨hj9, by omega, wf, hwu0, hwu, Or.inl ⟨Fin.ext haeq.symm, hjeq.symm⟩⟩
                      · exact ⟨hj9, by omega, wf, hwu0, hwu, Or.inr ⟨Fin.ext haeq.symm, hjeq.symm⟩⟩
                    · simp only [hj9, ↓reduceIte] at hf; rw [hf] at hj; cases hj
                  · push Not at hne_c
                    have hcond : ((c.color ⟨u0', by omega⟩ wf).val < 9 && (c.color u wf).val < 9 &&
                        (c.color ⟨u0', by omega⟩ wf).val != (c.color u wf).val) = false := by simp [hne_c]
                    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                    exact ihk a0 (by omega) h
          have hu_uniq : ∀ w1 w2 : Fin 10, w1 ≠ ⟨u0', by omega⟩ → c.color ⟨u0', by omega⟩ w1 = a →
              w2 ≠ ⟨u0', by omega⟩ → c.color ⟨u0', by omega⟩ w2 = a → w1 = w2 := fun w1 w2 h1 hc1 h2 hc2 =>
            Finset.card_le_one.mp (le_of_eq (c.card_colorNeighbors ⟨u0', by omega⟩ a))
              w1 (BalancedColoring.mem_colorNeighbors.mpr ⟨h1, hc1⟩)
              w2 (BalancedColoring.mem_colorNeighbors.mpr ⟨h2, hc2⟩)
          have hv_uniq : ∀ w1 w2 : Fin 10, w1 ≠ u → c.color u w1 = a →
              w2 ≠ u → c.color u w2 = a → w1 = w2 := fun w1 w2 h1 hc1 h2 hc2 =>
            Finset.card_le_one.mp (le_of_eq (c.card_colorNeighbors u a))
              w1 (BalancedColoring.mem_colorNeighbors.mpr ⟨h1, hc1⟩)
              w2 (BalancedColoring.mem_colorNeighbors.mpr ⟨h2, hc2⟩)
          intro k hk
          rcases hsub 10 0 (by omega) (fun _ h => by simp [adjGet] at h) k hk with ⟨_, _, wk, hku0, hku, hork⟩
          rcases hall.1 with ⟨wb, hbu0, hbu, horb⟩
          rcases hall.2.2 with ⟨wd, hdu0, hdu, hord⟩
          rcases hork with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
          · rcases horb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
            · left; have := hu_uniq wk wb hku0 hk1 hbu0 hb1; subst this; rw [← hk2, hb2]
            · rcases hord with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
              · right; have := hu_uniq wk wd hku0 hk1 hdu0 hd1; subst this; rw [← hk2, hd2]
              · exfalso
                have := hv_uniq wb wd hbu hb2 hdu hd2; subst this
                exact hbd (hb1.symm.trans hd1)
          · rcases horb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
            · rcases hord with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
              · exfalso
                have := hu_uniq wb wd hbu0 hb1 hdu0 hd1; subst this
                exact hbd (hb2.symm.trans hd2)
              · right; have := hv_uniq wk wd hku hk1 hdu hd2; subst this; rw [← hk2, hd1]
            · left; have := hv_uniq wk wb hku hk1 hbu hb2; subst this; rw [← hk2, hb1]
        have hna_eq : adjGet adj a.val = (1 <<< b.val) ||| (1 <<< d.val) := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
          by_cases hkb : k = b.val
          · subst hkb; simp [he_ab, testBit_one_eq]
          · by_cases hkd : k = d.val
            · subst hkd; simp [he_ad, testBit_one_eq]
            · have hf : (adjGet adj a.val).testBit k = false := by
                by_contra ht; rcases honly_bd k (by simpa using ht) with rfl | rfl <;> contradiction
              rw [hf]
              have h1 : (decide (b.val ≤ k) && (1 : Nat).testBit (k - b.val)) = false := by
                rw [testBit_one_eq]; simp; omega
              have h2 : (decide (d.val ≤ k) && (1 : Nat).testBit (k - d.val)) = false := by
                rw [testBit_one_eq]; simp; omega
              simp [h1, h2]
        have hchk_a : (let na := adjGet adj a.val
            if popIs2 na then
              let x := ctz9 na; let y := ctz9 (na ^^^ (1 <<< x))
              ((adjGet adj x) &&& (1 <<< y)) != 0
            else false) = true := by
          have htwo : ∀ p q : Nat, p < 9 → q < 9 → p ≠ q →
              let na := (1 <<< p) ||| (1 <<< q)
              popIs2 na = true ∧
              ((ctz9 na = p ∧ ctz9 (na ^^^ (1 <<< p)) = q) ∨
               (ctz9 na = q ∧ ctz9 (na ^^^ (1 <<< q)) = p)) := by
            intro p q hp hq hpq
            interval_cases p <;> interval_cases q <;> first | exact (hpq rfl).elim | decide
          have hbd_ne : b.val ≠ d.val := fun h => hbd (Fin.ext h)
          rcases htwo b.val d.val b.isLt d.isLt hbd_ne with ⟨hpop, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
          · dsimp only; rw [hna_eq, hpop]; simp only [↓reduceIte, hx, hy]
            exact (testBit_adj_bit_iff b.isLt d.isLt).mpr he_bd
          · dsimp only; rw [hna_eq, hpop]; simp only [↓reduceIte, hx, hy]
            -- symmetry: `adjGet adj d` has bit `b` set!
            have he_db : (adjGet adj d.val).testBit b.val = true := hedge_bit d b hbd.symm
              (let ⟨w, h1, h2, hor⟩ := hall.2.1; ⟨w, h1, h2, hor.symm⟩)
            exact (testBit_adj_bit_iff d.isLt b.isLt).mpr he_db
        dsimp only [pairHasC3B, hasC3Adj]
        have ha9 := a.isLt
        interval_cases h : a.val
        · simp only [Bool.or_eq_true]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by simpa [h] using hchk_a))))))))
        · simp only [Bool.or_eq_true]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simpa [h] using hchk_a))))))))
        · simp only [Bool.or_eq_true]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simpa [h] using hchk_a)))))))
        · simp only [Bool.or_eq_true]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simpa [h] using hchk_a))))))
        · simp only [Bool.or_eq_true]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simpa [h] using hchk_a)))))
        · simp only [Bool.or_eq_true]; exact Or.inl (Or.inl (Or.inl (Or.inr (by simpa [h] using hchk_a))))
        · simp only [Bool.or_eq_true]; exact Or.inl (Or.inl (Or.inr (by simpa [h] using hchk_a)))
        · simp only [Bool.or_eq_true]; exact Or.inl (Or.inr (by simpa [h] using hchk_a))
        · simp only [Bool.or_eq_true]; exact Or.inr (by simpa [h] using hchk_a)
      exact hno (has_match4_of_no_c3_on_K10 c hne hno_c3)

private def BdMatches (bd us : Nat) (c : BalancedColoring 10 9 1) : Prop :=
  (∀ u v : Fin 10, u ≠ v → getC bd u.val v.val = 9 ∨ getC bd u.val v.val = (c.color u v).val) ∧
  (∀ u : Fin 10, ∀ a : Fin 9, (getUsed us u.val).testBit a.val = true →
    ∃ v : Fin 10, v ≠ u ∧ c.color u v = a ∧ getC bd u.val v.val = a.val)

private lemma used_false_of_empty (c : BalancedColoring 10 9 1) {bd us : Nat}
    (hm : BdMatches bd us c) {u w : Fin 10} (huw : u ≠ w) (he : getC bd u.val w.val = 9) :
    (getUsed us u.val).testBit (c.color u w).val = false := by
  by_contra ht
  have ht' : (getUsed us u.val).testBit (c.color u w).val = true := by simpa using ht
  rcases hm.2 u (c.color u w) ht' with ⟨v, hvu, hcol, hget⟩
  have hvw : v = w := Finset.card_le_one.mp (le_of_eq (c.card_colorNeighbors u (c.color u w)))
    v (BalancedColoring.mem_colorNeighbors.mpr ⟨hvu, hcol⟩)
    w (BalancedColoring.mem_colorNeighbors.mpr ⟨huw.symm, rfl⟩)
  subst hvw; rw [he] at hget; exact absurd hget (by have := (c.color u v).isLt; omega)

private def BdSym (bd : Nat) : Prop :=
  ∀ u v : Nat, u < 10 → v < 10 → getC bd u v = getC bd v u

private lemma fwdOk_sound (c : BalancedColoring 10 9 1) {bd us : Nat}
    (hm : BdMatches bd us c) (hs : BdSym bd)
    {u : Fin 10} {w start : Nat} (hws : start + w ≤ 10) (hgt : u.val < start) :
    fwdOk bd us u.val (511 ^^^ getUsed us u.val) w start = true := by
  induction w with
  | zero => rfl
  | succ w' ih =>
      dsimp only [fwdOk]
      simp only [Bool.and_eq_true]
      refine ⟨?_, ih (by omega)⟩
      by_cases he : getC bd u.val (start + w') = 9
      · simp only [he, beq_self_eq_true, ↓reduceIte]
        let wf : Fin 10 := ⟨start + w', by omega⟩
        have huw : u ≠ wf := fun h => by have hv_eq : u.val = wf.val := congrArg Fin.val h; dsimp [wf] at hv_eq; omega
        have hsym_e : getC bd wf.val u.val = 9 := (hs wf.val u.val wf.isLt u.isLt).trans he
        have hb1 := used_false_of_empty c hm huw he
        have hb2 : (getUsed us wf.val).testBit (c.color u wf).val = false := by
          rw [c.symm u wf]; exact used_false_of_empty c hm huw.symm hsym_e
        rw [bne_iff_ne]; intro h0
        have hz : ((511 ^^^ getUsed us u.val) &&& (511 ^^^ getUsed us wf.val)).testBit (c.color u wf).val = false := by
          rw [show wf.val = start + w' from rfl, h0]; exact Nat.zero_testBit _
        rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, hb1, hb2] at hz
        have h511 : (511 : Nat).testBit (c.color u wf).val = true := by
          have hlt9 := (c.color u wf).isLt
          generalize (c.color u wf).val = ck at hlt9
          interval_cases ck <;> decide
        rw [h511] at hz; contradiction
      · simp [he]

private lemma bdMatches_set (c : BalancedColoring 10 9 1) {bd us : Nat}
    (hm : BdMatches bd us c) (hs : BdSym bd) {u v : Fin 10} (huv : u ≠ v) :
    let col := (c.color u v).val
    BdMatches (setC bd u.val v.val col) (setUsed (setUsed us u.val col) v.val col) c ∧
    BdSym (setC bd u.val v.val col) := by
  intro col
  have hcol9 : col < 9 := (c.color u v).isLt
  have hcol16 : col < 16 := by omega
  have hsym' : BdSym (setC bd u.val v.val col) := by
    intro a b ha hb
    by_cases h1 : a = u.val ∧ b = v.val
    · rcases h1 with ⟨ha_eq, hb_eq⟩; rw [ha_eq, hb_eq, getC_setC_eq1 hcol16 u.isLt v.isLt, getC_setC_eq2 hcol16]
    · by_cases h2 : a = v.val ∧ b = u.val
      · rcases h2 with ⟨ha_eq, hb_eq⟩; rw [ha_eq, hb_eq, getC_setC_eq2 hcol16, getC_setC_eq1 hcol16 u.isLt v.isLt]
      · rw [getC_setC_ne hcol16 u.isLt v.isLt ha hb (by tauto) (by tauto),
            getC_setC_ne hcol16 u.isLt v.isLt hb ha (by tauto) (by tauto), hs a b ha hb]
  refine ⟨⟨?_, ?_⟩, hsym'⟩
  · intro a b hab
    by_cases h1 : a = u ∧ b = v
    · rcases h1 with ⟨ha_eq, hb_eq⟩; right; rw [ha_eq, hb_eq, getC_setC_eq1 hcol16 u.isLt v.isLt]
    · by_cases h2 : a = v ∧ b = u
      · rcases h2 with ⟨ha_eq, hb_eq⟩; right; rw [ha_eq, hb_eq, getC_setC_eq2 hcol16, c.symm]
      · rw [getC_setC_ne hcol16 u.isLt v.isLt a.isLt b.isLt
          (by by_contra hn; push Not at hn; exact h1 ⟨Fin.ext hn.1.symm, Fin.ext hn.2.symm⟩)
          (by by_contra hn; push Not at hn; exact h2 ⟨Fin.ext hn.1.symm, Fin.ext hn.2.symm⟩)]
        exact hm.1 a b hab
  · intro a x hx
    rw [testBit_getUsed_setUsed hcol9 x.isLt, testBit_getUsed_setUsed hcol9 x.isLt] at hx
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
    rcases hx with (h0 | ⟨hau, hxc⟩) | ⟨hav, hxc⟩
    · rcases hm.2 a x h0 with ⟨w, hwa, hcw, hget⟩
      refine ⟨w, hwa, hcw, ?_⟩
      by_cases h1 : a = u ∧ w = v
      · rcases h1 with ⟨ha_eq, hw_eq⟩; rw [ha_eq, hw_eq, getC_setC_eq1 hcol16 u.isLt v.isLt]; exact congrArg Fin.val (by rw [← ha_eq, ← hw_eq]; exact hcw)
      · by_cases h2 : a = v ∧ w = u
        · rcases h2 with ⟨ha_eq, hw_eq⟩; rw [ha_eq, hw_eq, getC_setC_eq2 hcol16]
          have h1' : (c.color v u).val = x.val := congrArg Fin.val (by rw [← ha_eq, ← hw_eq]; exact hcw)
          rw [← h1', c.symm v u]
        · rw [getC_setC_ne hcol16 u.isLt v.isLt a.isLt w.isLt
            (by by_contra hn; push Not at hn; exact h1 ⟨Fin.ext hn.1.symm, Fin.ext hn.2.symm⟩)
            (by by_contra hn; push Not at hn; exact h2 ⟨Fin.ext hn.1.symm, Fin.ext hn.2.symm⟩)]
          exact hget
    · have hae : a = u := Fin.ext hau
      have hxe : x = c.color u v := Fin.ext hxc
      exact ⟨v, by rw [hae]; exact huv.symm, by rw [hae, hxe], by rw [hae, hxe]; exact getC_setC_eq1 hcol16 u.isLt v.isLt⟩
    · have hae : a = v := Fin.ext hav
      have hxe : x = c.color u v := Fin.ext hxc
      exact ⟨u, by rw [hae]; exact huv, by rw [hae, hxe]; exact c.symm v u, by rw [hae, hxe]; exact getC_setC_eq2 hcol16⟩

private lemma k10Dfs_sound (c : BalancedColoring 10 9 1) (hno : ¬ HasRainbow c (graphK2r 4)) :
    ∀ fuel bd us u v : Nat,
      u < 9 → u < v → v ≤ 10 →
      (10 - u) * 10 - v ≤ fuel →
      BdMatches bd us c → BdSym bd →
      (∀ a b : Fin 10, a ≠ b → (a.val < u ∨ (a.val = u ∧ b.val < v)) →
        getC bd a.val b.val = (c.color a b).val) →
      k10Dfs fuel bd us u v = false := by
  intro fuel
  induction fuel with
  | zero => intro _ _ u v hu _ hv hfl; omega
  | succ fuel' ih =>
      intro bd us u v hu huv hv hfl hm hs hfill
      unfold k10Dfs
      by_cases hv10 : 10 ≤ v
      · simp only [hv10, ↓reduceIte]
        have huf : ∀ w : Fin 10, w ≠ ⟨u, by omega⟩ → getC bd u w.val = (c.color ⟨u, by omega⟩ w).val :=
          fun w hwu => hfill ⟨u, by omega⟩ w hwu.symm (Or.inr ⟨rfl, by omega⟩)
        have hpf : ∀ u0 : Fin 10, u0.val < u → ∀ w : Fin 10, w ≠ u0 → getC bd u0.val w.val = (c.color u0 w).val :=
          fun u0 hu0 w hwu0 => hfill u0 w hwu0.symm (Or.inl hu0)
        have hcr : checkRowPairs bd u u = true := checkRowPairs_sound c hno huf hpf u (le_refl u)
        simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hu8 : u = 8
        · subst hu8
          simp only [beq_self_eq_true, ↓reduceIte]
          have h9f : ∀ w : Fin 10, w ≠ (9 : Fin 10) → getC bd 9 w.val = (c.color 9 w).val := fun w hw9 => by
            have hlt9 : w.val < 9 := by have := w.isLt; have : w.val ≠ 9 := fun h => hw9 (Fin.ext h); omega
            have hw9_in : w.val < 8 ∨ (w.val = 8 ∧ (9 : Fin 10).val < v) := by
              by_cases hw8 : w.val < 8
              · exact Or.inl hw8
              · exact Or.inr ⟨by omega, by change 9 < v; omega⟩
            calc getC bd 9 w.val = getC bd w.val 9 := hs 9 w.val (by omega) w.isLt
              _ = getC bd w.val (9 : Fin 10).val := rfl
              _ = (c.color w 9).val := hfill w 9 hw9 hw9_in
              _ = (c.color 9 w).val := by rw [c.symm w 9]
          have hcr9 : checkRowPairs bd 9 9 = true :=
            checkRowPairs_sound c (u := 9) hno h9f
              (fun u0 hu0 w hwu0 => hfill u0 w hwu0.symm (by
                have hlt9 : u0.val < 9 := hu0
                by_cases h8 : u0.val < 8
                · exact Or.inl h8
                · exact Or.inr ⟨by omega, by have := w.isLt; omega⟩)) 9 (le_refl 9)
          simp [hcr9]
        · have hu8b : (u == 8) = false := by simp [hu8]
          simp only [hu8b, Bool.false_eq_true, ↓reduceIte]
          exact ih bd us (u + 1) (u + 2) (by omega) (by omega) (by omega) (by omega) hm hs
            (fun a b hab hor => by
              rcases hor with ha | ⟨ha, hb⟩
              · by_cases hau : a.val < u
                · exact hfill a b hab (Or.inl hau)
                · have haeq : a.val = u := by omega
                  exact hfill a b hab (Or.inr ⟨haeq, by omega⟩)
              · have hbu : b.val ≤ u := by have : b.val ≠ a.val := fun h => hab (Fin.ext h.symm); omega
                by_cases hblt : b.val < u
                · rw [hs a.val b.val a.isLt b.isLt, hfill b a hab.symm (Or.inl hblt), c.symm b a]
                · rw [hs a.val b.val a.isLt b.isLt, hfill b a hab.symm (Or.inr ⟨by omega, by omega⟩), c.symm b a])
      · simp only [hv10, ↓reduceIte]
        have hv9 : v < 10 := by omega
        by_cases hne9 : getC bd u v ≠ 9
        · have hb : (getC bd u v != 9) = true := by simp [hne9]
          simp only [hb, ↓reduceIte]
          have heq_v : getC bd u v = (c.color ⟨u, by omega⟩ ⟨v, hv9⟩).val :=
            (hm.1 ⟨u, by omega⟩ ⟨v, hv9⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)).resolve_left hne9
          exact ih bd us u (v + 1) hu (by omega) (by omega) (by omega) hm hs
            (fun a b hab hor => by
              rcases hor with ha | ⟨ha, hb'⟩
              · exact hfill a b hab (Or.inl ha)
              · by_cases hbv : b.val < v
                · exact hfill a b hab (Or.inr ⟨ha, hbv⟩)
                · have hbeq : b.val = v := by omega
                  have hae : a = ⟨u, by omega⟩ := Fin.ext ha
                  have hbe : b = ⟨v, hv9⟩ := Fin.ext hbeq
                  rw [hae, hbe]; exact heq_v)
        · push Not at hne9
          have hb : (getC bd u v != 9) = false := by simp [hne9]
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          let uf : Fin 10 := ⟨u, by omega⟩
          let vf : Fin 10 := ⟨v, hv9⟩
          have hne : uf ≠ vf := fun h => by have := congrArg Fin.val h; dsimp [uf, vf] at this; omega
          have htc_false :
              (if ((511 ^^^ (getUsed us u ||| getUsed us v)) &&& (1 <<< (c.color uf vf).val)) == 0 then true
               else
                 let bd' := setC bd u v (c.color uf vf).val
                 let us' := setUsed (setUsed us u (c.color uf vf).val) v (c.color uf vf).val
                 let rem_u := 511 ^^^ getUsed us' u
                 if fwdOk bd' us' u rem_u (9 - v) (v + 1) then k10Dfs fuel' bd' us' u (v + 1) else true) = false := by
            have hb1 := used_false_of_empty c hm hne hne9
            have hsym_e : getC bd vf.val uf.val = 9 := (hs vf.val uf.val vf.isLt uf.isLt).trans hne9
            have hb2 : (getUsed us vf.val).testBit (c.color uf vf).val = false := by
              rw [c.symm uf vf]; exact used_false_of_empty c hm hne.symm hsym_e
            have hav : ((511 ^^^ (getUsed us u ||| getUsed us v)) &&& (1 <<< (c.color uf vf).val)) != 0 := by
              rw [bne_iff_ne]; intro h0
              have hz : ((511 ^^^ (getUsed us u ||| getUsed us v)) &&& (1 <<< (c.color uf vf).val)).testBit (c.color uf vf).val = false := by
                simp [h0]
              rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, hb1, hb2, Nat.testBit_shiftLeft] at hz
              have h511 : (511 : Nat).testBit (c.color uf vf).val = true := by
                change (2 ^ 9 - 1).testBit (c.color uf vf).val = true
                rw [Nat.testBit_two_pow_sub_one]; simp [(c.color uf vf).isLt]
              simp [h511] at hz
            have hzero : ((511 ^^^ (getUsed us u ||| getUsed us v)) &&& (1 <<< (c.color uf vf).val) == 0) = false := by
              simpa [beq_iff_eq] using hav
            rw [if_neg (by simp [hzero])]
            rcases bdMatches_set c hm hs hne with ⟨hm', hs'⟩
            have hok : fwdOk (setC bd u v (c.color uf vf).val)
                (setUsed (setUsed us u (c.color uf vf).val) v (c.color uf vf).val)
                u (511 ^^^ getUsed (setUsed (setUsed us u (c.color uf vf).val) v (c.color uf vf).val) u)
                (9 - v) (v + 1) = true :=
              fwdOk_sound c hm' hs' (u := uf) (w := 9 - v) (start := v + 1) (by omega) (by dsimp [uf]; omega)
            rw [if_pos hok]
            have hc16 : (c.color uf vf).val < 16 := by have := (c.color uf vf).isLt; omega
            have hpres : ∀ a b : Fin 10, a ≠ b →
                getC bd a.val b.val = (c.color a b).val →
                getC (setC bd u v (c.color uf vf).val) a.val b.val = (c.color a b).val := by
              intro a b _ hget
              by_cases h1 : a = uf ∧ b = vf
              · rcases h1 with ⟨ha_eq, hb_eq⟩; rw [ha_eq, hb_eq]; exact getC_setC_eq1 hc16 uf.isLt vf.isLt
              · by_cases h2 : a = vf ∧ b = uf
                · rcases h2 with ⟨ha_eq, hb_eq⟩; rw [ha_eq, hb_eq, getC_setC_eq2 hc16, c.symm]
                · rw [getC_setC_ne hc16 uf.isLt vf.isLt a.isLt b.isLt
                    (by by_contra hn; push Not at hn; exact h1 ⟨Fin.ext hn.1.symm, Fin.ext hn.2.symm⟩)
                    (by by_contra hn; push Not at hn; exact h2 ⟨Fin.ext hn.1.symm, Fin.ext hn.2.symm⟩)]
                  exact hget
            have hset1 : getC (setC bd u v (c.color uf vf).val) u v = (c.color uf vf).val :=
              getC_setC_eq1 hc16 uf.isLt vf.isLt
            exact ih _ _ u (v + 1) hu (by omega) (by omega) (by omega) hm' hs'
              (fun a b hab hor => by
                rcases hor with ha | ⟨ha, hb'⟩
                · exact hpres a b hab (hfill a b hab (Or.inl ha))
                · by_cases hbv : b.val < v
                  · exact hpres a b hab (hfill a b hab (Or.inr ⟨ha, hbv⟩))
                  · have hae : a = uf := Fin.ext ha
                    have hbe : b = vf := Fin.ext (by dsimp [vf]; omega)
                    rw [hae, hbe]; exact hset1)
          have : ∀ k : Nat, (c.color uf vf).val = k → k < 9 →
              ((if ((511 ^^^ (getUsed us u ||| getUsed us v)) &&& (1 <<< k)) == 0 then true
                else
                  let bd' := setC bd u v k
                  let us' := setUsed (setUsed us u k) v k
                  let rem_u := 511 ^^^ getUsed us' u
                  if fwdOk bd' us' u rem_u (9 - v) (v + 1) then k10Dfs fuel' bd' us' u (v + 1) else true) = false) := by
            intro k hk _; rw [← hk]; exact htc_false
          have hcv : (c.color uf vf).val < 9 := (c.color uf vf).isLt
          have hand_f : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bool,
              (a0 = false ∨ a1 = false ∨ a2 = false ∨ a3 = false ∨ a4 = false ∨
               a5 = false ∨ a6 = false ∨ a7 = false ∨ a8 = false) →
              (a8 && (a7 && (a6 && (a5 && (a4 && (a3 && (a2 && (a1 && a0)))))))) = false := by
            intro a0 a1 a2 a3 a4 a5 a6 a7 a8 h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          have htc_val : ∀ k : Nat, k < 9 → (c.color uf vf).val = k →
              ((if ((511 ^^^ (getUsed us u ||| getUsed us v)) &&& (1 <<< 8)) == 0 then true
                else
                  let bd' := setC bd u v 8
                  let us' := setUsed (setUsed us u 8) v 8
                  let rem_u := 511 ^^^ getUsed us' u
                  if fwdOk bd' us' u rem_u (9 - v) (v + 1) then k10Dfs fuel' bd' us' u (v + 1) else true) &&
               ((if ((511 ^^^ (getUsed us u ||| getUsed us v)) &&& (1 <<< 7)) == 0 then true
                 else
                   let bd' := setC bd u v 7
                   let us' := setUsed (setUsed us u 7) v 7
                   let rem_u := 511 ^^^ getUsed us' u
                   if fwdOk bd' us' u rem_u (9 - v) (v + 1) then k10Dfs fuel' bd' us' u (v + 1) else true) &&
                ((if ((511 ^^^ (getUsed us u ||| getUsed us v)) &&& (1 <<< 6)) == 0 then true
                  else
                    let bd' := setC bd u v 6
                    let us' := setUsed (setUsed us u 6) v 6
                    let rem_u := 511 ^^^ getUsed us' u
                    if fwdOk bd' us' u rem_u (9 - v) (v + 1) then k10Dfs fuel' bd' us' u (v + 1) else true) &&
                 ((if ((511 ^^^ (getUsed us u ||| getUsed us v)) &&& (1 <<< 5)) == 0 then true
                   else
                     let bd' := setC bd u v 5
                     let us' := setUsed (setUsed us u 5) v 5
                     let rem_u := 511 ^^^ getUsed us' u
                     if fwdOk bd' us' u rem_u (9 - v) (v + 1) then k10Dfs fuel' bd' us' u (v + 1) else true) &&
                  ((if ((511 ^^^ (getUsed us u ||| getUsed us v)) &&& (1 <<< 4)) == 0 then true
                    else
                      let bd' := setC bd u v 4
                      let us' := setUsed (setUsed us u 4) v 4
                      let rem_u := 511 ^^^ getUsed us' u
                      if fwdOk bd' us' u rem_u (9 - v) (v + 1) then k10Dfs fuel' bd' us' u (v + 1) else true) &&
                   ((if ((511 ^^^ (getUsed us u ||| getUsed us v)) &&& (1 <<< 3)) == 0 then true
                     else
                       let bd' := setC bd u v 3
                       let us' := setUsed (setUsed us u 3) v 3
                       let rem_u := 511 ^^^ getUsed us' u
                       if fwdOk bd' us' u rem_u (9 - v) (v + 1) then k10Dfs fuel' bd' us' u (v + 1) else true) &&
                    ((if ((511 ^^^ (getUsed us u ||| getUsed us v)) &&& (1 <<< 2)) == 0 then true
                      else
                        let bd' := setC bd u v 2
                        let us' := setUsed (setUsed us u 2) v 2
                        let rem_u := 511 ^^^ getUsed us' u
                        if fwdOk bd' us' u rem_u (9 - v) (v + 1) then k10Dfs fuel' bd' us' u (v + 1) else true) &&
                     ((if ((511 ^^^ (getUsed us u ||| getUsed us v)) &&& (1 <<< 1)) == 0 then true
                       else
                         let bd' := setC bd u v 1
                         let us' := setUsed (setUsed us u 1) v 1
                         let rem_u := 511 ^^^ getUsed us' u
                         if fwdOk bd' us' u rem_u (9 - v) (v + 1) then k10Dfs fuel' bd' us' u (v + 1) else true) &&
                      (if ((511 ^^^ (getUsed us u ||| getUsed us v)) &&& (1 <<< 0)) == 0 then true
                       else
                         let bd' := setC bd u v 0
                         let us' := setUsed (setUsed us u 0) v 0
                         let rem_u := 511 ^^^ getUsed us' u
                         if fwdOk bd' us' u rem_u (9 - v) (v + 1) then k10Dfs fuel' bd' us' u (v + 1) else true))))))))) = false := by
            intro k hk heq
            have hk_false := this k heq hk
            apply hand_f
            interval_cases k
            · exact Or.inl hk_false
            · exact Or.inr (Or.inl hk_false)
            · exact Or.inr (Or.inr (Or.inl hk_false))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hk_false)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk_false))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk_false)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk_false))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk_false)))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hk_false)))))))
          exact htc_val _ hcv rfl

/-- Derive `BdMatches`, `BdSym`, and `hfill` at `(u=2, v=3)` from `initBoardOk = true`. -/
private lemma initBoardOk_sound (c : BalancedColoring 10 9 1) {bd us : Nat} {r1 : List Nat}
    (hok : initBoardOk bd us r1 = true)
    (hrow0 : ∀ i : Fin 9, c.color 0 ⟨i.val + 1, by omega⟩ = i)
    (hM0 : ∀ k : Fin 4, c.color ⟨2 * k.val + 2, by omega⟩ ⟨2 * k.val + 3, by omega⟩ = 0)
    (hrow1 : ∀ i : Fin 8, (c.color 1 ⟨i.val + 2, by omega⟩).val = r1.getD i.val 9) :
    BdMatches bd us c ∧ BdSym bd ∧
    (∀ a b : Fin 10, a ≠ b → (a.val < 2 ∨ (a.val = 2 ∧ b.val < 3)) →
      getC bd a.val b.val = (c.color a b).val) := by
  unfold initBoardOk at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hok
  rcases hok with ⟨hbd_ok, hus_ok⟩
  have hexp_eq : ∀ u v : Nat, u < 10 → v < 10 → getC bd u v = expectedInitC r1 u v := fun u v hu hv =>
    hbd_ok u hu v hv
  have hsym_exp : ∀ u v : Nat, u < 10 → v < 10 → expectedInitC r1 u v = expectedInitC r1 v u := by
    intro u v hu hv
    interval_cases u <;> interval_cases v <;> simp [expectedInitC]
  have hsym : BdSym bd := fun u v hu hv => by
    rw [hexp_eq u v hu hv, hexp_eq v u hv hu, hsym_exp u v hu hv]
  have hmatch_val : ∀ u v : Fin 10, u ≠ v → getC bd u.val v.val = 9 ∨ getC bd u.val v.val = (c.color u v).val := by
    intro u v huv
    rw [hexp_eq u.val v.val u.isLt v.isLt]
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    have hpair : ∀ x y : Fin 10, x ≠ y → expectedInitC r1 x.val y.val ≠ 9 →
        expectedInitC r1 x.val y.val = (c.color x y).val := by
      intro x y hxy hne9
      unfold expectedInitC at hne9 ⊢
      have hx9 := x.isLt; have hy9 := y.isLt
      by_cases hxeq : x.val = y.val
      · exact (hxy (Fin.ext hxeq)).elim
      · simp only [show (x.val == y.val) = false by simp [hxeq], Bool.false_eq_true, ↓reduceIte] at hne9 ⊢
        by_cases hx0 : x.val = 0
        · simp only [hx0, beq_self_eq_true, ↓reduceIte]
          have := hrow0 ⟨y.val - 1, by omega⟩
          have hx0f : x = 0 := Fin.ext hx0
          have hyf : y = ⟨y.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hx0f, hyf]; exact (congrArg Fin.val this).symm
        · simp only [show (x.val == 0) = false by simp [hx0], Bool.false_eq_true, ↓reduceIte] at hne9 ⊢
          by_cases hy0 : y.val = 0
          · simp only [hy0, beq_self_eq_true, ↓reduceIte]
            have := hrow0 ⟨x.val - 1, by omega⟩
            have hy0f : y = 0 := Fin.ext hy0
            have hxf : x = ⟨x.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hy0f, c.symm, hxf]; exact (congrArg Fin.val this).symm
          · simp only [show (y.val == 0) = false by simp [hy0], Bool.false_eq_true, ↓reduceIte] at hne9 ⊢
            by_cases hx1 : x.val = 1
            · simp only [hx1, beq_self_eq_true, ↓reduceIte]
              have := hrow1 ⟨y.val - 2, by omega⟩
              have hx1f : x = 1 := Fin.ext hx1
              have hyf : y = ⟨y.val - 2 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hx1f, hyf]; exact this.symm
            · simp only [show (x.val == 1) = false by simp [hx1], Bool.false_eq_true, ↓reduceIte] at hne9 ⊢
              by_cases hy1 : y.val = 1
              · simp only [hy1, beq_self_eq_true, ↓reduceIte]
                have := hrow1 ⟨x.val - 2, by omega⟩
                have hy1f : y = 1 := Fin.ext hy1
                have hxf : x = ⟨x.val - 2 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hy1f, c.symm, hxf]; exact this.symm
              · simp only [show (y.val == 1) = false by simp [hy1], Bool.false_eq_true, ↓reduceIte] at hne9 ⊢
                have hm_cases : (x.val = 2 ∧ y.val = 3) ∨ (x.val = 3 ∧ y.val = 2) ∨
                    (x.val = 4 ∧ y.val = 5) ∨ (x.val = 5 ∧ y.val = 4) ∨
                    (x.val = 6 ∧ y.val = 7) ∨ (x.val = 7 ∧ y.val = 6) ∨
                    (x.val = 8 ∧ y.val = 9) ∨ (x.val = 9 ∧ y.val = 8) := by
                  split at hne9
                  · next hcond =>
                      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
                      simpa only [or_assoc] using hcond
                  · exact (hne9 rfl).elim
                rw [if_pos (by simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; simpa only [or_assoc] using hm_cases)]
                rcases hm_cases with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
                · rw [show x = 2 from Fin.ext a, show y = 3 from Fin.ext b]; exact (congrArg Fin.val (hM0 0)).symm
                · rw [show x = 3 from Fin.ext a, show y = 2 from Fin.ext b, c.symm]; exact (congrArg Fin.val (hM0 0)).symm
                · rw [show x = 4 from Fin.ext a, show y = 5 from Fin.ext b]; exact (congrArg Fin.val (hM0 1)).symm
                · rw [show x = 5 from Fin.ext a, show y = 4 from Fin.ext b, c.symm]; exact (congrArg Fin.val (hM0 1)).symm
                · rw [show x = 6 from Fin.ext a, show y = 7 from Fin.ext b]; exact (congrArg Fin.val (hM0 2)).symm
                · rw [show x = 7 from Fin.ext a, show y = 6 from Fin.ext b, c.symm]; exact (congrArg Fin.val (hM0 2)).symm
                · rw [show x = 8 from Fin.ext a, show y = 9 from Fin.ext b]; exact (congrArg Fin.val (hM0 3)).symm
                · rw [show x = 9 from Fin.ext a, show y = 8 from Fin.ext b, c.symm]; exact (congrArg Fin.val (hM0 3)).symm
    by_cases h9 : expectedInitC r1 u.val v.val = 9
    · exact Or.inl h9
    · exact Or.inr (hpair u v huv h9)
  have hm_used : ∀ u : Fin 10, ∀ a : Fin 9, (getUsed us u.val).testBit a.val = true →
      ∃ v : Fin 10, v ≠ u ∧ c.color u v = a ∧ getC bd u.val v.val = a.val := by
    intro u a hbit
    have h1 := hus_ok u.val u.isLt a.val a.isLt
    rw [hbit] at h1
    rcases List.any_eq_true.mp h1.symm with ⟨v, hv_mem, hv_cond⟩
    have hv10 : v < 10 := List.mem_range.mp hv_mem
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hv_cond
    let vf : Fin 10 := ⟨v, hv10⟩
    have hvu : vf ≠ u := fun h => hv_cond.1 (congrArg Fin.val h)
    have hget : getC bd u.val v = a.val := hv_cond.2
    have hne9 : getC bd u.val v ≠ 9 := by rw [hget]; have := a.isLt; omega
    have hcol : (c.color u vf).val = a.val := by
      rcases hmatch_val u vf hvu.symm with h | h
      · exact (hne9 h).elim
      · exact h.symm.trans hget
    exact ⟨vf, hvu, Fin.ext hcol, hget⟩
  have hfill : ∀ a b : Fin 10, a ≠ b → (a.val < 2 ∨ (a.val = 2 ∧ b.val < 3)) →
      getC bd a.val b.val = (c.color a b).val := by
    intro a b hab hor
    rcases hmatch_val a b hab with h9 | heq
    · exfalso
      rw [hexp_eq a.val b.val a.isLt b.isLt] at h9
      have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      rcases hor with ha2 | ⟨ha2, hb3⟩
      · interval_cases ha : a.val
        · have hbpos : b.val ≠ 0 := by intro hb0; exact hne (by omega)
          have hblt := b.isLt
          have hval : expectedInitC r1 0 b.val = b.val - 1 := by
            unfold expectedInitC
            rw [if_neg (by simp [Ne.symm hbpos]), if_pos (by simp)]
          rw [hval] at h9; omega
        · have hb_ne1 : b.val ≠ 1 := by intro hb1; exact hne (by omega)
          by_cases hb0 : b.val = 0
          · have hval : expectedInitC r1 1 0 = 0 := rfl
            rw [hb0, hval] at h9; omega
          · have hb_ge2 : 2 ≤ b.val := by omega
            have hblt := b.isLt
            have hval : expectedInitC r1 1 b.val = r1.getD (b.val - 2) 9 := by
              unfold expectedInitC
              rw [if_neg (by simp [Ne.symm hb_ne1]), if_neg (by simp), if_neg (by simp [hb0]), if_pos (by simp)]
            rw [hval, ← hrow1 ⟨b.val - 2, by omega⟩] at h9
            have hlt9 := (c.color 1 ⟨b.val - 2 + 2, by omega⟩).isLt
            omega
      · have hbe : b.val = 0 ∨ b.val = 1 := by omega
        rcases hbe with hb0 | hb1
        · have hval : expectedInitC r1 2 0 = 1 := rfl
          rw [ha2, hb0, hval] at h9; omega
        · have hval : expectedInitC r1 2 1 = r1.getD 0 9 := rfl
          rw [ha2, hb1, hval] at h9
          have hr := hrow1 0; dsimp at hr; rw [← hr] at h9
          have hlt9 := (c.color 1 ⟨0 + 2, by omega⟩).isLt
          omega
    · exact heq
  exact ⟨⟨hmatch_val, hm_used⟩, hsym, hfill⟩

/-! ### Part 5: `S_9 × B_4` WLOG Normalization & `hasRainbow_K24_m9_t1` -/

/-- The 24 permutations of `Fin 4` (for indexing `B_4` witnesses independently of `List.permutations` order). -/
private def pOrdList : List (List Nat) := [
  [0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
  [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
  [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
  [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]
]

/-- All 44 derangements of `[0, 1, 2, 3, 4]`. -/
private def der5List : List (List Nat) := [
  [1, 0, 3, 4, 2], [1, 0, 4, 2, 3], [1, 2, 0, 4, 3], [1, 2, 3, 4, 0], [1, 2, 4, 0, 3],
  [1, 3, 0, 4, 2], [1, 3, 4, 0, 2], [1, 3, 4, 2, 0], [1, 4, 0, 2, 3], [1, 4, 3, 0, 2],
  [1, 4, 3, 2, 0], [2, 0, 1, 4, 3], [2, 0, 3, 4, 1], [2, 0, 4, 1, 3], [2, 3, 0, 4, 1],
  [2, 3, 1, 4, 0], [2, 3, 4, 0, 1], [2, 3, 4, 1, 0], [2, 4, 0, 1, 3], [2, 4, 1, 0, 3],
  [2, 4, 3, 0, 1], [2, 4, 3, 1, 0], [3, 0, 1, 4, 2], [3, 0, 4, 1, 2], [3, 0, 4, 2, 1],
  [3, 2, 0, 4, 1], [3, 2, 1, 4, 0], [3, 2, 4, 0, 1], [3, 2, 4, 1, 0], [3, 4, 0, 1, 2],
  [3, 4, 0, 2, 1], [3, 4, 1, 0, 2], [3, 4, 1, 2, 0], [4, 0, 1, 2, 3], [4, 0, 3, 1, 2],
  [4, 0, 3, 2, 1], [4, 2, 0, 1, 3], [4, 2, 1, 0, 3], [4, 2, 3, 0, 1], [4, 2, 3, 1, 0],
  [4, 3, 0, 1, 2], [4, 3, 0, 2, 1], [4, 3, 1, 0, 2], [4, 3, 1, 2, 0]
]

private def wit012Bi : List Nat :=
  [0, 8, 144, 0, 8, 0, 0, 0, 8, 8, 8, 148, 4, 12, 4, 4, 12, 12, 12, 12, 4, 4,
   20, 16, 20, 16, 128, 16, 16, 16, 20, 20, 20, 28, 28, 24, 24, 136, 24, 24, 28, 24, 28, 28]

private def wit012Rep : List Nat :=
  [3, 3, 0, 4, 4, 5, 6, 7, 5, 7, 6, 0, 5, 5, 3, 4, 7, 6, 3, 4, 6, 7,
   4, 6, 7, 4, 0, 3, 5, 7, 6, 3, 5, 4, 7, 6, 4, 0, 5, 3, 6, 7, 5, 3]

private def wit024Bi : List Nat :=
  [276, 284, 144, 151, 159, 279, 0, 0, 287, 8, 8, 148, 243, 251, 338, 181, 251, 243, 346, 189, 251, 243,
   374, 270, 374, 343, 145, 200, 200, 128, 128, 53, 189, 382, 382, 262, 351, 153, 192, 192, 136, 136, 181, 61]

private def wit024Rep : List Nat :=
  [6, 6, 1, 8, 8, 8, 10, 11, 8, 11, 10, 2, 9, 9, 6, 9, 13, 12, 6, 9, 12, 13,
   9, 12, 13, 8, 6, 10, 11, 11, 10, 12, 13, 9, 13, 12, 8, 6, 11, 10, 10, 11, 13, 12]

private def b4PermList (bi : Nat) : List Nat :=
  let po := pOrdList.getD (bi / 16) [0, 1, 2, 3]
  let mask := bi % 16
  (List.range 4).flatMap fun k =>
    let fl := (mask >>> k) &&& 1
    let p := po.getD k 0
    [2 * p + fl, 2 * p + (1 - fl)]

private def isB4List (g : List Nat) : Bool :=
  g.length == 8 &&
  (List.range 8).all (fun i => g.contains i) &&
  (List.range 4).all (fun k =>
    let a := g.getD (2 * k) 9
    let b := g.getD (2 * k + 1) 9
    a / 2 == b / 2)

private def mkRow1List (a b c : Nat) (rem : List Nat) (d : List Nat) : List Nat :=
  (List.range 8).map fun i =>
    if i == a then b
    else if i == b then c
    else if i == c then a
    else
      match rem.idxOf? i with
      | some j => rem.getD (d.getD j 0) 0
      | none => 0

private def conjCheck (g p r : List Nat) : Bool :=
  (List.range 8).all fun i =>
    g.getD (p.getD i 9) 9 == r.getD (g.getD i 9) 9

private def rep0List : List (List Nat) :=
  rep1List.map (fun r => r.map (· - 1))

private lemma der5_all_listed :
    (List.range 5).all (fun a =>
      (List.range 5).all (fun b =>
        (List.range 5).all (fun c =>
          (List.range 5).all (fun d =>
            (List.range 5).all (fun e =>
              let l := [a, b, c, d, e]
              !(b != a && c != a && c != b && d != a && d != b && d != c &&
                e != a && e != b && e != c && e != d &&
                a != 0 && b != 1 && c != 2 && d != 3 && e != 4) ||
              der5List.contains l))))) = true :=
  Eq.refl true

private lemma der5_hits_rep_012 :
    (List.zip der5List (List.zip wit012Bi wit012Rep)).all (fun p =>
      let g := b4PermList p.2.1
      isB4List g && (p.2.2 < 14) && conjCheck g (mkRow1List 0 1 2 [3, 4, 5, 6, 7] p.1) (rep0List.getD p.2.2 [])) = true :=
  Eq.refl true

private lemma der5_hits_rep_024 :
    (List.zip der5List (List.zip wit024Bi wit024Rep)).all (fun p =>
      let g := b4PermList p.2.1
      isB4List g && (p.2.2 < 14) && conjCheck g (mkRow1List 0 2 4 [1, 3, 5, 6, 7] p.1) (rep0List.getD p.2.2 [])) = true :=
  Eq.refl true

private lemma rep_unsat_by_idx {ri : Nat} (hri : ri < 14) :
    let bs := repBoardList.getD ri (0, 0)
    k10Dfs 77 bs.1 bs.2 2 3 = true := by
  interval_cases ri
  · exact rep0_unsat
  · exact rep1_unsat
  · exact rep2_unsat
  · exact rep3_unsat
  · exact rep4_unsat
  · exact rep5_unsat
  · exact rep6_unsat
  · exact rep7_unsat
  · exact rep8_unsat
  · exact rep9_unsat
  · exact rep10_unsat
  · exact rep11_unsat
  · exact rep12_unsat
  · exact rep13_unsat

/-- A permutation in `B_4` preserves the 4 pairs `{(0,1), (2,3), (4,5), (6,7)}`. -/
private def IsB4 (g : Equiv.Perm (Fin 8)) : Prop :=
  ∀ k : Fin 4, (g ⟨2 * k.val, by omega⟩).val / 2 = (g ⟨2 * k.val + 1, by omega⟩).val / 2

private lemma isB4_of_list {gL : List Nat} (hb : isB4List gL = true) :
    ∃ g : Equiv.Perm (Fin 8), IsB4 g ∧ ∀ i : Fin 8, (g i).val = gL.getD i.val 9 := by
  unfold isB4List at hb
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, List.contains_eq_mem,
    decide_eq_true_eq] at hb
  rcases hb with ⟨⟨hlen, hsurj_n⟩, hpair_n⟩
  have hlt8 : ∀ i : Fin 8, gL.getD i.val 9 < 8 := by
    have hmap : (Finset.univ.image (fun i : Fin 8 => gL.getD i.val 9)) ⊇ Finset.univ.image (fun i : Fin 8 => i.val) := by
      intro x hx
      rcases mem_image.mp hx with ⟨j, _, rfl⟩
      rcases List.mem_iff_getElem.mp (hsurj_n j.val j.isLt) with ⟨idx, hidx, hval⟩
      refine mem_image.mpr ⟨⟨idx, by omega⟩, mem_univ _, ?_⟩
      simp [List.getD_eq_getElem?_getD, hidx, hval]
    have hcard_ge : 8 ≤ (Finset.univ.image (fun i : Fin 8 => gL.getD i.val 9)).card := by
      have : (Finset.univ.image (fun i : Fin 8 => i.val)).card = 8 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => Fin.ext h)]; simp
      exact this ▸ Finset.card_le_card hmap
    have hcard_le : (Finset.univ.image (fun i : Fin 8 => gL.getD i.val 9)).card ≤ 8 := by
      calc (Finset.univ.image (fun i : Fin 8 => gL.getD i.val 9)).card
          ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_image_le
        _ = 8 := by simp
    have hsub_eq : Finset.univ.image (fun i : Fin 8 => gL.getD i.val 9) =
        Finset.univ.image (fun i : Fin 8 => i.val) :=
      (Finset.eq_of_subset_of_card_le hmap (by
        have hci : (Finset.univ.image (fun i : Fin 8 => i.val)).card = 8 := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => Fin.ext h)]; simp
        omega)).symm
    intro i
    have hi : gL.getD i.val 9 ∈ Finset.univ.image (fun j : Fin 8 => j.val) := by
      rw [← hsub_eq]; exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
    rcases mem_image.mp hi with ⟨j, _, hj⟩
    rw [← hj]; exact j.isLt
  let fn : Fin 8 → Fin 8 := fun i => ⟨gL.getD i.val 9, hlt8 i⟩
  have hsurj : Function.Surjective fn := fun j => by
    rcases List.mem_iff_getElem.mp (hsurj_n j.val j.isLt) with ⟨idx, hidx, hval⟩
    exact ⟨⟨idx, by omega⟩, Fin.ext (by simp [fn, List.getD_eq_getElem?_getD, hidx, hval])⟩
  let g : Equiv.Perm (Fin 8) := Equiv.ofBijective fn (Finite.surjective_iff_bijective.mp hsurj)
  refine ⟨g, fun k => hpair_n k.val k.isLt, fun _ => rfl⟩

/-- Apply `g ∈ B_4` simultaneously to vertices `{2..9}` and colors `{1..8}`, preserving
vertex `0` (`c(0, i+1) = i`) and matching `M_0` (`c(2k+2, 2k+3) = 0`). -/
private def liftB4Vert (g : Equiv.Perm (Fin 8)) : Equiv.Perm (Fin 10) where
  toFun u := if hu : 2 ≤ u.val then ⟨(g ⟨u.val - 2, by omega⟩).val + 2, by omega⟩ else u
  invFun u := if hu : 2 ≤ u.val then ⟨(g.symm ⟨u.val - 2, by omega⟩).val + 2, by omega⟩ else u
  left_inv u := by
    by_cases hu : 2 ≤ u.val
    · simp only [dif_pos hu, show 2 ≤ (g ⟨u.val - 2, by omega⟩).val + 2 by omega, ↓reduceDIte]
      apply Fin.ext
      have hsub : (⟨(g ⟨u.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin 8) = g ⟨u.val - 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      change (g.symm ⟨(g ⟨u.val - 2, by omega⟩).val + 2 - 2, by omega⟩).val + 2 = u.val
      rw [hsub, g.symm_apply_apply]; dsimp; omega
    · simp [hu]
  right_inv u := by
    by_cases hu : 2 ≤ u.val
    · simp only [dif_pos hu, show 2 ≤ (g.symm ⟨u.val - 2, by omega⟩).val + 2 by omega, ↓reduceDIte]
      apply Fin.ext
      have hsub : (⟨(g.symm ⟨u.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin 8) = g.symm ⟨u.val - 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      change (g ⟨(g.symm ⟨u.val - 2, by omega⟩).val + 2 - 2, by omega⟩).val + 2 = u.val
      rw [hsub, g.apply_symm_apply]; dsimp; omega
    · simp [hu]

private def liftB4Col (g : Equiv.Perm (Fin 8)) : Equiv.Perm (Fin 9) where
  toFun a := if ha : 1 ≤ a.val then ⟨(g ⟨a.val - 1, by omega⟩).val + 1, by omega⟩ else a
  invFun a := if ha : 1 ≤ a.val then ⟨(g.symm ⟨a.val - 1, by omega⟩).val + 1, by omega⟩ else a
  left_inv a := by
    by_cases ha : 1 ≤ a.val
    · simp only [dif_pos ha, show 1 ≤ (g ⟨a.val - 1, by omega⟩).val + 1 by omega, ↓reduceDIte]
      apply Fin.ext
      have hsub : (⟨(g ⟨a.val - 1, by omega⟩).val + 1 - 1, by omega⟩ : Fin 8) = g ⟨a.val - 1, by omega⟩ :=
        Fin.ext rfl
      change (g.symm ⟨(g ⟨a.val - 1, by omega⟩).val + 1 - 1, by omega⟩).val + 1 = a.val
      rw [hsub, g.symm_apply_apply]; dsimp; omega
    · simp [ha]
  right_inv a := by
    by_cases ha : 1 ≤ a.val
    · simp only [dif_pos ha, show 1 ≤ (g.symm ⟨a.val - 1, by omega⟩).val + 1 by omega, ↓reduceDIte]
      apply Fin.ext
      have hsub : (⟨(g.symm ⟨a.val - 1, by omega⟩).val + 1 - 1, by omega⟩ : Fin 8) = g.symm ⟨a.val - 1, by omega⟩ :=
        Fin.ext rfl
      change (g ⟨(g.symm ⟨a.val - 1, by omega⟩).val + 1 - 1, by omega⟩).val + 1 = a.val
      rw [hsub, g.apply_symm_apply]; dsimp; omega
    · simp [ha]

private lemma isB4_symm {g : Equiv.Perm (Fin 8)} (hg : IsB4 g) : IsB4 g.symm := by
  intro k
  let a := g.symm ⟨2 * k.val, by omega⟩
  let b := g.symm ⟨2 * k.val + 1, by omega⟩
  have hga : g a = ⟨2 * k.val, by omega⟩ := g.apply_symm_apply _
  have hgb : g b = ⟨2 * k.val + 1, by omega⟩ := g.apply_symm_apply _
  have hpartner : ∀ x : Fin 8, (g ⟨2 * (x.val / 2), by omega⟩).val / 2 =
      (g ⟨2 * (x.val / 2) + 1, by omega⟩).val / 2 := fun x => hg ⟨x.val / 2, by omega⟩
  have hsame : ∀ x y : Fin 8, x.val / 2 = y.val / 2 → (g x).val / 2 = (g y).val / 2 := by
    intro x y hxy
    have hpx := hpartner x
    have hx_v : x.val = 2 * (x.val / 2) ∨ x.val = 2 * (x.val / 2) + 1 := by omega
    have hy_v : y.val = 2 * (x.val / 2) ∨ y.val = 2 * (x.val / 2) + 1 := by omega
    have hgx : (g x).val / 2 = (g ⟨2 * (x.val / 2), by omega⟩).val / 2 := by
      rcases hx_v with h | h
      · exact congrArg (fun z => (g z).val / 2) (Fin.ext h)
      · exact (congrArg (fun z => (g z).val / 2) (Fin.ext h)).trans hpx.symm
    have hgy : (g y).val / 2 = (g ⟨2 * (x.val / 2), by omega⟩).val / 2 := by
      rcases hy_v with h | h
      · exact congrArg (fun z => (g z).val / 2) (Fin.ext h)
      · exact (congrArg (fun z => (g z).val / 2) (Fin.ext h)).trans hpx.symm
    exact hgx.trans hgy.symm
  -- Count: the 2-element block containing `a` maps into the 2-element block `{2k, 2k+1}`!
  let partner (x : Fin 8) : Fin 8 :=
    if hx : x.val % 2 = 0 then ⟨x.val + 1, by have := x.isLt; omega⟩ else ⟨x.val - 1, by have := x.isLt; omega⟩
  have hpa_ne : partner a ≠ a := by
    dsimp [partner]; split <;> (intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
  have hpa_div : (partner a).val / 2 = a.val / 2 := by
    dsimp [partner]; split
    · change (a.val + 1) / 2 = a.val / 2; omega
    · change (a.val - 1) / 2 = a.val / 2; omega
  have hgpa_div : (g (partner a)).val / 2 = k.val := by
    have := hsame (partner a) a hpa_div
    rw [hga] at this
    change (g (partner a)).val / 2 = (2 * k.val) / 2 at this
    omega
  have hgpa_ne : g (partner a) ≠ g a := fun h => hpa_ne (g.injective h)
  have hgpa_eq : g (partner a) = ⟨2 * k.val + 1, by omega⟩ := by
    rw [hga] at hgpa_ne
    apply Fin.ext
    have hne_v : (g (partner a)).val ≠ 2 * k.val := fun h => hgpa_ne (Fin.ext h)
    dsimp; omega
  have hb_eq : b = partner a := g.injective (hgb.trans hgpa_eq.symm)
  change a.val / 2 = b.val / 2
  rw [hb_eq, hpa_div]

private lemma isB4_trans {g1 g2 : Equiv.Perm (Fin 8)} (h1 : IsB4 g1) (h2 : IsB4 g2) :
    IsB4 (g1.trans g2) := by
  have hsame : ∀ (g : Equiv.Perm (Fin 8)), IsB4 g → ∀ x y : Fin 8, x.val / 2 = y.val / 2 →
      (g x).val / 2 = (g y).val / 2 := by
    intro g hg x y hxy
    have hpx := hg ⟨x.val / 2, by omega⟩
    have hx_v : x.val = 2 * (x.val / 2) ∨ x.val = 2 * (x.val / 2) + 1 := by omega
    have hy_v : y.val = 2 * (x.val / 2) ∨ y.val = 2 * (x.val / 2) + 1 := by omega
    have hgx : (g x).val / 2 = (g ⟨2 * (x.val / 2), by omega⟩).val / 2 := by
      rcases hx_v with h | h
      · exact congrArg (fun z => (g z).val / 2) (Fin.ext h)
      · exact (congrArg (fun z => (g z).val / 2) (Fin.ext h)).trans hpx.symm
    have hgy : (g y).val / 2 = (g ⟨2 * (x.val / 2), by omega⟩).val / 2 := by
      rcases hy_v with h | h
      · exact congrArg (fun z => (g z).val / 2) (Fin.ext h)
      · exact (congrArg (fun z => (g z).val / 2) (Fin.ext h)).trans hpx.symm
    exact hgx.trans hgy.symm
  intro k
  exact hsame g2 h2 _ _ (h1 k)

private def relabelB4 (c : BalancedColoring 10 9 1) (g : Equiv.Perm (Fin 8)) :
    BalancedColoring 10 9 1 :=
  relabelColoring c (liftB4Vert g) (liftB4Col g)

private lemma relabelB4_preserves (c : BalancedColoring 10 9 1) {g : Equiv.Perm (Fin 8)} (hg : IsB4 g)
    (p : Fin 8 → Fin 8)
    (hrow0 : ∀ i : Fin 9, c.color 0 ⟨i.val + 1, by omega⟩ = i)
    (hM0 : ∀ k : Fin 4, c.color ⟨2 * k.val + 2, by omega⟩ ⟨2 * k.val + 3, by omega⟩ = 0)
    (hrow1 : ∀ i : Fin 8, c.color 1 ⟨i.val + 2, by omega⟩ = ⟨(p i).val + 1, by omega⟩) :
    (∀ i : Fin 9, (relabelB4 c g).color 0 ⟨i.val + 1, by omega⟩ = i) ∧
    (∀ k : Fin 4, (relabelB4 c g).color ⟨2 * k.val + 2, by omega⟩ ⟨2 * k.val + 3, by omega⟩ = 0) ∧
    (∀ i : Fin 8, (relabelB4 c g).color 1 ⟨i.val + 2, by omega⟩ = ⟨(g (p (g.symm i))).val + 1, by omega⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hv1 : (liftB4Vert g).symm 0 = 0 := rfl
    by_cases hi : i.val = 0
    · have h0v : (liftB4Vert g).symm ⟨i.val + 1, by omega⟩ = 1 := by
        change (if h : 2 ≤ i.val + 1 then (⟨(g.symm ⟨i.val + 1 - 2, by omega⟩).val + 2, by omega⟩ : Fin 10) else ⟨i.val + 1, by omega⟩) = 1
        rw [dif_neg (by omega)]; exact Fin.ext (by change i.val + 1 = 1; omega)
      have h1eq : (1 : Fin 10) = ⟨(0 : Fin 9).val + 1, by omega⟩ := rfl
      change liftB4Col g (c.color ((liftB4Vert g).symm 0) ((liftB4Vert g).symm ⟨i.val + 1, by omega⟩)) = i
      rw [hv1, h0v, h1eq, hrow0 0]; exact Fin.ext hi.symm
    · have hge2 : (liftB4Vert g).symm ⟨i.val + 1, by omega⟩ = ⟨(g.symm ⟨i.val - 1, by omega⟩).val + 2, by omega⟩ := by
        change (if h : 2 ≤ i.val + 1 then (⟨(g.symm ⟨i.val + 1 - 2, by omega⟩).val + 2, by omega⟩ : Fin 10) else ⟨i.val + 1, by omega⟩) = _
        rw [dif_pos (by omega)]
        apply Fin.ext
        change (g.symm ⟨i.val + 1 - 2, by omega⟩).val + 2 = (g.symm ⟨i.val - 1, by omega⟩).val + 2
        exact congrArg (fun z => (g.symm z).val + 2) (Fin.ext (by change i.val + 1 - 2 = i.val - 1; omega))
      change liftB4Col g (c.color ((liftB4Vert g).symm 0) ((liftB4Vert g).symm ⟨i.val + 1, by omega⟩)) = i
      rw [hv1, hge2, hrow0 ⟨(g.symm ⟨i.val - 1, by omega⟩).val + 1, by omega⟩]
      change (if h : 1 ≤ (g.symm ⟨i.val - 1, by omega⟩).val + 1 then
        (⟨(g ⟨(g.symm ⟨i.val - 1, by omega⟩).val + 1 - 1, by omega⟩).val + 1, by omega⟩ : Fin 9) else ⟨(g.symm ⟨i.val - 1, by omega⟩).val + 1, by omega⟩) = i
      rw [dif_pos (by omega)]
      apply Fin.ext
      have heq : (⟨(g.symm ⟨i.val - 1, by omega⟩).val + 1 - 1, by omega⟩ : Fin 8) = g.symm ⟨i.val - 1, by omega⟩ := Fin.ext rfl
      change (g ⟨(g.symm ⟨i.val - 1, by omega⟩).val + 1 - 1, by omega⟩).val + 1 = i.val
      rw [heq, g.apply_symm_apply]; change i.val - 1 + 1 = i.val; omega
  · intro k
    have hv1 : (liftB4Vert g).symm ⟨2 * k.val + 2, by omega⟩ =
        ⟨(g.symm ⟨2 * k.val, by omega⟩).val + 2, by omega⟩ := by
      change (if h : 2 ≤ 2 * k.val + 2 then (⟨(g.symm ⟨2 * k.val + 2 - 2, by omega⟩).val + 2, by omega⟩ : Fin 10) else ⟨2 * k.val + 2, by omega⟩) = _
      rw [dif_pos (by omega)]
      exact Fin.ext (congrArg (fun z => (g.symm z).val + 2) (Fin.ext (by change 2 * k.val + 2 - 2 = 2 * k.val; omega)))
    have hv2 : (liftB4Vert g).symm ⟨2 * k.val + 3, by omega⟩ =
        ⟨(g.symm ⟨2 * k.val + 1, by omega⟩).val + 2, by omega⟩ := by
      change (if h : 2 ≤ 2 * k.val + 3 then (⟨(g.symm ⟨2 * k.val + 3 - 2, by omega⟩).val + 2, by omega⟩ : Fin 10) else ⟨2 * k.val + 3, by omega⟩) = _
      rw [dif_pos (by omega)]
      exact Fin.ext (congrArg (fun z => (g.symm z).val + 2) (Fin.ext (by change 2 * k.val + 3 - 2 = 2 * k.val + 1; omega)))
    set x := g.symm ⟨2 * k.val, by omega⟩
    set y := g.symm ⟨2 * k.val + 1, by omega⟩
    have hxy_div : x.val / 2 = y.val / 2 := isB4_symm hg k
    have hxy_ne : x ≠ y := fun h => by
      have h1 := congrArg g h; simp [x, y] at h1
    have hcol0 : c.color ⟨x.val + 2, by omega⟩ ⟨y.val + 2, by omega⟩ = 0 := by
      let m : Fin 4 := ⟨x.val / 2, by omega⟩
      have hm := hM0 m
      have hx_o : x.val = 2 * m.val ∨ x.val = 2 * m.val + 1 := by dsimp [m]; omega
      have hy_o : y.val = 2 * m.val ∨ y.val = 2 * m.val + 1 := by dsimp [m]; omega
      rcases hx_o with hxe | hxe <;> rcases hy_o with hye | hye
      · exact (hxy_ne (Fin.ext (by omega))).elim
      · have h1 : (⟨x.val + 2, by omega⟩ : Fin 10) = ⟨2 * m.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have h2 : (⟨y.val + 2, by omega⟩ : Fin 10) = ⟨2 * m.val + 3, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1, h2]; exact hm
      · have h1 : (⟨x.val + 2, by omega⟩ : Fin 10) = ⟨2 * m.val + 3, by omega⟩ := Fin.ext (by dsimp; omega)
        have h2 : (⟨y.val + 2, by omega⟩ : Fin 10) = ⟨2 * m.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1, h2, c.symm]; exact hm
      · exact (hxy_ne (Fin.ext (by omega))).elim
    change liftB4Col g (c.color ((liftB4Vert g).symm ⟨2 * k.val + 2, by omega⟩) ((liftB4Vert g).symm ⟨2 * k.val + 3, by omega⟩)) = 0
    rw [hv1, hv2, hcol0]; rfl
  · intro i
    have hv1 : (liftB4Vert g).symm 1 = 1 := rfl
    have hv2 : (liftB4Vert g).symm ⟨i.val + 2, by omega⟩ = ⟨(g.symm i).val + 2, by omega⟩ := by
      change (if h : 2 ≤ i.val + 2 then (⟨(g.symm ⟨i.val + 2 - 2, by omega⟩).val + 2, by omega⟩ : Fin 10) else ⟨i.val + 2, by omega⟩) = _
      rw [dif_pos (by omega)]
      exact Fin.ext (congrArg (fun z => (g.symm z).val + 2) (Fin.ext (by change i.val + 2 - 2 = i.val; omega)))
    change liftB4Col g (c.color ((liftB4Vert g).symm 1) ((liftB4Vert g).symm ⟨i.val + 2, by omega⟩)) = ⟨(g (p (g.symm i))).val + 1, by omega⟩
    rw [hv1, hv2, hrow1 (g.symm i)]
    change (if h : 1 ≤ (p (g.symm i)).val + 1 then (⟨(g ⟨(p (g.symm i)).val + 1 - 1, by omega⟩).val + 1, by omega⟩ : Fin 9) else ⟨(p (g.symm i)).val + 1, by omega⟩) = _
    rw [dif_pos (by omega)]
    exact Fin.ext (congrArg (fun z => (g z).val + 1) (Fin.ext (by change (p (g.symm i)).val + 1 - 1 = (p (g.symm i)).val; omega)))

private def b4Flip (k : Fin 4) : Equiv.Perm (Fin 8) where
  toFun i :=
    if i.val = 2 * k.val then ⟨2 * k.val + 1, by omega⟩
    else if i.val = 2 * k.val + 1 then ⟨2 * k.val, by omega⟩
    else i
  invFun i :=
    if i.val = 2 * k.val then ⟨2 * k.val + 1, by omega⟩
    else if i.val = 2 * k.val + 1 then ⟨2 * k.val, by omega⟩
    else i
  left_inv i := by
    by_cases h1 : i.val = 2 * k.val
    · simp [h1]; exact Fin.ext h1.symm
    · by_cases h2 : i.val = 2 * k.val + 1
      · simp [h2]; exact Fin.ext h2.symm
      · simp [h1, h2]
  right_inv i := by
    by_cases h1 : i.val = 2 * k.val
    · simp [h1]; exact Fin.ext h1.symm
    · by_cases h2 : i.val = 2 * k.val + 1
      · simp [h2]; exact Fin.ext h2.symm
      · simp [h1, h2]

private lemma isB4_flip (k : Fin 4) : IsB4 (b4Flip k) := by
  intro j; dsimp [b4Flip]
  by_cases h : j = k
  · subst h; simp only [↓reduceIte, show (2 * j.val + 1) ≠ 2 * j.val by omega]; omega
  · have hne : j.val ≠ k.val := fun he => h (Fin.ext he)
    simp [show 2 * j.val ≠ 2 * k.val by omega, show 2 * j.val ≠ 2 * k.val + 1 by omega,
          show 2 * j.val + 1 ≠ 2 * k.val by omega]
    omega

private def b4SwapFn (k1 k2 : Fin 4) (i : Fin 8) : Fin 8 :=
  if i.val / 2 = k1.val then ⟨2 * k2.val + i.val % 2, by omega⟩
  else if i.val / 2 = k2.val then ⟨2 * k1.val + i.val % 2, by omega⟩
  else i

private lemma b4SwapFn_invol : ∀ k1 k2 : Fin 4, ∀ i : Fin 8,
    b4SwapFn k1 k2 (b4SwapFn k1 k2 i) = i := by
  decide

private def b4Swap (k1 k2 : Fin 4) : Equiv.Perm (Fin 8) where
  toFun := b4SwapFn k1 k2
  invFun := b4SwapFn k1 k2
  left_inv := b4SwapFn_invol k1 k2
  right_inv := b4SwapFn_invol k1 k2

private lemma isB4_swap (k1 k2 : Fin 4) : IsB4 (b4Swap k1 k2) := by
  intro j; dsimp [b4Swap, b4SwapFn]
  by_cases h1 : j.val = k1.val
  · rw [if_pos (show (2 * j.val) / 2 = k1.val by omega), if_pos (show (2 * j.val + 1) / 2 = k1.val by omega)]
    change (2 * k2.val + (2 * j.val) % 2) / 2 = (2 * k2.val + (2 * j.val + 1) % 2) / 2; omega
  · by_cases h2 : j.val = k2.val
    · rw [if_neg (show (2 * j.val) / 2 ≠ k1.val by omega), if_pos (show (2 * j.val) / 2 = k2.val by omega),
          if_neg (show (2 * j.val + 1) / 2 ≠ k1.val by omega), if_pos (show (2 * j.val + 1) / 2 = k2.val by omega)]
      change (2 * k1.val + (2 * j.val) % 2) / 2 = (2 * k1.val + (2 * j.val + 1) % 2) / 2; omega
    · rw [if_neg (show (2 * j.val) / 2 ≠ k1.val by omega), if_neg (show (2 * j.val) / 2 ≠ k2.val by omega),
          if_neg (show (2 * j.val + 1) / 2 ≠ k1.val by omega), if_neg (show (2 * j.val + 1) / 2 ≠ k2.val by omega)]
      change (2 * j.val) / 2 = (2 * j.val + 1) / 2; omega

/-- Any 3-cycle `(a, b, d)` of a `Fin 8` permutation can be conjugated by `B_4` to either
`(0, 1, 2)` or `(0, 2, 4)`. -/
private lemma exists_b4_norm_3cycle (p : Equiv.Perm (Fin 8)) {a : Fin 8}
    (ha_ne : p a ≠ a) (h3 : p (p (p a)) = a) :
    ∃ g : Equiv.Perm (Fin 8), IsB4 g ∧
      let q := (g.symm.trans p).trans g
      (q 0 = 1 ∧ q 1 = 2 ∧ q 2 = 0) ∨ (q 0 = 2 ∧ q 2 = 4 ∧ q 4 = 0) := by
  let moveToEven (x : Fin 8) (t : Fin 4) : Equiv.Perm (Fin 8) :=
    (b4Swap ⟨x.val / 2, by omega⟩ t).trans (if x.val % 2 = 1 then b4Flip t else Equiv.refl _)
  have hisB4_m : ∀ x t, IsB4 (moveToEven x t) := fun x t =>
    isB4_trans (isB4_swap _ _) (by split <;> [exact isB4_flip _; exact fun _ => by change (2 * _) / 2 = (2 * _ + 1) / 2; omega])
  have hmove_val : ∀ x t, moveToEven x t x = ⟨2 * t.val, by omega⟩ := fun x t => by
    have hs : b4Swap ⟨x.val / 2, by omega⟩ t x = ⟨2 * t.val + x.val % 2, by omega⟩ := by
      change (if x.val / 2 = x.val / 2 then (⟨2 * t.val + x.val % 2, by omega⟩ : Fin 8) else _) = _
      rw [if_pos rfl]
    change (if x.val % 2 = 1 then b4Flip t else Equiv.refl _) (b4Swap ⟨x.val / 2, by omega⟩ t x) = _
    rw [hs]
    by_cases hmod : x.val % 2 = 1
    · rw [if_pos hmod]
      change (if 2 * t.val + x.val % 2 = 2 * t.val then _ else if 2 * t.val + x.val % 2 = 2 * t.val + 1 then (⟨2 * t.val, by omega⟩ : Fin 8) else _) = _
      rw [if_neg (by omega), if_pos (by omega)]
    · rw [if_neg hmod]
      exact Fin.ext (by change 2 * t.val + x.val % 2 = 2 * t.val; omega)
  let g1 := moveToEven a 0
  have hg1 : IsB4 g1 := hisB4_m a 0
  let p1 := (g1.symm.trans p).trans g1
  have hga0 : g1 a = 0 := hmove_val a 0
  have hp1_0 : p1 0 = g1 (p a) := by
    dsimp [p1]
    have : g1.symm 0 = a := g1.injective (by rw [g1.apply_symm_apply, hga0])
    rw [this]
  have hp1_3 : p1 (p1 (p1 0)) = 0 := by
    dsimp [p1]
    have h0 : g1.symm 0 = a := g1.injective (by rw [g1.apply_symm_apply, hga0])
    simp [h0, h3, hga0]
  have hp1_ne0 : p1 0 ≠ 0 := by
    intro h; apply ha_ne; apply g1.injective; rw [← hp1_0, h, hga0]
  have hp1_ne_p0 : p1 (p1 0) ≠ 0 := by
    intro h
    have : p1 (p1 0) = 0 := h
    rw [this] at hp1_3; exact hp1_ne0 hp1_3
  have hp1_ne_p1 : p1 (p1 0) ≠ p1 0 := fun h => by
    have := p1.injective h; exact hp1_ne0 this
  let b := p1 0
  by_cases hb1 : b = 1
  · -- Cycle `(0, 1, c)` with `c ∉ {0, 1}`: move `c` to `2` fixing `0, 1`!
    let cc := p1 1
    have hcc0 : cc ≠ 0 := by dsimp [cc]; rw [← hb1]; exact hp1_ne_p0
    have hcc1 : cc ≠ 1 := by dsimp [cc]; rw [← hb1]; exact hp1_ne_p1
    have hcc_div : cc.val / 2 ≠ 0 := by omega
    let g2 := moveToEven cc 1
    have hg2 : IsB4 g2 := hisB4_m cc 1
    have hg2_0 : g2 0 = 0 := by
      have hs : b4Swap ⟨cc.val / 2, by omega⟩ 1 0 = 0 := by
        change b4SwapFn ⟨cc.val / 2, by omega⟩ 1 0 = 0; unfold b4SwapFn
        rw [if_neg (by change 0 ≠ cc.val / 2; exact hcc_div.symm), if_neg (by decide)]
      change (if cc.val % 2 = 1 then b4Flip 1 else Equiv.refl _) (b4Swap ⟨cc.val / 2, by omega⟩ 1 0) = 0
      rw [hs]; split <;> rfl
    have hg2_1 : g2 1 = 1 := by
      have hs : b4Swap ⟨cc.val / 2, by omega⟩ 1 1 = 1 := by
        change b4SwapFn ⟨cc.val / 2, by omega⟩ 1 1 = 1; unfold b4SwapFn
        rw [if_neg (by change 0 ≠ cc.val / 2; exact hcc_div.symm), if_neg (by decide)]
      change (if cc.val % 2 = 1 then b4Flip 1 else Equiv.refl _) (b4Swap ⟨cc.val / 2, by omega⟩ 1 1) = 1
      rw [hs]; split <;> rfl
    have hg2_c : g2 cc = 2 := hmove_val cc 1
    refine ⟨g1.trans g2, isB4_trans hg1 hg2, Or.inl ?_⟩
    let q := ((g1.trans g2).symm.trans p).trans (g1.trans g2)
    have hq_eq : ∀ x, q x = g2 (p1 (g2.symm x)) := fun _ => rfl
    have hgs0 : g2.symm 0 = 0 := g2.injective (by rw [g2.apply_symm_apply, hg2_0])
    have hgs1 : g2.symm 1 = 1 := g2.injective (by rw [g2.apply_symm_apply, hg2_1])
    have hgs2 : g2.symm 2 = cc := g2.injective (by rw [g2.apply_symm_apply, hg2_c])
    refine ⟨by rw [hq_eq, hgs0, show p1 0 = b from rfl, hb1, hg2_1],
            by rw [hq_eq, hgs1, show p1 1 = cc from rfl, hg2_c],
            by rw [hq_eq, hgs2, show p1 cc = 0 by dsimp [cc]; rw [← hb1]; exact hp1_3, hg2_0]⟩
  · -- `b ∉ {0, 1}`: move `b` to `2` fixing `0, 1`!
    have hb_div : b.val / 2 ≠ 0 := by omega
    let g2 := moveToEven b 1
    have hg2 : IsB4 g2 := hisB4_m b 1
    have hg2_0 : g2 0 = 0 := by
      have hs : b4Swap ⟨b.val / 2, by omega⟩ 1 0 = 0 := by
        change b4SwapFn ⟨b.val / 2, by omega⟩ 1 0 = 0; unfold b4SwapFn
        rw [if_neg (by change 0 ≠ b.val / 2; exact hb_div.symm), if_neg (by decide)]
      change (if b.val % 2 = 1 then b4Flip 1 else Equiv.refl _) (b4Swap ⟨b.val / 2, by omega⟩ 1 0) = 0
      rw [hs]; split <;> rfl
    have hg2_1 : g2 1 = 1 := by
      have hs : b4Swap ⟨b.val / 2, by omega⟩ 1 1 = 1 := by
        change b4SwapFn ⟨b.val / 2, by omega⟩ 1 1 = 1; unfold b4SwapFn
        rw [if_neg (by change 0 ≠ b.val / 2; exact hb_div.symm), if_neg (by decide)]
      change (if b.val % 2 = 1 then b4Flip 1 else Equiv.refl _) (b4Swap ⟨b.val / 2, by omega⟩ 1 1) = 1
      rw [hs]; split <;> rfl
    have hg2_b : g2 b = 2 := hmove_val b 1
    let p2 := (g2.symm.trans p1).trans g2
    have hgs0 : g2.symm 0 = 0 := g2.injective (by rw [g2.apply_symm_apply, hg2_0])
    have hgs2 : g2.symm 2 = b := g2.injective (by rw [g2.apply_symm_apply, hg2_b])
    have hp2_0 : p2 0 = 2 := by dsimp [p2]; rw [hgs0]; exact hg2_b
    have hp2_3 : p2 (p2 2) = 0 := by
      dsimp [p2]; rw [hgs2]; change g2 (p1 (g2.symm (g2 (p1 b)))) = 0
      rw [g2.symm_apply_apply]; change g2 (p1 (p1 (p1 0))) = 0; rw [hp1_3, hg2_0]
    let cc := p2 2
    have hcc0 : cc ≠ 0 := fun h => by
      have : p2 (p2 2) = 2 := by rw [show p2 2 = cc from rfl, h, hp2_0]
      rw [hp2_3] at this; exact absurd this (by decide)
    have hcc2 : cc ≠ 2 := fun h => by
      have := p2.injective (h.trans hp2_0.symm); exact absurd this (by decide)
    by_cases hc1 : cc = 1
    · -- Cycle `(0, 2, 1)`: `b4Flip 0` maps `(0, 2, 1) ↦ (1, 2, 0)` = cycle `(0, 1, 2)`!
      let g3 := b4Flip 0
      refine ⟨(g1.trans g2).trans g3, isB4_trans (isB4_trans hg1 hg2) (isB4_flip 0), Or.inl ?_⟩
      have hq : ∀ x, (((g1.trans g2).trans g3).symm.trans p |>.trans ((g1.trans g2).trans g3)) x = g3 (p2 (g3.symm x)) := fun _ => rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hq, show g3.symm 0 = 1 by decide, show p2 1 = 0 by rw [← hc1]; exact hp2_3, show g3 0 = 1 by decide]
      · rw [hq, show g3.symm 1 = 0 by decide, hp2_0, show g3 2 = 2 by decide]
      · rw [hq, show g3.symm 2 = 2 by decide, show p2 2 = cc from rfl, hc1, show g3 1 = 0 by decide]
    · by_cases hc3 : cc = 3
      · -- Cycle `(0, 2, 3)`: `b4Swap 0 1` maps `(0, 2, 3) ↦ (2, 0, 1)` = cycle `(0, 1, 2)`!
        let g3 := b4Swap 0 1
        refine ⟨(g1.trans g2).trans g3, isB4_trans (isB4_trans hg1 hg2) (isB4_swap 0 1), Or.inl ?_⟩
        have hq : ∀ x, (((g1.trans g2).trans g3).symm.trans p |>.trans ((g1.trans g2).trans g3)) x = g3 (p2 (g3.symm x)) := fun _ => rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [hq, show g3.symm 0 = 2 by decide, show p2 2 = cc from rfl, hc3, show g3 3 = 1 by decide]
        · rw [hq, show g3.symm 1 = 3 by decide, show p2 3 = 0 by rw [← hc3]; exact hp2_3, show g3 0 = 2 by decide]
        · rw [hq, show g3.symm 2 = 0 by decide, hp2_0, show g3 2 = 0 by decide]
      · -- Cycle `(0, 2, c)` with `c ∉ {0, 1, 2, 3}`: move `c` to `4` fixing `{0, 1, 2, 3}`!
        have hc_div2 : cc.val / 2 ≠ 0 ∧ cc.val / 2 ≠ 1 := by
          have h0c : cc.val ≠ 0 := fun h => hcc0 (Fin.ext h)
          have h1c : cc.val ≠ 1 := fun h => hc1 (Fin.ext h)
          have h2c : cc.val ≠ 2 := fun h => hcc2 (Fin.ext h)
          have h3c : cc.val ≠ 3 := fun h => hc3 (Fin.ext h)
          omega
        let g3 := moveToEven cc 2
        have hg3 : IsB4 g3 := hisB4_m cc 2
        have hg3_fix : ∀ x : Fin 8, x.val < 4 → g3 x = x := fun x hx => by
          have h1 : x.val / 2 ≠ cc.val / 2 := by omega
          have h2 : x.val / 2 ≠ 2 := by omega
          have hs : b4Swap ⟨cc.val / 2, by omega⟩ 2 x = x := by
            change (if x.val / 2 = cc.val / 2 then _ else if x.val / 2 = 2 then _ else x) = x
            rw [if_neg h1, if_neg h2]
          change (if cc.val % 2 = 1 then b4Flip 2 else Equiv.refl _) (b4Swap ⟨cc.val / 2, by omega⟩ 2 x) = x
          rw [hs]
          split
          · change (if x.val = 4 then _ else if x.val = 5 then _ else x) = x
            rw [if_neg (by omega), if_neg (by omega)]
          · rfl
        have hg3_c : g3 cc = 4 := hmove_val cc 2
        refine ⟨(g1.trans g2).trans g3, isB4_trans (isB4_trans hg1 hg2) hg3, Or.inr ?_⟩
        have hq : ∀ x, (((g1.trans g2).trans g3).symm.trans p |>.trans ((g1.trans g2).trans g3)) x = g3 (p2 (g3.symm x)) := fun _ => rfl
        have hgs0' : g3.symm 0 = 0 := g3.injective (by rw [g3.apply_symm_apply, hg3_fix 0 (by decide)])
        have hgs2' : g3.symm 2 = 2 := g3.injective (by rw [g3.apply_symm_apply, hg3_fix 2 (by decide)])
        have hgs4' : g3.symm 4 = cc := g3.injective (by rw [g3.apply_symm_apply, hg3_c])
        refine ⟨by rw [hq, hgs0', hp2_0, hg3_fix 2 (by decide)],
                by rw [hq, hgs2', show p2 2 = cc from rfl, hg3_c],
                by rw [hq, hgs4', show p2 cc = 0 from hp2_3, hg3_fix 0 (by decide)]⟩

private lemma exists_der5_of_perm (q : Equiv.Perm (Fin 8)) (hq_nf : ∀ i, q i ≠ i)
    {a b cc : Fin 8} (h1 : q a = b) (h2 : q b = cc) (h3 : q cc = a)
    {rem : List Nat} (hrem_len : rem.length = 5)
    (hrem_nd : rem.Nodup) (hrem_lt : ∀ x ∈ rem, x < 8)
    (hrem_disj : ∀ x ∈ rem, x ≠ a.val ∧ x ≠ b.val ∧ x ≠ cc.val)
    (hrem_cov : ∀ i : Fin 8, i ≠ a → i ≠ b → i ≠ cc → i.val ∈ rem) :
    ∃ d ∈ der5List, ∀ i : Fin 8, (q i).val = (mkRow1List a.val b.val cc.val rem d).getD i.val 9 := by
  let idxOf (x : Nat) : Nat := (rem.idxOf? x).getD 0
  have hmem_rem : ∀ j : Nat, ∀ (hj5 : j < 5), (q ⟨rem.getD j 0, hrem_lt _ (by
      have hj : j < rem.length := by rw [hrem_len]; exact hj5
      simp [List.getD_eq_getElem?_getD, hj])⟩).val ∈ rem := by
    intro j hj
    have hjl : j < rem.length := by omega
    let x : Fin 8 := ⟨rem.getD j 0, hrem_lt _ (by simp [List.getD_eq_getElem?_getD, hjl])⟩
    have hx_in : x.val ∈ rem := by simp [x, List.getD_eq_getElem?_getD, hjl]
    have hxd := hrem_disj x.val hx_in
    exact hrem_cov (q x)
      (fun he => by have := q.injective (he.trans h3.symm); exact hxd.2.2 (congrArg Fin.val this))
      (fun he => by have := q.injective (he.trans h1.symm); exact hxd.1 (congrArg Fin.val this))
      (fun he => by have := q.injective (he.trans h2.symm); exact hxd.2.1 (congrArg Fin.val this))
  let d : List Nat := (List.range 5).map fun j =>
    if hj : j < 5 then
      idxOf (q ⟨rem.getD j 0, hrem_lt _ (by
        have hjl : j < rem.length := by rw [hrem_len]; exact hj
        simp [List.getD_eq_getElem?_getD, hjl])⟩).val
    else 0
  have hd_get : ∀ j : Nat, ∀ (hj : j < 5),
      rem.getD (d.getD j 0) 0 = (q ⟨rem.getD j 0, hrem_lt _ (by
        have hjl : j < rem.length := by rw [hrem_len]; exact hj
        simp [List.getD_eq_getElem?_getD, hjl])⟩).val := by
    intro j hj
    have hjl : j < rem.length := by omega
    have hmem := hmem_rem j hj
    have hd_j : d.getD j 0 = idxOf (q ⟨rem.getD j 0, hrem_lt _ (by simp [List.getD_eq_getElem?_getD, hjl])⟩).val := by
      simp [d, List.getD_eq_getElem?_getD, hj]
    rw [hd_j]
    dsimp [idxOf]
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hval⟩
    have hidx_eq : rem.idxOf? (q ⟨rem.getD j 0, hrem_lt _ (by simp [List.getD_eq_getElem?_getD, hjl])⟩).val = some k := by
      rw [← hval, List.idxOf?_eq_some_iff]
      exact ⟨hk, rfl, fun m hm hme => by
        have := (List.Nodup.getElem_inj_iff hrem_nd).mp hme; omega⟩
    rw [hidx_eq]; simp [List.getD_eq_getElem?_getD, hk, hval]
  have hd_lt5 : ∀ x ∈ d, x < 5 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    have hj5 : j < 5 := List.mem_range.mp hj
    simp only [dif_pos hj5]
    have hmem := hmem_rem j hj5
    dsimp [idxOf]
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hval⟩
    have hjl : j < rem.length := by rw [hrem_len]; exact hj5
    have hidx_eq : rem.idxOf? (q ⟨rem.getD j 0, hrem_lt _ (by simp [List.getD_eq_getElem?_getD, hjl])⟩).val = some k := by
      rw [← hval, List.idxOf?_eq_some_iff]
      exact ⟨hk, rfl, fun m hm hme => by
        have := (List.Nodup.getElem_inj_iff hrem_nd).mp hme; omega⟩
    rw [hidx_eq]; dsimp; omega
  have hd_nd : d.Nodup := by
    have hlen : d.length = 5 := by simp [d]
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hi5 : i < 5 := by omega
    have hj5 : j < 5 := by omega
    have hdi : d.getD i 0 = d[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    have hdj : d.getD j 0 = d[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    have hil : i < rem.length := by rw [hrem_len]; omega
    have hjl : j < rem.length := by rw [hrem_len]; omega
    have hij' : d[i] = d[j] := hij
    have hqv : (q ⟨rem.getD i 0, hrem_lt _ (by simp [List.getD_eq_getElem?_getD, hil])⟩).val =
        (q ⟨rem.getD j 0, hrem_lt _ (by simp [List.getD_eq_getElem?_getD, hjl])⟩).val := by
      rw [← hd_get i hi5, ← hd_get j hj5, hdi, hdj, hij']
    have hfin := q.injective (Fin.ext hqv)
    have hrem_eq : rem[i]'(by omega) = rem[j]'(by omega) := by
      have := congrArg Fin.val hfin; dsimp at this
      simpa [List.getD_eq_getElem?_getD, show i < rem.length by omega, show j < rem.length by omega] using this
    exact Fin.ext ((List.Nodup.getElem_inj_iff hrem_nd).mp hrem_eq)
  have hd_perm : d.Perm [0, 1, 2, 3, 4] := by
    apply (List.perm_iff_count).mpr
    intro x
    by_cases hx5 : x < 5
    · have hcx_r : [0, 1, 2, 3, 4].count x = 1 := by interval_cases x <;> decide
      have hx_in : x ∈ d := by
        have hsub : d.toFinset ⊆ (Finset.range 5) := fun y hy => Finset.mem_range.mpr (hd_lt5 y (List.mem_toFinset.mp hy))
        have heq : d.toFinset = Finset.range 5 := Finset.eq_of_subset_of_card_le hsub (by
          rw [List.toFinset_card_of_nodup hd_nd, Finset.card_range]; simp [d])
        exact List.mem_toFinset.mp (heq ▸ Finset.mem_range.mpr hx5)
      rw [hcx_r, List.count_eq_one_of_mem hd_nd hx_in]
    · have hcx_r : [0, 1, 2, 3, 4].count x = 0 := List.count_eq_zero.mpr (by intro h; simp at h; omega)
      have hcx_l : d.count x = 0 := List.count_eq_zero.mpr (fun h => hx5 (hd_lt5 x h))
      rw [hcx_r, hcx_l]
  have hd_nf : ∀ j : Nat, j < 5 → d.getD j 0 ≠ j := by
    intro j hj heq
    have h1' := hd_get j hj
    rw [heq] at h1'
    have hjl : j < rem.length := by rw [hrem_len]; exact hj
    exact hq_nf ⟨rem.getD j 0, hrem_lt _ (by simp [List.getD_eq_getElem?_getD, hjl])⟩ (Fin.ext h1'.symm)
  have hd_in_der : d ∈ der5List := by
    have hlen_d : d.length = 5 := by simp [d]
    have hget_lt : ∀ i : Nat, (hi : i < 5) → d[i]'(by omega) < 5 := fun i hi =>
      hd_lt5 (d[i]'(by omega)) (List.getElem_mem _)
    have hnd_p : ∀ i j : Nat, (hi : i < 5) → (hj : j < 5) → i ≠ j → d[i]'(by omega) ≠ d[j]'(by omega) := by
      intro i j hi hj hne heq
      have := (List.Nodup.getElem_inj_iff hd_nd).mp heq
      exact hne this
    have hnf_p : ∀ i : Nat, (hi : i < 5) → d[i]'(by omega) ≠ i := by
      intro i hi heq
      apply hd_nf i hi
      have hlen_i : i < d.length := by omega
      simpa [List.getD_eq_getElem?_getD, hlen_i] using heq
    have hd_eq_5 : d = [d[0]'(by omega), d[1]'(by omega), d[2]'(by omega), d[3]'(by omega), d[4]'(by omega)] := by
      apply List.ext_getElem
      · simp [hlen_d]
      · intro i hi _; have hi5 : i < 5 := by omega
        interval_cases i <;> rfl
    have h1 := List.all_eq_true.mp der5_all_listed (d[0]'(by omega)) (List.mem_range.mpr (hget_lt 0 (by omega)))
    have h2 := List.all_eq_true.mp h1 (d[1]'(by omega)) (List.mem_range.mpr (hget_lt 1 (by omega)))
    have h3 := List.all_eq_true.mp h2 (d[2]'(by omega)) (List.mem_range.mpr (hget_lt 2 (by omega)))
    have h4 := List.all_eq_true.mp h3 (d[3]'(by omega)) (List.mem_range.mpr (hget_lt 3 (by omega)))
    have h5 := List.all_eq_true.mp h4 (d[4]'(by omega)) (List.mem_range.mpr (hget_lt 4 (by omega)))
    have hcond : (d[1]'(by omega) != d[0]'(by omega) && d[2]'(by omega) != d[0]'(by omega) &&
        d[2]'(by omega) != d[1]'(by omega) && d[3]'(by omega) != d[0]'(by omega) &&
        d[3]'(by omega) != d[1]'(by omega) && d[3]'(by omega) != d[2]'(by omega) &&
        d[4]'(by omega) != d[0]'(by omega) && d[4]'(by omega) != d[1]'(by omega) &&
        d[4]'(by omega) != d[2]'(by omega) && d[4]'(by omega) != d[3]'(by omega) &&
        d[0]'(by omega) != 0 && d[1]'(by omega) != 1 && d[2]'(by omega) != 2 &&
        d[3]'(by omega) != 3 && d[4]'(by omega) != 4) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
        hnd_p 1 0 (by omega) (by omega) (by omega),
        hnd_p 2 0 (by omega) (by omega) (by omega)⟩,
        hnd_p 2 1 (by omega) (by omega) (by omega)⟩,
        hnd_p 3 0 (by omega) (by omega) (by omega)⟩,
        hnd_p 3 1 (by omega) (by omega) (by omega)⟩,
        hnd_p 3 2 (by omega) (by omega) (by omega)⟩,
        hnd_p 4 0 (by omega) (by omega) (by omega)⟩,
        hnd_p 4 1 (by omega) (by omega) (by omega)⟩,
        hnd_p 4 2 (by omega) (by omega) (by omega)⟩,
        hnd_p 4 3 (by omega) (by omega) (by omega)⟩,
        hnf_p 0 (by omega)⟩,
        hnf_p 1 (by omega)⟩,
        hnf_p 2 (by omega)⟩,
        hnf_p 3 (by omega)⟩,
        hnf_p 4 (by omega)⟩
    dsimp only at h5
    rw [hcond] at h5
    simp only [Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at h5
    rwa [hd_eq_5]
  refine ⟨d, hd_in_der, fun i => ?_⟩
  simp only [mkRow1List, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
    Option.map_some, Option.getD_some]
  by_cases ha_i : i = a
  · rw [ha_i]; simp only [beq_self_eq_true, ↓reduceIte]; exact congrArg Fin.val h1
  · have hia : (i.val == a.val) = false := beq_false_of_ne (fun h => ha_i (Fin.ext h))
    simp only [hia, Bool.false_eq_true, ↓reduceIte]
    by_cases hb_i : i = b
    · rw [hb_i]; simp only [beq_self_eq_true, ↓reduceIte]; exact congrArg Fin.val h2
    · have hib : (i.val == b.val) = false := beq_false_of_ne (fun h => hb_i (Fin.ext h))
      simp only [hib, Bool.false_eq_true, ↓reduceIte]
      by_cases hc_i : i = cc
      · rw [hc_i]; simp only [beq_self_eq_true, ↓reduceIte]; exact congrArg Fin.val h3
      · have hic : (i.val == cc.val) = false := beq_false_of_ne (fun h => hc_i (Fin.ext h))
        simp only [hic, Bool.false_eq_true, ↓reduceIte]
        have hi_rem := hrem_cov i ha_i hb_i hc_i
        rcases List.mem_iff_getElem.mp hi_rem with ⟨j, hj, hval⟩
        have hidx_eq : rem.idxOf? i.val = some j := by
          rw [← hval, List.idxOf?_eq_some_iff]
          exact ⟨hj, rfl, fun m hm hme => by
            have := (List.Nodup.getElem_inj_iff hrem_nd).mp hme; omega⟩
        rw [hidx_eq]; dsimp
        have hg := hd_get j (by omega)
        have hie : (⟨rem.getD j 0, hrem_lt _ (by simp [List.getD_eq_getElem?_getD, hj])⟩ : Fin 8) = i :=
          Fin.ext (by simp [List.getD_eq_getElem?_getD, hj, hval])
        rw [hie] at hg; exact hg.symm

private lemma rep1List_len : rep1List.all (fun r => r.length == 8) = true := Eq.refl true
private lemma rep1List_pos : rep1List.all (fun r => r.all (fun x => 1 ≤ x)) = true := Eq.refl true

private lemma initBoardOk_by_idx {ri : Nat} (hri : ri < 14) :
    initBoardOk (repBoardList.getD ri (0, 0)).1 (repBoardList.getD ri (0, 0)).2 (rep1List.getD ri []) = true := by
  have hlen_b : repBoardList.length = 14 := rfl
  have hlen_r : rep1List.length = 14 := rfl
  have hri_b : ri < repBoardList.length := by rw [hlen_b]; exact hri
  have hri_r : ri < rep1List.length := by rw [hlen_r]; exact hri
  have hzip_len : (List.zip repBoardList rep1List).length = 14 := by
    rw [List.length_zip, hlen_b, hlen_r]; rfl
  have hmem : (repBoardList.getD ri (0, 0), rep1List.getD ri []) ∈ List.zip repBoardList rep1List := by
    refine List.mem_iff_getElem.mpr ⟨ri, by rw [hzip_len]; exact hri, ?_⟩
    rw [List.getElem_zip]
    have hb_eq : repBoardList.getD ri (0, 0) = repBoardList[ri]'hri_b := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri_b]; rfl
    have hr_eq : rep1List.getD ri [] = rep1List[ri]'hri_r := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri_r]; rfl
    rw [hb_eq, hr_eq]
  exact List.all_eq_true.mp all_initBoardOk _ hmem

/-- **Exact `K_{2,4}` (`m = 9, t = 1`) Theorem — ZERO Exceptions!**
Every balanced `9`-edge-coloring (`1`-factorization) of `K_{10}` contains a rainbow `K_{2,4}`.
(Sharpness: `polygon_F32_1_exact_9_bad` attains the minimum `9` non-rainbow pairs.) -/
theorem hasRainbow_K24_m9_t1 (c : BalancedColoring 10 9 1) : HasRainbow c (graphK2r 4) := by
  classical
  by_contra hno
  -- Step 1: Normalize `(0, 1)` to color `0`.
  let πc0 : Equiv.Perm (Fin 9) := Equiv.swap (c.color 0 1) 0
  let c1 := relabelColoring c (Equiv.refl _) πc0
  have hno1 : ¬ HasRainbow c1 (graphK2r 4) := fun h => hno (hasRainbow_of_relabel _ _ h)
  have hc1_01 : c1.color 0 1 = 0 := by
    dsimp [c1, relabelColoring, πc0]; simp
  -- Step 2: Build `πv` fixing `0, 1` so color `0` edges form `M_0 = {(0,1),(2,3),(4,5),(6,7),(8,9)}`.
  have hex_mate : ∀ u : Fin 10, ∃ v : Fin 10, v ≠ u ∧ c1.color u v = 0 := fun u => by
    rcases Finset.card_pos.mp (by rw [c1.card_colorNeighbors u 0]; decide) with ⟨v, hv⟩
    exact ⟨v, BalancedColoring.mem_colorNeighbors.mp hv⟩
  choose mate hmate_ne hmate_col using hex_mate
  have hmate_inj : ∀ u v1 v2 : Fin 10, v1 ≠ u → c1.color u v1 = 0 → v2 ≠ u → c1.color u v2 = 0 → v1 = v2 :=
    fun u v1 v2 h1 hc1 h2 hc2 =>
      Finset.card_le_one.mp (le_of_eq (c1.card_colorNeighbors u 0))
        v1 (BalancedColoring.mem_colorNeighbors.mpr ⟨h1, hc1⟩)
        v2 (BalancedColoring.mem_colorNeighbors.mpr ⟨h2, hc2⟩)
  have hmate_invol : ∀ u : Fin 10, mate (mate u) = u := fun u =>
    hmate_inj (mate u) (mate (mate u)) u (hmate_ne _) (hmate_col _) (hmate_ne u).symm
      ((c1.symm _ _).trans (hmate_col u))
  have hmate0 : mate 0 = 1 := hmate_inj 0 (mate 0) 1 (hmate_ne 0) (hmate_col 0) (by decide) hc1_01
  have hmate1 : mate 1 = 0 := hmate0 ▸ hmate_invol 0
  let R : Finset (Fin 10) := Finset.univ \ {0, 1}
  have hR_mate : ∀ x ∈ R, mate x ∈ R := fun x hx => by
    have h0 : x ≠ 0 := by intro h; subst h; simp [R] at hx
    have h1 : x ≠ 1 := by intro h; subst h; simp [R] at hx
    simp only [R, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    exact ⟨fun hm => h1 (by rw [← hmate0, ← hm, hmate_invol]),
           fun hm => h0 (by rw [← hmate1, ← hm, hmate_invol])⟩
  have pickPair : ∀ S : Finset (Fin 10), S.Nonempty → (∀ x ∈ S, mate x ∈ S) →
      ∃ x y : Fin 10, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ mate x = y ∧
        ∀ z ∈ S \ {x, y}, mate z ∈ S \ {x, y} := fun S hne hcl => by
    rcases hne with ⟨x, hx⟩
    refine ⟨x, mate x, hx, hcl x hx, (hmate_ne x).symm, rfl, fun z hz => ?_⟩
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hz ⊢
    exact ⟨hcl z hz.1,
      fun h => hz.2.2 (by
        have h1 : mate (mate z) = mate x := congrArg mate h
        rw [hmate_invol z] at h1; exact h1),
      fun h => hz.2.1 (by
        have h1 : mate (mate z) = mate (mate x) := congrArg mate h
        rw [hmate_invol z, hmate_invol x] at h1; exact h1)⟩
  have hR_card : R.card = 8 := by decide
  rcases pickPair R (Finset.card_pos.mp (by omega)) hR_mate with ⟨x2, x3, hx2, hx3, hne23, hm23, hcl1⟩
  have hR1_card : (R \ {x2, x3}).card = 6 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption),
        Finset.card_pair hne23, hR_card]
  rcases pickPair (R \ {x2, x3}) (Finset.card_pos.mp (by omega)) hcl1 with ⟨x4, x5, hx4, hx5, hne45, hm45, hcl2⟩
  have hR2_card : ((R \ {x2, x3}) \ {x4, x5}).card = 4 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption),
        Finset.card_pair hne45, hR1_card]
  rcases pickPair ((R \ {x2, x3}) \ {x4, x5}) (Finset.card_pos.mp (by omega)) hcl2 with ⟨x6, x7, hx6, hx7, hne67, hm67, hcl3⟩
  have hR3_card : (((R \ {x2, x3}) \ {x4, x5}) \ {x6, x7}).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption),
        Finset.card_pair hne67, hR2_card]
  rcases pickPair (((R \ {x2, x3}) \ {x4, x5}) \ {x6, x7}) (Finset.card_pos.mp (by omega)) hcl3 with ⟨x8, x9, hx8, hx9, hne89, hm89, _⟩
  let vf : Fin 10 → Fin 10
    | 0 => 0 | 1 => 1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7 | 8 => x8 | 9 => x9
  have hvf_img : Finset.univ.image vf = Finset.univ := by
    have hnd : Function.Injective vf := by
      simp only [R, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9
      have h2 : x2 ≠ 0 ∧ x2 ≠ 1 := hx2
      have h3 : x3 ≠ 0 ∧ x3 ≠ 1 := hx3
      have h4 : (x4 ≠ 0 ∧ x4 ≠ 1) ∧ x4 ≠ x2 ∧ x4 ≠ x3 := hx4
      have h5 : (x5 ≠ 0 ∧ x5 ≠ 1) ∧ x5 ≠ x2 ∧ x5 ≠ x3 := hx5
      have h6 : ((x6 ≠ 0 ∧ x6 ≠ 1) ∧ x6 ≠ x2 ∧ x6 ≠ x3) ∧ x6 ≠ x4 ∧ x6 ≠ x5 := hx6
      have h7 : ((x7 ≠ 0 ∧ x7 ≠ 1) ∧ x7 ≠ x2 ∧ x7 ≠ x3) ∧ x7 ≠ x4 ∧ x7 ≠ x5 := hx7
      have h8 : (((x8 ≠ 0 ∧ x8 ≠ 1) ∧ x8 ≠ x2 ∧ x8 ≠ x3) ∧ x8 ≠ x4 ∧ x8 ≠ x5) ∧ x8 ≠ x6 ∧ x8 ≠ x7 := hx8
      have h9 : (((x9 ≠ 0 ∧ x9 ≠ 1) ∧ x9 ≠ x2 ∧ x9 ≠ x3) ∧ x9 ≠ x4 ∧ x9 ≠ x5) ∧ x9 ≠ x6 ∧ x9 ≠ x7 := hx9
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [vf] at hij
      all_goals first
        | rfl
        | exact absurd hij (by decide)
        | exact absurd hij h2.1 | exact absurd hij.symm h2.1
        | exact absurd hij h2.2 | exact absurd hij.symm h2.2
        | exact absurd hij h3.1 | exact absurd hij.symm h3.1
        | exact absurd hij h3.2 | exact absurd hij.symm h3.2
        | exact absurd hij hne23 | exact absurd hij.symm hne23
        | exact absurd hij h4.1.1 | exact absurd hij.symm h4.1.1
        | exact absurd hij h4.1.2 | exact absurd hij.symm h4.1.2
        | exact absurd hij h4.2.1 | exact absurd hij.symm h4.2.1
        | exact absurd hij h4.2.2 | exact absurd hij.symm h4.2.2
        | exact absurd hij h5.1.1 | exact absurd hij.symm h5.1.1
        | exact absurd hij h5.1.2 | exact absurd hij.symm h5.1.2
        | exact absurd hij h5.2.1 | exact absurd hij.symm h5.2.1
        | exact absurd hij h5.2.2 | exact absurd hij.symm h5.2.2
        | exact absurd hij hne45 | exact absurd hij.symm hne45
        | exact absurd hij h6.1.1.1 | exact absurd hij.symm h6.1.1.1
        | exact absurd hij h6.1.1.2 | exact absurd hij.symm h6.1.1.2
        | exact absurd hij h6.1.2.1 | exact absurd hij.symm h6.1.2.1
        | exact absurd hij h6.1.2.2 | exact absurd hij.symm h6.1.2.2
        | exact absurd hij h6.2.1 | exact absurd hij.symm h6.2.1
        | exact absurd hij h6.2.2 | exact absurd hij.symm h6.2.2
        | exact absurd hij h7.1.1.1 | exact absurd hij.symm h7.1.1.1
        | exact absurd hij h7.1.1.2 | exact absurd hij.symm h7.1.1.2
        | exact absurd hij h7.1.2.1 | exact absurd hij.symm h7.1.2.1
        | exact absurd hij h7.1.2.2 | exact absurd hij.symm h7.1.2.2
        | exact absurd hij h7.2.1 | exact absurd hij.symm h7.2.1
        | exact absurd hij h7.2.2 | exact absurd hij.symm h7.2.2
        | exact absurd hij hne67 | exact absurd hij.symm hne67
        | exact absurd hij h8.1.1.1.1 | exact absurd hij.symm h8.1.1.1.1
        | exact absurd hij h8.1.1.1.2 | exact absurd hij.symm h8.1.1.1.2
        | exact absurd hij h8.1.1.2.1 | exact absurd hij.symm h8.1.1.2.1
        | exact absurd hij h8.1.1.2.2 | exact absurd hij.symm h8.1.1.2.2
        | exact absurd hij h8.1.2.1 | exact absurd hij.symm h8.1.2.1
        | exact absurd hij h8.1.2.2 | exact absurd hij.symm h8.1.2.2
        | exact absurd hij h8.2.1 | exact absurd hij.symm h8.2.1
        | exact absurd hij h8.2.2 | exact absurd hij.symm h8.2.2
        | exact absurd hij h9.1.1.1.1 | exact absurd hij.symm h9.1.1.1.1
        | exact absurd hij h9.1.1.1.2 | exact absurd hij.symm h9.1.1.1.2
        | exact absurd hij h9.1.1.2.1 | exact absurd hij.symm h9.1.1.2.1
        | exact absurd hij h9.1.1.2.2 | exact absurd hij.symm h9.1.1.2.2
        | exact absurd hij h9.1.2.1 | exact absurd hij.symm h9.1.2.1
        | exact absurd hij h9.1.2.2 | exact absurd hij.symm h9.1.2.2
        | exact absurd hij h9.2.1 | exact absurd hij.symm h9.2.1
        | exact absurd hij h9.2.2 | exact absurd hij.symm h9.2.2
        | exact absurd hij hne89 | exact absurd hij.symm hne89
    exact Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injective _ hnd]; simp)
  have hvf_inj : Function.Injective vf := by
    have hcard : (Finset.univ.image vf).card = (Finset.univ : Finset (Fin 10)).card := by rw [hvf_img]
    have hci := Finset.card_image_iff.mp hcard
    exact fun x y h => hci (mem_univ x) (mem_univ y) h
  let πv : Equiv.Perm (Fin 10) := (Equiv.ofBijective vf (Finite.injective_iff_bijective.mp hvf_inj)).symm
  let c2 := relabelColoring c1 πv (Equiv.refl _)
  have hno2 : ¬ HasRainbow c2 (graphK2r 4) := fun h => hno1 (hasRainbow_of_relabel _ _ h)
  have hc2_01 : c2.color 0 1 = 0 := by
    dsimp [c2, relabelColoring, πv]; exact hc1_01
  have hc2_M0 : ∀ k : Fin 4, c2.color ⟨2 * k.val + 2, by omega⟩ ⟨2 * k.val + 3, by omega⟩ = 0 := by
    intro k; dsimp [c2, relabelColoring, πv]
    fin_cases k
    · change c1.color x2 x3 = 0; rw [← hm23]; exact hmate_col x2
    · change c1.color x4 x5 = 0; rw [← hm45]; exact hmate_col x4
    · change c1.color x6 x7 = 0; rw [← hm67]; exact hmate_col x6
    · change c1.color x8 x9 = 0; rw [← hm89]; exact hmate_col x8
  -- Step 3: Normalize vertex 0 colors via `πc2` fixing `0`.
  let cf0 : Fin 9 → Fin 9 := fun i => c2.color 0 ⟨i.val + 1, by omega⟩
  have hcf0_inj : Function.Injective cf0 := fun i j hij => by
    have h := Finset.card_le_one.mp (le_of_eq (c2.card_colorNeighbors 0 (cf0 j)))
      ⟨i.val + 1, by omega⟩ (BalancedColoring.mem_colorNeighbors.mpr ⟨fun he => by have := congrArg Fin.val he; dsimp at this; omega, hij⟩)
      ⟨j.val + 1, by omega⟩ (BalancedColoring.mem_colorNeighbors.mpr ⟨fun he => by have := congrArg Fin.val he; dsimp at this; omega, rfl⟩)
    have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
  let πc2 : Equiv.Perm (Fin 9) := (Equiv.ofBijective cf0 (Finite.injective_iff_bijective.mp hcf0_inj)).symm
  let c3 := relabelColoring c2 (Equiv.refl _) πc2
  have hno3 : ¬ HasRainbow c3 (graphK2r 4) := fun h => hno2 (hasRainbow_of_relabel _ _ h)
  have hπc2_0 : πc2 0 = 0 := by
    apply (Equiv.ofBijective cf0 (Finite.injective_iff_bijective.mp hcf0_inj)).injective
    rw [Equiv.apply_symm_apply]; exact hc2_01.symm
  have hc3_row0 : ∀ i : Fin 9, c3.color 0 ⟨i.val + 1, by omega⟩ = i := fun i => by
    dsimp [c3, relabelColoring, πc2]
    exact (Equiv.ofBijective cf0 (Finite.injective_iff_bijective.mp hcf0_inj)).symm_apply_apply i
  have hc3_M0 : ∀ k : Fin 4, c3.color ⟨2 * k.val + 2, by omega⟩ ⟨2 * k.val + 3, by omega⟩ = 0 := fun k => by
    dsimp [c3, relabelColoring]; rw [hc2_M0 k, hπc2_0]
  -- Step 4: Extract derangement `p : Equiv.Perm (Fin 8)` from row 1 of `c3`, prove it has a 3-cycle!
  have hr1_ne0 : ∀ i : Fin 8, c3.color 1 ⟨i.val + 2, by omega⟩ ≠ 0 := fun i h => by
    have := Finset.card_le_one.mp (le_of_eq (c3.card_colorNeighbors 1 0))
      ⟨i.val + 2, by omega⟩ (BalancedColoring.mem_colorNeighbors.mpr ⟨fun he => by have := congrArg Fin.val he; dsimp at this; omega, h⟩)
      0 (BalancedColoring.mem_colorNeighbors.mpr ⟨by decide, (c3.symm 1 0).trans (hc3_row0 0)⟩)
    have := congrArg Fin.val this; dsimp at this; omega
  let pf : Fin 8 → Fin 8 := fun i => ⟨(c3.color 1 ⟨i.val + 2, by omega⟩).val - 1, by
    have hlt := (c3.color 1 ⟨i.val + 2, by omega⟩).isLt
    have hne : (c3.color 1 ⟨i.val + 2, by omega⟩).val ≠ 0 := fun h => hr1_ne0 i (Fin.ext h)
    omega⟩
  have hpf_col : ∀ i : Fin 8, c3.color 1 ⟨i.val + 2, by omega⟩ = ⟨(pf i).val + 1, by omega⟩ := fun i => by
    have hne : (c3.color 1 ⟨i.val + 2, by omega⟩).val ≠ 0 := fun h => hr1_ne0 i (Fin.ext h)
    apply Fin.ext; dsimp [pf]; omega
  have hpf_inj : Function.Injective pf := fun i j hij => by
    have hcol : c3.color 1 ⟨i.val + 2, by omega⟩ = c3.color 1 ⟨j.val + 2, by omega⟩ := by
      rw [hpf_col i, hpf_col j]
      exact Fin.ext (by change (pf i).val + 1 = (pf j).val + 1; rw [hij])
    have := Finset.card_le_one.mp (le_of_eq (c3.card_colorNeighbors 1 (c3.color 1 ⟨j.val + 2, by omega⟩)))
      ⟨i.val + 2, by omega⟩ (BalancedColoring.mem_colorNeighbors.mpr ⟨fun he => by have := congrArg Fin.val he; dsimp at this; omega, hcol⟩)
      ⟨j.val + 2, by omega⟩ (BalancedColoring.mem_colorNeighbors.mpr ⟨fun he => by have := congrArg Fin.val he; dsimp at this; omega, rfl⟩)
    have := congrArg Fin.val this; dsimp at this; exact Fin.ext (by omega)
  let p : Equiv.Perm (Fin 8) := Equiv.ofBijective pf (Finite.injective_iff_bijective.mp hpf_inj)
  have hp_nf : ∀ i : Fin 8, p i ≠ i := fun i hi => by
    have hc1 : c3.color ⟨i.val + 2, by omega⟩ 1 = ⟨i.val + 1, by omega⟩ := by
      rw [c3.symm, hpf_col i]
      exact Fin.ext (by have hv : (pf i).val = i.val := congrArg Fin.val hi; change (pf i).val + 1 = i.val + 1; rw [hv])
    have hc0 : c3.color ⟨i.val + 2, by omega⟩ 0 = ⟨i.val + 1, by omega⟩ := by
      rw [c3.symm]; exact hc3_row0 ⟨i.val + 1, by omega⟩
    have := Finset.card_le_one.mp (le_of_eq (c3.card_colorNeighbors ⟨i.val + 2, by omega⟩ ⟨i.val + 1, by omega⟩))
      1 (BalancedColoring.mem_colorNeighbors.mpr ⟨fun he => by have := congrArg Fin.val he; dsimp at this; omega, hc1⟩)
      0 (BalancedColoring.mem_colorNeighbors.mpr ⟨fun he => by have := congrArg Fin.val he; dsimp at this; omega, hc0⟩)
    exact absurd this (by decide)
  -- Extract a 3-cycle of `p` from `has_match4_of_no_c3_on_K10` on `(0, 1)`!
  have hex_3cyc : ∃ a : Fin 8, p (p (p a)) = a := by
    by_contra hno3cyc
    push Not at hno3cyc
    apply hno3
    refine has_match4_of_no_c3_on_K10 c3 (u := 0) (v := 1) (by decide) ?_
    intro x y z hxy hyz hxz
    by_contra hall; push Not at hall
    have hedge_p : ∀ a b : Fin 9, a ≠ b →
        (∃ w : Fin 10, w ≠ 0 ∧ w ≠ 1 ∧ ((c3.color 0 w = a ∧ c3.color 1 w = b) ∨ (c3.color 0 w = b ∧ c3.color 1 w = a))) →
        a.val ≠ 0 ∧ b.val ≠ 0 ∧ (p ⟨a.val - 1, by omega⟩ = ⟨b.val - 1, by omega⟩ ∨ p ⟨b.val - 1, by omega⟩ = ⟨a.val - 1, by omega⟩) := by
      intro a b _ ⟨w, hw0, hw1, hor⟩
      have hw2 : 2 ≤ w.val := by have := w.isLt; have h0 : w.val ≠ 0 := fun h => hw0 (Fin.ext h); have h1 : w.val ≠ 1 := fun h => hw1 (Fin.ext h); omega
      let i : Fin 8 := ⟨w.val - 2, by omega⟩
      have hwf : w = ⟨i.val + 2, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have hc0_w : c3.color 0 w = ⟨i.val + 1, by omega⟩ := (congrArg (c3.color 0) hwf).trans (hc3_row0 ⟨i.val + 1, by omega⟩)
      have hc1_w : c3.color 1 w = ⟨(p i).val + 1, by omega⟩ := (congrArg (c3.color 1) hwf).trans (hpf_col i)
      rcases hor with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rw [hc0_w] at ha; rw [hc1_w] at hb
        have hav : a.val = i.val + 1 := (congrArg Fin.val ha).symm
        have hbv : b.val = (p i).val + 1 := (congrArg Fin.val hb).symm
        exact ⟨by omega, by omega, Or.inl (by
          rw [show (⟨a.val - 1, by omega⟩ : Fin 8) = i from Fin.ext (by dsimp; omega)]
          exact Fin.ext (by dsimp; omega))⟩
      · rw [hc0_w] at hb; rw [hc1_w] at ha
        have hbv : b.val = i.val + 1 := (congrArg Fin.val hb).symm
        have hav : a.val = (p i).val + 1 := (congrArg Fin.val ha).symm
        exact ⟨by omega, by omega, Or.inr (by
          rw [show (⟨b.val - 1, by omega⟩ : Fin 8) = i from Fin.ext (by dsimp; omega)]
          exact Fin.ext (by dsimp; omega))⟩
    rcases hedge_p x y hxy hall.1 with ⟨hx0, hy0, h1⟩
    rcases hedge_p y z hyz hall.2.1 with ⟨_, hz0, h2⟩
    rcases hedge_p x z hxz hall.2.2 with ⟨_, _, h3⟩
    let X : Fin 8 := ⟨x.val - 1, by omega⟩
    let Y : Fin 8 := ⟨y.val - 1, by omega⟩
    let Z : Fin 8 := ⟨z.val - 1, by omega⟩
    have hXY : X ≠ Y := fun h => hxy (Fin.ext (by have := congrArg Fin.val h; dsimp [X, Y] at this; omega))
    have hYZ : Y ≠ Z := fun h => hyz (Fin.ext (by have := congrArg Fin.val h; dsimp [Y, Z] at this; omega))
    have hXZ : X ≠ Z := fun h => hxz (Fin.ext (by have := congrArg Fin.val h; dsimp [X, Z] at this; omega))
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · exact hYZ (h1.symm.trans h3)
    · exact hno3cyc X (by rw [h1, h2, h3])
    · exact hXZ (p.injective (h1.trans h2.symm))
    · exact hXY (h3.symm.trans h2)
    · exact hXZ (h1.symm.trans h2)
    · exact hXZ (h1.symm.trans h2)
    · exact hno3cyc Z (by rw [h2, h1, h3])
    · exact hXY (by rw [show X = p Z from h3.symm, show Y = p Z from h2.symm])
  rcases hex_3cyc with ⟨a3, ha3⟩
  -- Step 5: Conjugate 3-cycle of `p` to `(0, 1, 2)` or `(0, 2, 4)`.
  rcases exists_b4_norm_3cycle p (hp_nf a3) ha3 with ⟨g1, hg1, hnorm⟩
  let c4 := relabelB4 c3 g1
  have hno4 : ¬ HasRainbow c4 (graphK2r 4) := fun h => hno3 (hasRainbow_of_relabel _ _ h)
  let q := (g1.symm.trans p).trans g1
  rcases relabelB4_preserves c3 hg1 p hc3_row0 hc3_M0 hpf_col with ⟨hc4_row0, hc4_M0, hc4_row1⟩
  have hq_nf : ∀ i : Fin 8, q i ≠ i := fun i h => hp_nf (g1.symm i) (g1.injective (by simpa [q] using h))
  -- Step 6: Map `q` via `der5_hits_rep_012` / `der5_hits_rep_024` into one of the 14 canonical reps!
  have hex_rep : ∃ (g2 : Equiv.Perm (Fin 8)) (ri : Nat), IsB4 g2 ∧ ri < 14 ∧
      ∀ i : Fin 8, (g2 (q (g2.symm i))).val = (rep0List.getD ri []).getD i.val 9 := by
    rcases hnorm with ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq2, hq4⟩
    · rcases exists_der5_of_perm q hq_nf hq0 hq1 hq2 (rem := [3, 4, 5, 6, 7])
        (by decide) (by decide) (by decide) (by decide)
        (by intro i h0 h1 h2; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact absurd rfl h2 | decide) with ⟨d, hd, hqd⟩
      rcases List.mem_iff_getElem.mp hd with ⟨idx, hidx, hd_eq⟩
      have hzip := List.all_eq_true.mp der5_hits_rep_012
        (d, (wit012Bi.getD idx 0, wit012Rep.getD idx 0))
        (by
          have hlen1 : der5List.length = 44 := by decide
          have hlen2 : wit012Bi.length = 44 := by decide
          have hlen3 : wit012Rep.length = 44 := by decide
          refine List.mem_iff_getElem.mpr ⟨idx, by simp [hlen1, hlen2, hlen3]; omega, ?_⟩
          simp [List.getD_eq_getElem?_getD, show idx < wit012Bi.length by omega,
            show idx < wit012Rep.length by omega, hd_eq])
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hzip
      rcases hzip with ⟨⟨hb4L, hri⟩, hconj⟩
      rcases isB4_of_list hb4L with ⟨g2, hg2, hg2_eq⟩
      refine ⟨g2, wit012Rep.getD idx 0, hg2, hri, fun i => ?_⟩
      have hck := List.all_eq_true.mp hconj (g2.symm i).val (List.mem_range.mpr (g2.symm i).isLt)
      simp only [beq_iff_eq] at hck
      have hlhs : (g2 (q (g2.symm i))).val = (b4PermList (wit012Bi.getD idx 0)).getD (q (g2.symm i)).val 9 := hg2_eq _
      have hrhs : (b4PermList (wit012Bi.getD idx 0)).getD (g2.symm i).val 9 = i.val := by
        rw [← hg2_eq (g2.symm i), g2.apply_symm_apply]
      rw [show (0 : Fin 8).val = 0 from rfl, show (1 : Fin 8).val = 1 from rfl,
          show (2 : Fin 8).val = 2 from rfl] at hqd
      rw [hlhs, hqd (g2.symm i), hck, hrhs]
    · rcases exists_der5_of_perm q hq_nf hq0 hq2 hq4 (rem := [1, 3, 5, 6, 7])
        (by decide) (by decide) (by decide) (by decide)
        (by intro i h0 h2 h4; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h2 | exact absurd rfl h4 | decide) with ⟨d, hd, hqd⟩
      rcases List.mem_iff_getElem.mp hd with ⟨idx, hidx, hd_eq⟩
      have hzip := List.all_eq_true.mp der5_hits_rep_024
        (d, (wit024Bi.getD idx 0, wit024Rep.getD idx 0))
        (by
          have hlen1 : der5List.length = 44 := by decide
          have hlen2 : wit024Bi.length = 44 := by decide
          have hlen3 : wit024Rep.length = 44 := by decide
          refine List.mem_iff_getElem.mpr ⟨idx, by simp [hlen1, hlen2, hlen3]; omega, ?_⟩
          simp [List.getD_eq_getElem?_getD, show idx < wit024Bi.length by omega,
            show idx < wit024Rep.length by omega, hd_eq])
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hzip
      rcases hzip with ⟨⟨hb4L, hri⟩, hconj⟩
      rcases isB4_of_list hb4L with ⟨g2, hg2, hg2_eq⟩
      refine ⟨g2, wit024Rep.getD idx 0, hg2, hri, fun i => ?_⟩
      have hck := List.all_eq_true.mp hconj (g2.symm i).val (List.mem_range.mpr (g2.symm i).isLt)
      simp only [beq_iff_eq] at hck
      have hlhs : (g2 (q (g2.symm i))).val = (b4PermList (wit024Bi.getD idx 0)).getD (q (g2.symm i)).val 9 := hg2_eq _
      have hrhs : (b4PermList (wit024Bi.getD idx 0)).getD (g2.symm i).val 9 = i.val := by
        rw [← hg2_eq (g2.symm i), g2.apply_symm_apply]
      rw [show (0 : Fin 8).val = 0 from rfl, show (2 : Fin 8).val = 2 from rfl,
          show (4 : Fin 8).val = 4 from rfl] at hqd
      rw [hlhs, hqd (g2.symm i), hck, hrhs]
  rcases hex_rep with ⟨g2, ri, hg2, hri, hrep_eq⟩
  -- Step 7: Apply `relabelB4`, `initBoardOk_sound`, `k10Dfs_sound`, and `rep_unsat_by_idx`!
  let c5 := relabelB4 c4 g2
  have hno5 : ¬ HasRainbow c5 (graphK2r 4) := fun h => hno4 (hasRainbow_of_relabel _ _ h)
  rcases relabelB4_preserves c4 hg2 q hc4_row0 hc4_M0 hc4_row1 with ⟨hc5_row0, hc5_M0, hc5_row1⟩
  have hok_ri : initBoardOk (repBoardList.getD ri (0, 0)).1 (repBoardList.getD ri (0, 0)).2 (rep1List.getD ri []) = true :=
    initBoardOk_by_idx hri
  have hc5_row1_L : ∀ i : Fin 8, (c5.color 1 ⟨i.val + 2, by omega⟩).val = (rep1List.getD ri []).getD i.val 9 := by
    intro i
    have h1 := congrArg Fin.val (hc5_row1 i); dsimp at h1
    rw [h1, hrep_eq i]
    have hlen_r : rep1List.length = 14 := rfl
    have hri_r : ri < rep1List.length := by rw [hlen_r]; exact hri
    have hr_mem : rep1List.getD ri [] ∈ rep1List := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri_r]
      exact List.getElem_mem hri_r
    have hlen8 : (rep1List.getD ri []).length = 8 :=
      beq_iff_eq.mp (List.all_eq_true.mp rep1List_len _ hr_mem)
    have hget_r : rep0List.getD ri [] = (rep1List.getD ri []).map (· - 1) := by
      rw [rep0List, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri_r]; rfl
    have hi_l : i.val < (rep1List.getD ri []).length := by rw [hlen8]; exact i.isLt
    have hpos_i : 1 ≤ (rep1List.getD ri []).getD i.val 9 := by
      have hx_mem : (rep1List.getD ri [])[i.val]'hi_l ∈ rep1List.getD ri [] := List.getElem_mem hi_l
      have hge := decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp rep1List_pos _ hr_mem) _ hx_mem)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_l]; exact hge
    rw [hget_r, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi_l]
    dsimp only [Option.map_some, Option.getD_some]
    have hr_get : (rep1List.getD ri []).getD i.val 9 = (rep1List.getD ri [])[i.val]'hi_l := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_l]; rfl
    rw [hr_get] at hpos_i ⊢
    omega
  rcases initBoardOk_sound c5 hok_ri hc5_row0 hc5_M0 hc5_row1_L with ⟨hm, hs, hfill⟩
  have hfalse := k10Dfs_sound c5 hno5 77 (repBoardList.getD ri (0, 0)).1 (repBoardList.getD ri (0, 0)).2 2 3
    (by omega) (by omega) (by omega) (by omega) hm hs hfill
  have htrue := rep_unsat_by_idx hri
  dsimp only at htrue
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

/-- `FormalConjectures` bridge for `hasRainbow_K24_m9_t1`. -/
theorem fc_hasRainbow_K24_m9_t1
    (C : SimpleGraph.TopEdgeLabeling (Fin 10) (Fin 9)) (hbal : FCIsBalanced C) :
    ∃ f : (graphK2r 4).Copy ⊤, FCIsRainbow f.toHom C :=
  (hasRainbow_iff_fc_copy (m := 9) (t := 1) (by decide) rfl C hbal (graphK2r 4)).mp
    (hasRainbow_K24_m9_t1 (balancedColoringOfFC (m := 9) (t := 1) (by decide) rfl C hbal))

end Erdos811.K24m9Rigidity
