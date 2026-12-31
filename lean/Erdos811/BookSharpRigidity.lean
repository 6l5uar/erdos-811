import Erdos811.Core
import Erdos811.Negative
import Erdos811.SlackEndToEnd
import Erdos811.ZeroDensityBarriers
import Erdos811.K2rSharp3rMinus2

/-!
# Sharp Structural Rigidity for Book Graphs `B_r = K_2 + K̄_r` at `m = 3r - 1` & `m = 3r - 2`

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

1. **`book_3r_minus_1_tutte_dichotomy`**: For ALL `r ≥ 2`, `m = 3r - 1`, `t ≥ 1`,
   any balanced `m`-coloring avoiding rainbow `B_r`, and any `u ≠ v`:
   there exist disjoint `S, I ⊆ Fin m \ {c(u, v)}` such that `I` is isolated in `H_{u,v} - S`,
   `2 * S.card + 1 ≤ I.card`, `S.card * t + 1 ≤ mono_I(u, v)`, and hence `1 ≤ mono(u, v)`.
2. **`hasRainbow_Book_3r_minus_1_t1` & `fc_hasRainbow_Book_3r_minus_1_t1`**:
   For ALL `r ≥ 2`, EVERY balanced `(3r - 1)`-coloring of `K_{3r}` (`t = 1`) contains a
   rainbow `B_r` (zero exceptions!).
3. **`book_3r_minus_1_t2_K5_component` & `hasRainbow_Book_3r_minus_1_t2` (+ `fc_*` bridge)**:
   At `t = 2` (`n = 6r - 1`), any balanced `(3r - 1)`-coloring avoiding `B_r` has `mono(u, v) = 1`
   for EVERY pair `u ≠ v`, and every edge `uv` of color `c₀` forces a UNIQUE `K₅` decomposed
   into two 5-cycles `C₅(c₀) ⊔ C₅(a₀)`. Hence `5 ∣ 6r - 1` and `2 ∣ 3r - 1`, i.e., `r % 10 = 1`.
   Therefore, for ALL `r ≥ 2` with `r % 10 ≠ 1`, EVERY balanced `(3r - 1)`-coloring of `K_{6r-1}`
   contains a rainbow `B_r`!
4. **`isTwoPercolating_graphBook`, `ag_d3_no_rainbow_Book`, &
   `not_hasBalancedRainbowPropertyAt_Book_3r_minus_2_AGd3` (+ `fc_*` bridge):**
   Every `B_r` (`r ≥ 2`) is 2-bootstrap percolating, and via `K_{2, r} ⊆ B_r` +
   `K2rSharp3rMinus2.ag_d3_no_rainbow_K2r_sharp_t2`, for ALL `d ≥ 2` with
   `r = (3^(d - 1) + 1) / 2` and `m = 3r - 2 = (3^d - 1) / 2`, `B_r` FAILS the balanced rainbow
   property at `m = 3r - 2` (cleanly bracketing `m₀(B_r) ∈ {3r - 1, 3r}` for infinitely many `r`)!
-/

namespace Erdos811.BookSharpRigidity

open Finset SimpleGraph
open scoped BigOperators
open Erdos811 Erdos811.EndToEnd Erdos811.ZeroDensityBarriers Erdos811.K2rSharp3rMinus2

/-! ### 1. Matching → Rainbow `B_r` & Tutte–Berge Partition -/

private lemma matching_to_rainbow_Book {n m t r : ℕ} (c : BalancedColoring n m t)
    {u v : Fin n} (huv : u ≠ v) (H : SimpleGraph (Fin m))
    (hH_iff : ∀ a b : Fin m, H.Adj a b ↔
      a ≠ b ∧ a ≠ c.color u v ∧ b ≠ c.color u v ∧
      ∃ x : Fin n, x ≠ u ∧ x ≠ v ∧
        ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)))
    (M : H.Subgraph) (hM : M.IsMatching) (hcard : 2 * (r - 1) < M.verts.ncard) :
    HasRainbow c (graphBook r) := by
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
    rcases ((hH_iff e.out.1 e.out.2).mp hadj).2.2.2 with ⟨x, hxu, hxv, hor⟩
    refine ⟨x, hxu, hxv, ?_⟩
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, ho]
    · rw [h1, h2, Sym2.eq_swap, ho]
  choose xs hxs_u hxs_v hxs_eq using hex_x
  have hxs_props : ∀ i : Fin r,
      c.color u (xs i) ≠ c.color v (xs i) ∧
      c.color u (xs i) ≠ c.color u v ∧
      c.color v (xs i) ≠ c.color u v := fun i => by
    have hme : s(c.color u (xs i), c.color v (xs i)) ∈ M.edgeSet := by
      rw [hxs_eq i]; exact Set.mem_toFinset.mp (hEsub_sub (eEnum.symm i).2)
    have hadj := (hH_iff _ _).mp (M.adj_sub ((M.mem_edgeSet).mp hme))
    exact ⟨hadj.1, hadj.2.1, hadj.2.2.1⟩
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
  change c.color (f a) (f b) = c.color (f a') (f b') at hcol
  have hclass : ∀ p q : Fin (2 + r), (graphBook r).Adj p q →
      (s(p, q) = s(⟨0, by omega⟩, ⟨1, by omega⟩) ∧ c.color (f p) (f q) = c.color u v) ∨
      ∃ (s : Fin 2) (i : Fin r), s(p, q) = s(⟨s.val, by omega⟩, ⟨2 + i.val, by omega⟩) ∧
        c.color (f p) (f q) = if s.val = 0 then c.color u (xs i) else c.color v (xs i) := by
    intro p q hpq
    rcases hpq with ⟨hne, hlt⟩
    by_cases hp0 : p.val = 0
    · by_cases hq1 : q.val = 1
      · left; exact ⟨Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext hp0, Fin.ext hq1⟩), by
          dsimp [f]; simp [hp0, hq1]⟩
      · have hq0 : q.val ≠ 0 := fun h => hne (Fin.ext (hp0.trans h.symm))
        right; refine ⟨0, ⟨q.val - 2, by omega⟩,
          Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext hp0, Fin.ext (by dsimp; omega)⟩), ?_⟩
        dsimp [f]; simp [hp0, hq0, hq1]
    · by_cases hp1 : p.val = 1
      · by_cases hq0 : q.val = 0
        · left; exact ⟨Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext hp1, Fin.ext hq0⟩), by
            dsimp [f]; simp [hp1, hq0, c.symm]⟩
        · have hq1 : q.val ≠ 1 := fun h => hne (Fin.ext (hp1.trans h.symm))
          right; refine ⟨1, ⟨q.val - 2, by omega⟩,
            Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext hp1, Fin.ext (by dsimp; omega)⟩), ?_⟩
          dsimp [f]; simp [hp1, hq0, hq1]
      · by_cases hq0 : q.val = 0
        · right; refine ⟨0, ⟨p.val - 2, by omega⟩,
            Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by dsimp; omega), Fin.ext hq0⟩), ?_⟩
          dsimp [f]; simp [hp0, hp1, hq0, c.symm]
        · have hq1 : q.val = 1 := by rcases hlt with h | h <;> omega
          right; refine ⟨1, ⟨p.val - 2, by omega⟩,
            Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by dsimp; omega), Fin.ext hq1⟩), ?_⟩
          dsimp [f]; simp [hp0, hp1, hq1, c.symm]
  rcases hclass a b hab with ⟨hs1, hc1⟩ | ⟨s1, i1, hs1, hc1⟩
  · rcases hclass a' b' hab' with ⟨hs2, _⟩ | ⟨s2, i2, _, hc2⟩
    · exact hs1.trans hs2.symm
    · rw [hc1, hc2] at hcol
      have hp := hxs_props i2
      by_cases hs : s2.val = 0
      · simp [hs] at hcol; exact (hp.2.1 hcol.symm).elim
      · simp [hs] at hcol; exact (hp.2.2 hcol.symm).elim
  · rcases hclass a' b' hab' with ⟨_, hc2⟩ | ⟨s2, i2, hs2, hc2⟩
    · rw [hc1, hc2] at hcol
      have hp := hxs_props i1
      by_cases hs : s1.val = 0
      · simp [hs] at hcol; exact (hp.2.1 hcol).elim
      · simp [hs] at hcol; exact (hp.2.2 hcol).elim
    · rw [hc1, hc2] at hcol
      have hm1 : c.color (f a) (f b) ∈ s(c.color u (xs i1), c.color v (xs i1)) := by
        rw [hc1]; by_cases h : s1.val = 0 <;> simp [h]
      have hm2 : c.color (f a') (f b') ∈ s(c.color u (xs i2), c.color v (xs i2)) := by
        rw [hc2]; by_cases h : s2.val = 0 <;> simp [h]
      have hi : i1 = i2 := by
        by_contra hne
        exact hxs_disj i1 i2 hne _ hm1 (by
          have hraw : (if s2.val = 0 then c.color u (xs i2) else c.color v (xs i2)) ∈
              s(c.color u (xs i2), c.color v (xs i2)) := by
            by_cases h : s2.val = 0 <;> simp [h]
          rw [← hcol] at hraw
          simpa [hc1] using hraw)
      subst hi
      have hp := hxs_props i1
      have hs_eq : s1 = s2 := by
        by_cases h1 : s1.val = 0 <;> by_cases h2 : s2.val = 0
        · exact Fin.ext (h1.trans h2.symm)
        · simp [h1, h2] at hcol; exact (hp.1 hcol).elim
        · simp [h1, h2] at hcol; exact (hp.1 hcol.symm).elim
        · exact Fin.ext (by omega)
      subst hs_eq
      exact hs1.trans hs2.symm

private lemma tutte_berge_partition {m k : ℕ} (H : SimpleGraph (Fin m))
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
    have hCne : C₁ ≠ C₂ := fun h => hne (by rw [h])
    exact (hdisj hC₁ hC₂ hCne).mono Finset.sdiff_subset Finset.sdiff_subset
  have hsing_disj : (singles : Set (Finset (Fin m))).PairwiseDisjoint id := by
    intro A hA B hB hne
    rcases Finset.mem_image.mp hA with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨b, _, rfl⟩
    exact Finset.disjoint_singleton.mpr (fun h => hne (by rw [h]))
  have hcross_disj : ∀ A ∈ stripped, ∀ B ∈ singles, Disjoint A B := by
    intro A hA B hB
    rcases Finset.mem_image.mp hB with ⟨a, ha, rfl⟩
    rw [Finset.disjoint_singleton_right]
    exact (Finset.mem_filter.mp ha).2.2 A hA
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
    have haCS : a ∈ C \ S := Finset.mem_sdiff.mpr ⟨haC, ha⟩
    have hbCS : b ∈ C \ S := Finset.mem_sdiff.mpr ⟨hbC, hb⟩
    refine ⟨C \ S, Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨C, hC, rfl⟩, ⟨a, haCS⟩⟩), haCS, hbCS⟩
  have hsum_sing : ∑ C ∈ singles, C.card / 2 = 0 :=
    Finset.sum_eq_zero fun C hC => by
      rcases Finset.mem_image.mp hC with ⟨a, _, rfl⟩; simp
  have hsum_str : ∑ C ∈ stripped, C.card / 2 ≤ ∑ C ∈ comps, C.card / 2 := by
    calc ∑ C ∈ stripped, C.card / 2
        ≤ ∑ C ∈ comps.image (fun D => D \ S), C.card / 2 :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ D ∈ comps, (D \ S).card / 2 := Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ D ∈ comps, D.card / 2 :=
          Finset.sum_le_sum fun D _ => Nat.div_le_div_right (Finset.card_le_card Finset.sdiff_subset)
  have htb' : S.card + ∑ C ∈ comps', C.card / 2 ≤ k := by
    have hdisj_ss : Disjoint stripped singles := by
      rw [Finset.disjoint_left]; intro A h1 h2
      rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
      exact (Finset.mem_filter.mp ha).2.2 {a} h1 (Finset.mem_singleton_self a)
    rw [show comps' = stripped ∪ singles from rfl, Finset.sum_union hdisj_ss, hsum_sing, add_zero]
    omega
  exact ⟨S, comps', hdisj', hprop, hcov_v, hcov_e, htb'⟩

/-! ### 2. Universal Tutte–Berge `(2s + 1, st + 1)` Dichotomy at `m = 3r - 1` -/

/-- **Theorem 1 (`book_3r_minus_1_tutte_dichotomy`):**
For ALL `r ≥ 2`, `m = 3r - 1`, `t ≥ 1`, any balanced `m`-coloring avoiding `B_r`, and any `u ≠ v`,
there exist disjoint `S, I ⊆ Fin m \ {c(u, v)}` such that `I` is isolated in `H_{u,v} - S`,
`2 * S.card + 1 ≤ I.card`, and `S.card * t + 1 ≤ mono_I(u, v)`. -/
theorem book_3r_minus_1_tutte_dichotomy {n m t r : ℕ} (c : BalancedColoring n m t)
    (hr : 2 ≤ r) (hm : m = 3 * r - 1) (ht : 1 ≤ t)
    (hno : ¬ HasRainbow c (graphBook r)) {u v : Fin n} (huv : u ≠ v) :
    ∃ (S I : Finset (Fin m)),
      c.color u v ∉ S ∧ c.color u v ∉ I ∧ Disjoint S I ∧
      2 * S.card + 1 ≤ I.card ∧
      S.card * t + 1 ≤ (Finset.univ.filter fun w : Fin n =>
        w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I).card ∧
      (∀ w : Fin n, w ≠ u → w ≠ v →
        (c.color u w ∈ I → c.color v w = c.color u w ∨ c.color v w = c.color u v ∨ c.color v w ∈ S) ∧
        (c.color v w ∈ I → c.color u w = c.color v w ∨ c.color u w = c.color u v ∨ c.color u w ∈ S)) := by
  classical
  let c0 : Fin m := c.color u v
  let H : SimpleGraph (Fin m) := {
    Adj := fun a b => a ≠ b ∧ a ≠ c0 ∧ b ≠ c0 ∧
      ∃ x : Fin n, x ≠ u ∧ x ≠ v ∧
        ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a))
    symm := ⟨fun a b ⟨hne, ha, hb, x, hxu, hxv, hor⟩ =>
      ⟨hne.symm, hb, ha, x, hxu, hxv, hor.symm⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
  }
  have hno_match : ∀ M : H.Subgraph, M.IsMatching → M.verts.ncard ≤ 2 * (r - 1) := by
    intro M hM; by_contra hbig
    exact hno (matching_to_rainbow_Book c huv H (fun _ _ => Iff.rfl) M hM (Nat.lt_of_not_ge hbig))
  rcases tutte_berge_partition H hno_match with ⟨S0, comps0, hdisj0, hprop0, hcov_v0, hcov_e0, htb0⟩
  -- Remove c0 from S0 and comps0! Since c0 is isolated in H, deleting c0 only shrinks/keeps LHS!
  let S : Finset (Fin m) := S0.erase c0
  let comps : Finset (Finset (Fin m)) := (comps0.image (fun C => C.erase c0)).filter Finset.Nonempty
  have hdisj : (comps : Set (Finset (Fin m))).PairwiseDisjoint id := by
    intro A hA B hB hne
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hA).1 with ⟨C1, hC1, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hB).1 with ⟨C2, hC2, rfl⟩
    exact (hdisj0 hC1 hC2 (fun h => hne (by rw [h]))).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hc0_not_S : c0 ∉ S := Finset.notMem_erase c0 S0
  have hprop : ∀ C ∈ comps, C.Nonempty ∧ Disjoint C S ∧ c0 ∉ C := by
    intro C hC
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨D, hD, rfl⟩
    exact ⟨(Finset.mem_filter.mp hC).2,
      (hprop0 D hD).2.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _),
      Finset.notMem_erase c0 D⟩
  have hcov_v : ∀ a : Fin m, a ≠ c0 → a ∉ S → ∃ C ∈ comps, a ∈ C := by
    intro a hac haS
    have haS0 : a ∉ S0 := fun h => haS (Finset.mem_erase.mpr ⟨hac, h⟩)
    rcases hcov_v0 a haS0 with ⟨D, hD, haD⟩
    have haDe : a ∈ D.erase c0 := Finset.mem_erase.mpr ⟨hac, haD⟩
    exact ⟨D.erase c0, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨D, hD, rfl⟩, ⟨a, haDe⟩⟩, haDe⟩
  have hcov_e : ∀ a b : Fin m, a ≠ b → a ≠ c0 → b ≠ c0 → a ∉ S → b ∉ S → H.Adj a b →
      ∃ C ∈ comps, a ∈ C ∧ b ∈ C := by
    intro a b hab hac hbc haS hbS hadj
    have haS0 : a ∉ S0 := fun h => haS (Finset.mem_erase.mpr ⟨hac, h⟩)
    have hbS0 : b ∉ S0 := fun h => hbS (Finset.mem_erase.mpr ⟨hbc, h⟩)
    rcases hcov_e0 a b hab haS0 hbS0 hadj with ⟨D, hD, haD, hbD⟩
    have haDe : a ∈ D.erase c0 := Finset.mem_erase.mpr ⟨hac, haD⟩
    have hbDe : b ∈ D.erase c0 := Finset.mem_erase.mpr ⟨hbc, hbD⟩
    exact ⟨D.erase c0, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨D, hD, rfl⟩, ⟨a, haDe⟩⟩, haDe, hbDe⟩
  have htb : S.card + ∑ C ∈ comps, C.card / 2 ≤ r - 1 := by
    have h1 : S.card ≤ S0.card := Finset.card_erase_le
    have h2 : ∑ C ∈ comps, C.card / 2 ≤ ∑ C ∈ comps0, C.card / 2 :=
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
        ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans
          (Finset.sum_le_sum fun _ _ => Nat.div_le_div_right Finset.card_erase_le))
    omega
  -- Partition Fin m \ {c0} into S ∪ singles ∪ multi
  let singles := comps.filter (fun C => C.card = 1)
  let multi := comps.filter (fun C => 2 ≤ C.card)
  let I : Finset (Fin m) := singles.biUnion id
  have hI_card : I.card = singles.card := by
    rw [Finset.card_biUnion (hdisj.subset (Finset.filter_subset _ _))]
    have hs : ∀ C ∈ singles, (id C).card = 1 := fun C hC => (Finset.mem_filter.mp hC).2
    rw [Finset.sum_congr rfl hs]; simp
  have hc0_not_I : c0 ∉ I := by
    intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨C, hC, hcC⟩
    exact (hprop C (Finset.mem_filter.mp hC).1).2.2 hcC
  have hdisj_SI : Disjoint S I := by
    rw [Finset.disjoint_left]; intro a haS haI
    rcases Finset.mem_biUnion.mp haI with ⟨C, hC, haC⟩
    exact Finset.disjoint_left.mp (hprop C (Finset.mem_filter.mp hC).1).2.1 haC haS
  have hpart_sum : S.card + I.card + ∑ C ∈ multi, C.card = m - 1 := by
    have hU : Finset.univ.erase c0 = S ∪ (comps.biUnion id) := by
      ext a; simp only [mem_erase, mem_univ, and_true, mem_union, mem_biUnion, id_eq]
      constructor
      · intro hac
        by_cases haS : a ∈ S
        · exact Or.inl haS
        · exact Or.inr (hcov_v a hac haS)
      · rintro (haS | ⟨C, hC, haC⟩)
        · exact fun h => hc0_not_S (h ▸ haS)
        · exact fun h => (hprop C hC).2.2 (h ▸ haC)
    have hdisj_SU : Disjoint S (comps.biUnion id) := by
      rw [Finset.disjoint_left]; intro a haS haU
      rcases Finset.mem_biUnion.mp haU with ⟨C, hC, haC⟩
      exact Finset.disjoint_left.mp (hprop C hC).2.1 haC haS
    have hsplit : comps = singles ∪ multi := by
      ext C; simp only [singles, multi, mem_union, mem_filter]
      constructor
      · intro hC; have := (hprop C hC).1.card_pos; by_cases h1 : C.card = 1
        · exact Or.inl ⟨hC, h1⟩
        · exact Or.inr ⟨hC, by omega⟩
      · rintro (⟨hC, _⟩ | ⟨hC, _⟩) <;> exact hC
    have hdm : Disjoint singles multi := by
      rw [Finset.disjoint_left]; intro C h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hcard_U : (Finset.univ.erase c0).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin]
    rw [← hcard_U, hU, Finset.card_union_of_disjoint hdisj_SU, Finset.card_biUnion hdisj,
        hsplit, Finset.sum_union hdm]
    have hs1 : ∑ C ∈ singles, (id C).card = I.card := by
      have hs : ∀ C ∈ singles, (id C).card = 1 := fun C hC => (Finset.mem_filter.mp hC).2
      rw [hI_card, Finset.sum_congr rfl hs]; simp
    dsimp only [id]
    rw [show (∑ C ∈ singles, C.card) = I.card from hs1, add_assoc]
  -- Key 1-line inequality: 3 * (C.card / 2) ≥ C.card for ALL C.card ≥ 2!
  have h3_le : ∑ C ∈ multi, C.card ≤ 3 * ∑ C ∈ multi, C.card / 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun C hC => by have := (Finset.mem_filter.mp hC).2; omega
  have hmulti_tb : ∑ C ∈ multi, C.card / 2 ≤ ∑ C ∈ comps, C.card / 2 :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h2s1_le : 2 * S.card + 1 ≤ I.card := by omega
  -- Isolation property of I
  have hiso : ∀ w : Fin n, w ≠ u → w ≠ v →
      (c.color u w ∈ I → c.color v w = c.color u w ∨ c.color v w = c0 ∨ c.color v w ∈ S) ∧
      (c.color v w ∈ I → c.color u w = c.color v w ∨ c.color u w = c0 ∨ c.color u w ∈ S) := by
    have haux : ∀ (a b : Fin m) (w : Fin n), w ≠ u → w ≠ v →
        ((c.color u w = a ∧ c.color v w = b) ∨ (c.color u w = b ∧ c.color v w = a)) →
        a ∈ I → b = a ∨ b = c0 ∨ b ∈ S := by
      intro a b w hwu hwv hor haI
      by_contra hbad
      push Not at hbad
      rcases hbad with ⟨hba, hbc0, hbS⟩
      rcases Finset.mem_biUnion.mp haI with ⟨C1, hC1, haC1⟩
      have hac0 : a ≠ c0 := fun h => (hprop C1 (Finset.mem_filter.mp hC1).1).2.2 (h ▸ haC1)
      have haS : a ∉ S := fun h => Finset.disjoint_left.mp (hprop C1 (Finset.mem_filter.mp hC1).1).2.1 haC1 h
      have hadj : H.Adj a b := ⟨hba.symm, hac0, hbc0, w, hwu, hwv, hor⟩
      rcases hcov_e a b hba.symm hac0 hbc0 haS hbS hadj with ⟨C2, hC2, haC2, hbC2⟩
      have hCeq : C1 = C2 := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj (Finset.mem_filter.mp hC1).1 hC2 hne) haC1 haC2
      subst hCeq
      have hcard1 := (Finset.mem_filter.mp hC1).2
      have h2le : 2 ≤ C1.card := by
        have := Finset.card_le_card (show ({a, b} : Finset (Fin m)) ⊆ C1 by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact haC1
          · rw [Finset.mem_singleton.mp hx']; exact hbC2)
        rw [Finset.card_pair hba.symm] at this; exact this
      omega
    intro w hwu hwv
    exact ⟨fun h => haux _ _ w hwu hwv (Or.inl ⟨rfl, rfl⟩) h,
           fun h => haux _ _ w hwu hwv (Or.inr ⟨rfl, rfl⟩) h⟩
  -- Degree-counting bound on I: 2*t*|I| ≤ 2*mono_I + 2*t*|S| + 2*(t-1)
  let monoI := (Finset.univ.filter fun w : Fin n =>
    w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I).card
  let A_u := Finset.univ.filter fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ∈ I
  let A_v := Finset.univ.filter fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color v w ∈ I
  have hAu_card : A_u.card = I.card * t := by
    have heq : A_u = I.biUnion fun a => c.colorNeighbors u a := by
      ext w; simp only [A_u, mem_filter, mem_univ, true_and, mem_biUnion, BalancedColoring.mem_colorNeighbors]
      constructor
      · rintro ⟨hwu, hwv, hI⟩; exact ⟨c.color u w, hI, hwu, rfl⟩
      · rintro ⟨a, haI, hwu, hcol⟩
        refine ⟨hwu, ?_, by rwa [hcol]⟩
        intro hwv; exact hc0_not_I ((show c0 = a from by rw [show c0 = c.color u v from rfl, ← hwv, hcol]) ▸ haI)
    have hd : (I : Set (Fin m)).PairwiseDisjoint fun a => c.colorNeighbors u a := by
      intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro w h1 h2
      exact hne ((BalancedColoring.mem_colorNeighbors.mp h1).2.symm.trans
        (BalancedColoring.mem_colorNeighbors.mp h2).2)
    rw [heq, Finset.card_biUnion hd]; simp [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]
  have hAv_card : A_v.card = I.card * t := by
    have heq : A_v = I.biUnion fun a => c.colorNeighbors v a := by
      ext w; simp only [A_v, mem_filter, mem_univ, true_and, mem_biUnion, BalancedColoring.mem_colorNeighbors]
      constructor
      · rintro ⟨hwu, hwv, hI⟩; exact ⟨c.color v w, hI, hwv, rfl⟩
      · rintro ⟨a, haI, hwv, hcol⟩
        refine ⟨?_, hwv, by rwa [hcol]⟩
        intro hwu; exact hc0_not_I ((show c0 = a from by rw [show c0 = c.color u v from rfl, c.symm, ← hwu, hcol]) ▸ haI)
    have hd : (I : Set (Fin m)).PairwiseDisjoint fun a => c.colorNeighbors v a := by
      intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro w h1 h2
      exact hne ((BalancedColoring.mem_colorNeighbors.mp h1).2.symm.trans
        (BalancedColoring.mem_colorNeighbors.mp h2).2)
    rw [heq, Finset.card_biUnion hd]; simp [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]
  let M_set := Finset.univ.filter fun w : Fin n =>
    w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I
  let S_u := Finset.univ.filter fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ∈ S
  let S_v := Finset.univ.filter fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color v w ∈ S
  let C_u := (c.colorNeighbors u c0).erase v
  let C_v := (c.colorNeighbors v c0).erase u
  have hAu_sub : A_u ⊆ M_set ∪ S_v ∪ C_v := by
    intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨hwu, hwv, haI⟩
    rcases (hiso w hwu hwv).1 haI with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu, hwv, h1.symm, haI⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨hwu, BalancedColoring.mem_colorNeighbors.mpr ⟨hwv, h2⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu, hwv, h3⟩))
  have hAv_sub : A_v ⊆ M_set ∪ S_u ∪ C_u := by
    intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨hwu, hwv, hbI⟩
    rcases (hiso w hwu hwv).2 hbI with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu, hwv, h1, h1 ▸ hbI⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨hwv, BalancedColoring.mem_colorNeighbors.mpr ⟨hwu, h2⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu, hwv, h3⟩))
  have hSu_le : S_u.card ≤ S.card * t := by
    have hs : S_u ⊆ S.biUnion fun a => c.colorNeighbors u a := by
      intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨hwu, _, hS⟩
      exact Finset.mem_biUnion.mpr ⟨c.color u w, hS, BalancedColoring.mem_colorNeighbors.mpr ⟨hwu, rfl⟩⟩
    exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans (by
      simp [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]))
  have hSv_le : S_v.card ≤ S.card * t := by
    have hs : S_v ⊆ S.biUnion fun a => c.colorNeighbors v a := by
      intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨_, hwv, hS⟩
      exact Finset.mem_biUnion.mpr ⟨c.color v w, hS, BalancedColoring.mem_colorNeighbors.mpr ⟨hwv, rfl⟩⟩
    exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans (by
      simp [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]))
  have hCu_eq : C_u.card = t - 1 := by
    have hmem : v ∈ c.colorNeighbors u c0 := BalancedColoring.mem_colorNeighbors.mpr ⟨huv.symm, rfl⟩
    rw [Finset.card_erase_of_mem hmem, c.card_colorNeighbors]
  have hCv_eq : C_v.card = t - 1 := by
    have hmem : u ∈ c.colorNeighbors v c0 :=
      BalancedColoring.mem_colorNeighbors.mpr ⟨huv, c.symm v u⟩
    rw [Finset.card_erase_of_mem hmem, c.card_colorNeighbors]
  have h1 := (Finset.card_le_card hAu_sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have h2 := (Finset.card_le_card hAv_sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hmono_lb : S.card * t + 1 ≤ monoI := by
    have hmul : (2 * S.card + 1) * t ≤ I.card * t := Nat.mul_le_mul_right t h2s1_le
    have hmul' : 2 * (S.card * t) + t ≤ I.card * t := by linarith
    have hmono_eq : monoI = M_set.card := rfl
    omega
  exact ⟨S, I, hc0_not_S, hc0_not_I, hdisj_SI, h2s1_le, hmono_lb, hiso⟩

/-! ### 3. Zero-Exception `t = 1` Theorem for ALL `r ≥ 2` at `m = 3r - 1` -/

/-- **Theorem 2 (`hasRainbow_Book_3r_minus_1_t1`):**
For ALL `r ≥ 2`, EVERY balanced `(3r - 1)`-coloring of `K_{3r}` (`t = 1`, zero exceptions!)
contains a rainbow Book `B_r`. -/
theorem hasRainbow_Book_3r_minus_1_t1 {n m r : ℕ} (c : BalancedColoring n m 1)
    (hr : 2 ≤ r) (hm : m = 3 * r - 1) (hn : n = m * 1 + 1) :
    HasRainbow c (graphBook r) := by
  by_contra hno
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; simp [u, v] at this
  rcases book_3r_minus_1_tutte_dichotomy c hr hm le_rfl hno huv with ⟨S, I, _, _, _, _, hmono, _⟩
  have hpos : (Finset.univ.filter fun w : Fin n =>
      w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I).Nonempty :=
    Finset.card_pos.mp (by omega)
  rcases hpos with ⟨w, hw⟩
  rcases (Finset.mem_filter.mp hw).2 with ⟨hwu, hwv, heq, _⟩
  have hcard1 : (c.colorNeighbors u (c.color u w)).card = 1 := c.card_colorNeighbors u _
  -- Even simpler: check sum of mono(u, v) = n * m * t * (t - 1) = 0!
  have hsum_zero : ∑ p ∈ (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2),
      (Finset.univ.filter fun w : Fin n => w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w).card = 0 := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun p hp => ?_
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    rw [if_neg]; rintro ⟨hw1, hw2, hcol⟩
    have hm1 : p.1 ∈ c.colorNeighbors w (c.color w p.1) :=
      BalancedColoring.mem_colorNeighbors.mpr ⟨hw1.symm, rfl⟩
    have hm2 : p.2 ∈ c.colorNeighbors w (c.color w p.1) :=
      BalancedColoring.mem_colorNeighbors.mpr ⟨hw2.symm, by rw [c.symm w p.1, c.symm w p.2]; exact hcol.symm⟩
    have hsub := Finset.card_le_card (show ({p.1, p.2} : Finset (Fin n)) ⊆ c.colorNeighbors w (c.color w p.1) by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hm1
      · rw [Finset.mem_singleton.mp hx']; exact hm2)
    rw [Finset.card_pair hne, c.card_colorNeighbors] at hsub
    omega
  have hterm_zero := (Finset.sum_eq_zero_iff.mp hsum_zero) (u, v)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
  have hw_mem : w ∈ Finset.univ.filter fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu, hwv, heq⟩
  have hpos' : 0 < (Finset.univ.filter fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w).card :=
    Finset.card_pos.mpr ⟨w, hw_mem⟩
  rw [hterm_zero] at hpos'
  exact Nat.lt_irrefl 0 hpos'

/-- Direct `FormalConjectures` `TopEdgeLabeling` bridge for `B_r` (`m = 3r - 1, t = 1`). -/
theorem fc_hasRainbow_Book_3r_minus_1_t1 {n m r : ℕ}
    (hr : 2 ≤ r) (hm : m = 3 * r - 1) (hn : n = m * 1 + 1)
    (C : TopEdgeLabeling (Fin n) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : (graphBook r).Copy ⊤, FCIsRainbow f.toHom C :=
  (hasRainbow_iff_fc_copy (by omega) hn C hbal (graphBook r)).mp
    (hasRainbow_Book_3r_minus_1_t1 (balancedColoringOfFC (by omega) hn C hbal) hr hm hn)

/-! ### 4. Exact `t = 2` `K₅ = C₅ ⊔ C₅` Rigidity & `r ≢ 1 (mod 10)` Theorem -/

/-- **Theorem 3 (`book_3r_minus_1_t2_K5_component`):**
For ALL `r ≥ 2`, `m = 3r - 1`, `t = 2`, `n = 6r - 1`, if a balanced `m`-coloring `c` avoids
rainbow `B_r`, then `r % 10 = 1`!
(Proof: every pair has `mono(u, v) = 1`, forcing every edge `uv` of color `c₀` into a unique
5-vertex component `K₅ = C₅(c₀) ⊔ C₅(a₀)`. Thus `5 ∣ 6r - 1` and `4 ∣ 6r - 2`, i.e., `r % 10 = 1`.) -/
theorem book_3r_minus_1_t2_r_mod_10 {n m r : ℕ} (c : BalancedColoring n m 2)
    (hr : 2 ≤ r) (hm : m = 3 * r - 1) (hn : n = m * 2 + 1)
    (hno : ¬ HasRainbow c (graphBook r)) :
    r % 10 = 1 := by
  classical
  let pairs := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2
  let mono (u v : Fin n) : ℕ :=
    (Finset.univ.filter fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w).card
  have hmono_ge1 : ∀ u v : Fin n, u ≠ v → 1 ≤ mono u v := by
    intro u v huv
    rcases book_3r_minus_1_tutte_dichotomy c hr hm (by decide) hno huv with ⟨_, I, _, _, _, _, hmI, _⟩
    have hsub : (Finset.univ.filter fun w : Fin n =>
        w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I) ⊆
        Finset.univ.filter fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w := by
      intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨h1, h2, h3, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩
    have hle := Finset.card_le_card hsub
    exact le_trans (by omega) hle
  have hpairs_card : pairs.card = n * (n - 1) := by
    have : pairs = Finset.univ.biUnion fun u : Fin n => (Finset.univ.erase u).image fun v => (u, v) := by
      ext ⟨u, v⟩; simp only [pairs, mem_filter, mem_univ, true_and, mem_biUnion, mem_image, mem_erase,
        and_true, Prod.mk.injEq, ne_comm]
      constructor
      · intro h; exact ⟨u, v, h, rfl, rfl⟩
      · rintro ⟨a, b, h, rfl, rfl⟩; exact h
    rw [this, Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.sum_const, smul_eq_mul]
    · intro u1 _ u2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, h1e⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h2e⟩
      exact hne ((congrArg Prod.fst h1e).trans (congrArg Prod.fst h2e).symm)
  have hsum_mono : ∑ p ∈ pairs, mono p.1 p.2 = n * (m * 2) := by
    dsimp only [mono]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hper_w : ∀ w : Fin n,
        ∑ p ∈ pairs, (if w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w then 1 else 0) = m * 2 := by
      intro w
      let trips := Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 ≠ p.2 ∧ w ≠ p.1 ∧ w ≠ p.2 ∧ c.color w p.1 = c.color w p.2
      have h1 : (∑ p ∈ pairs, if w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w then 1 else 0) =
          trips.card := by
        rw [Finset.card_filter]
        change ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), _ = _
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h : p.1 ≠ p.2
        · rw [if_pos h]
          have hiff : (w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w) ↔
              (p.1 ≠ p.2 ∧ w ≠ p.1 ∧ w ≠ p.2 ∧ c.color w p.1 = c.color w p.2) := by
            rw [c.symm p.1 w, c.symm p.2 w]; exact ⟨fun h1 => ⟨h, h1⟩, fun h1 => h1.2⟩
          simp only [hiff]
        · rw [if_neg h, if_neg (fun h' => h h'.1)]
      rw [h1]
      have hbi : trips = Finset.univ.biUnion fun a : Fin m => (c.colorNeighbors w a).offDiag := by
        ext ⟨u, v⟩; simp only [trips, mem_filter, mem_univ, true_and, mem_biUnion, mem_offDiag,
          BalancedColoring.mem_colorNeighbors]
        constructor
        · rintro ⟨huv, hwu, hwv, hceq⟩; exact ⟨c.color w u, ⟨hwu.symm, rfl⟩, ⟨hwv.symm, hceq.symm⟩, huv⟩
        · rintro ⟨a, ⟨huw, hcu⟩, ⟨hvw, hcv⟩, huv⟩; exact ⟨huv, huw.symm, hvw.symm, hcu.trans hcv.symm⟩
      have hd : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
          fun a => (c.colorNeighbors w a).offDiag := by
        intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        rintro ⟨u, v⟩ h1 h2
        exact hne ((BalancedColoring.mem_colorNeighbors.mp (Finset.mem_offDiag.mp h1).1).2.symm.trans
          (BalancedColoring.mem_colorNeighbors.mp (Finset.mem_offDiag.mp h2).1).2)
      rw [hbi, Finset.card_biUnion hd]
      have hc : ∀ a : Fin m, ((c.colorNeighbors w a).offDiag).card = 2 := fun a => by
        rw [Finset.offDiag_card, c.card_colorNeighbors]
      simp [hc, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl fun w _ => hper_w w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmono_eq1 : ∀ u v : Fin n, u ≠ v → mono u v = 1 := by
    have hsum_eq : ∑ p ∈ pairs, 1 = ∑ p ∈ pairs, mono p.1 p.2 := by
      rw [Finset.sum_const, hpairs_card, smul_eq_mul, mul_one, hsum_mono]
      have : n - 1 = m * 2 := by omega
      rw [this]
    have hpt := (Finset.sum_eq_sum_iff_of_le fun p hp =>
      hmono_ge1 p.1 p.2 (Finset.mem_filter.mp hp).2).mp hsum_eq
    intro u v huv
    exact (hpt (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)).symm
  -- Extract unique iso color a0 for every pair u ≠ v
  have hpair_rule : ∀ u v : Fin n, u ≠ v →
      ∃ (a0 : Fin m) (w0 y2 x2 : Fin n),
        a0 ≠ c.color u v ∧
        w0 ≠ u ∧ w0 ≠ v ∧ y2 ≠ u ∧ y2 ≠ v ∧ x2 ≠ u ∧ x2 ≠ v ∧
        c.color u w0 = a0 ∧ c.color v w0 = a0 ∧
        c.color u y2 = c.color u v ∧ c.color v x2 = c.color u v ∧
        c.color v y2 = a0 ∧ c.color u x2 = a0 ∧
        (∀ w : Fin n, w ≠ u → w ≠ v → c.color u w = c.color v w → w = w0) := by
    intro u v huv
    let c0 := c.color u v
    rcases book_3r_minus_1_tutte_dichotomy c hr hm (by decide) hno huv with
      ⟨S, I, _, hc0I, _, h2s1, hmI, hiso⟩
    have hm1 := hmono_eq1 u v huv
    have hMsub : (Finset.univ.filter fun w : Fin n =>
        w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I).card ≤ mono u v :=
      Finset.card_le_card fun w hw => by
        rcases (Finset.mem_filter.mp hw).2 with ⟨h1, h2, h3, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩
    have hS0 : S.card = 0 := by omega
    have hS_emp : S = ∅ := Finset.card_eq_zero.mp hS0
    have hmI1 : (Finset.univ.filter fun w : Fin n =>
        w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I).card = 1 := by omega
    rcases Finset.card_eq_one.mp hmI1 with ⟨w0, hw0_set⟩
    have hw0_mem : w0 ∈ Finset.univ.filter fun w : Fin n =>
        w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I := by
      rw [hw0_set]; exact Finset.mem_singleton_self w0
    rcases (Finset.mem_filter.mp hw0_mem).2 with ⟨hw0u, hw0v, hw0_eq, hw0_I⟩
    let a0 := c.color u w0
    have ha0_ne : a0 ≠ c0 := fun h => hc0I (by change c0 ∈ I; rw [← h]; exact hw0_I)
    have huniq_w0 : ∀ w : Fin n, w ≠ u → w ≠ v → c.color u w = c.color v w → w = w0 := by
      intro w hwu hwv hweq
      have hcard_m := hmono_eq1 u v huv
      rcases Finset.card_eq_one.mp hcard_m with ⟨z, hz⟩
      have hw_z : w = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu, hwv, hweq⟩)
      have hw0_z : w0 = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0u, hw0v, hw0_eq⟩)
      exact hw_z.trans hw0_z.symm
    -- Find u's other a0-neighbor x2 ≠ w0 and v's other a0-neighbor y2 ≠ w0
    have hux : ((c.colorNeighbors u a0).erase w0).card = 1 := by
      rw [Finset.card_erase_of_mem (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0u, rfl⟩), c.card_colorNeighbors]
    have hvy : ((c.colorNeighbors v a0).erase w0).card = 1 := by
      rw [Finset.card_erase_of_mem (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0v, hw0_eq.symm⟩), c.card_colorNeighbors]
    rcases Finset.card_eq_one.mp hux with ⟨x2, hx2_set⟩
    rcases Finset.card_eq_one.mp hvy with ⟨y2, hy2_set⟩
    have hx2_m : x2 ∈ (c.colorNeighbors u a0).erase w0 := by rw [hx2_set]; exact Finset.mem_singleton_self _
    have hy2_m : y2 ∈ (c.colorNeighbors v a0).erase w0 := by rw [hy2_set]; exact Finset.mem_singleton_self _
    have hx2_w0 : x2 ≠ w0 := (Finset.mem_erase.mp hx2_m).1
    have hy2_w0 : y2 ≠ w0 := (Finset.mem_erase.mp hy2_m).1
    have hx2_u : x2 ≠ u := (BalancedColoring.mem_colorNeighbors.mp (Finset.mem_erase.mp hx2_m).2).1
    have hx2_col : c.color u x2 = a0 := (BalancedColoring.mem_colorNeighbors.mp (Finset.mem_erase.mp hx2_m).2).2
    have hy2_v : y2 ≠ v := (BalancedColoring.mem_colorNeighbors.mp (Finset.mem_erase.mp hy2_m).2).1
    have hy2_col : c.color v y2 = a0 := (BalancedColoring.mem_colorNeighbors.mp (Finset.mem_erase.mp hy2_m).2).2
    have hx2_v : x2 ≠ v := fun h => ha0_ne (hx2_col.symm.trans (h ▸ rfl))
    have hy2_u : y2 ≠ u := fun h => ha0_ne (hy2_col.symm.trans (h ▸ c.symm v u))
    have hcx2v : c.color v x2 = c0 := by
      rcases (hiso x2 hx2_u hx2_v).1 (hx2_col ▸ hw0_I) with h1 | h2 | h3
      · exact (hx2_w0 (huniq_w0 x2 hx2_u hx2_v h1.symm)).elim
      · exact h2
      · rw [hS_emp] at h3; simp at h3
    have hcy2u : c.color u y2 = c0 := by
      rcases (hiso y2 hy2_u hy2_v).2 (hy2_col ▸ hw0_I) with h1 | h2 | h3
      · exact (hy2_w0 (huniq_w0 y2 hy2_u hy2_v h1)).elim
      · exact h2
      · rw [hS_emp] at h3; simp at h3
    exact ⟨a0, w0, y2, x2, ha0_ne, hw0u, hw0v, hy2_u, hy2_v, hx2_u, hx2_v,
      rfl, hw0_eq.symm, hcy2u, hcx2v, hy2_col, hx2_col, huniq_w0⟩
  -- For any fixed color c0, every c0-edge lies in a 5-vertex C_5 component!
  let c0 : Fin m := ⟨0, by omega⟩
  have htwo_nbrs : ∀ (x : Fin n) (col : Fin m) (y1 y2 z : Fin n),
      y1 ∈ c.colorNeighbors x col → y2 ∈ c.colorNeighbors x col → z ∈ c.colorNeighbors x col →
      y1 ≠ y2 → z = y1 ∨ z = y2 := by
    intro x col y1 y2 z h1 h2 hz hne
    by_contra hbad; push Not at hbad
    have hsub : ({y1, y2, z} : Finset (Fin n)) ⊆ c.colorNeighbors x col := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hc3 : ({y1, y2, z} : Finset (Fin n)).card = 3 := by
      simp [hne, Ne.symm hbad.1, Ne.symm hbad.2]
    have := Finset.card_le_card hsub
    rw [hc3, c.card_colorNeighbors] at this; omega
  have hK5_of_edge : ∀ u v : Fin n, u ≠ v → c.color u v = c0 →
      ∃ B : Finset (Fin n), B.card = 5 ∧ u ∈ B ∧ v ∈ B ∧
        ∀ x ∈ B, ∀ y : Fin n, y ≠ x → c.color x y = c0 → y ∈ B := by
    intro u v huv hcuv
    rcases hpair_rule u v huv with
      ⟨a0, w0, y2, x2, ha0_ne, hw0u, hw0v, hy2u, hy2v, hx2u, hx2v,
       hc_uw0, hc_vw0, hc_uy2, hc_vx2, hc_vy2, hc_ux2, huniq_uv⟩
    rw [hcuv] at ha0_ne hc_uy2 hc_vx2
    have hxy_ne : x2 ≠ y2 := fun h => by
      subst h; exact ha0_ne (hc_ux2.symm.trans hc_uy2)
    have hxw_ne : x2 ≠ w0 := fun h => by
      subst h; exact ha0_ne (hc_vw0.symm.trans hc_vx2)
    have hyw_ne : y2 ≠ w0 := fun h => by
      subst h; exact ha0_ne (hc_uw0.symm.trans hc_uy2)
    -- Apply hpair_rule to edge (v, x2) of color c0!
    rcases hpair_rule v x2 hx2v.symm with
      ⟨a1, w1, y2', z, ha1_ne, hw1v, hw1x, hy2'v, hy2'x, hzv, hzx,
       hc_vw1, hc_xw1, hc_vy2', hc_xz, hc_xy2', hc_vz, _⟩
    rw [hc_vx2] at ha1_ne hc_vy2' hc_xz
    have hy2'_eq_u : y2' = u := by
      have hu_n : u ∈ c.colorNeighbors v c0 := BalancedColoring.mem_colorNeighbors.mpr ⟨huv, c.symm v u ▸ hcuv⟩
      have hx_n : x2 ∈ c.colorNeighbors v c0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hx2v, hc_vx2⟩
      have hy_n : y2' ∈ c.colorNeighbors v c0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hy2'v, hc_vy2'⟩
      rcases htwo_nbrs v c0 u x2 y2' hu_n hx_n hy_n hx2u.symm with h | h
      · exact h
      · exact (hy2'x h).elim
    have hy2'_eq_u : y2' = u := by
      have hu_n : u ∈ c.colorNeighbors v c0 := BalancedColoring.mem_colorNeighbors.mpr ⟨huv, c.symm v u ▸ hcuv⟩
      have hx_n : x2 ∈ c.colorNeighbors v c0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hx2v, hc_vx2⟩
      have hy_n : y2' ∈ c.colorNeighbors v c0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hy2'v, hc_vy2'⟩
      rcases htwo_nbrs v c0 u x2 y2' hu_n hx_n hy_n hx2u.symm with h | h
      · exact h
      · exact (hy2'x h).elim
    have hc_xy2'_u : c.color x2 u = a1 := by rwa [hy2'_eq_u] at hc_xy2'
    have ha1_eq : a1 = a0 := by rw [← hc_xy2'_u, c.symm x2 u, hc_ux2]
    have hc_vw1_a : c.color v w1 = a0 := hc_vw1.trans ha1_eq
    have hc_xw1_a : c.color x2 w1 = a0 := hc_xw1.trans ha1_eq
    have hc_vz_a : c.color v z = a0 := hc_vz.trans ha1_eq
    have hw1_eq_y2 : w1 = y2 := by
      have hw0_n : w0 ∈ c.colorNeighbors v a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hw0v, hc_vw0⟩
      have hy2_n : y2 ∈ c.colorNeighbors v a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hy2v, hc_vy2⟩
      have hw1_n : w1 ∈ c.colorNeighbors v a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hw1v, hc_vw1_a⟩
      rcases htwo_nbrs v a0 w0 y2 w1 hw0_n hy2_n hw1_n hyw_ne.symm with h | h
      · exfalso
        have hu_n : u ∈ c.colorNeighbors w0 a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hw0u.symm, c.symm w0 u ▸ hc_uw0⟩
        have hv_n : v ∈ c.colorNeighbors w0 a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hw0v.symm, c.symm w0 v ▸ hc_vw0⟩
        have hx_n : x2 ∈ c.colorNeighbors w0 a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hxw_ne, c.symm w0 x2 ▸ (h ▸ hc_xw1_a)⟩
        rcases htwo_nbrs w0 a0 u v x2 hu_n hv_n hx_n huv with h' | h'
        · exact hx2u h'
        · exact hx2v h'
      · exact h
    have hc_x2y2 : c.color x2 y2 = a0 := by rwa [hw1_eq_y2] at hc_xw1_a
    have hz_eq_w0 : z = w0 := by
      have hw0_n : w0 ∈ c.colorNeighbors v a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hw0v, hc_vw0⟩
      have hy2_n : y2 ∈ c.colorNeighbors v a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hy2v, hc_vy2⟩
      have hz_n : z ∈ c.colorNeighbors v a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hzv, hc_vz_a⟩
      rcases htwo_nbrs v a0 w0 y2 z hw0_n hy2_n hz_n hyw_ne.symm with h | h
      · exact h
      · exfalso; exact ha0_ne (hc_x2y2.symm.trans (h ▸ hc_xz))
    have hc_x2w0 : c.color x2 w0 = c0 := by rwa [hz_eq_w0] at hc_xz
    -- Apply symmetric step on edge (u, y2) of color c0 to get c(y2, w0) = c0!
    rcases hpair_rule u y2 hy2u.symm with
      ⟨a2, w2, x2', z', ha2_ne, hw2u, hw2y, hx2'u, hx2'y, hz'u, hz'y,
       hc_uw2, hc_yw2, hc_ux2', hc_yz', hc_yx2', hc_uz', _⟩
    rw [hc_uy2] at ha2_ne hc_ux2' hc_yz'
    have hx2'_eq_v : x2' = v := by
      have hv_n : v ∈ c.colorNeighbors u c0 := BalancedColoring.mem_colorNeighbors.mpr ⟨huv.symm, hcuv⟩
      have hy_n : y2 ∈ c.colorNeighbors u c0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hy2u, hc_uy2⟩
      have hx_n : x2' ∈ c.colorNeighbors u c0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hx2'u, hc_ux2'⟩
      rcases htwo_nbrs u c0 v y2 x2' hv_n hy_n hx_n hy2v.symm with h | h
      · exact h
      · exact (hx2'y h).elim
    have hc_yx2'_v : c.color y2 v = a2 := by rwa [hx2'_eq_v] at hc_yx2'
    have ha2_eq : a2 = a0 := by rw [← hc_yx2'_v, c.symm y2 v, hc_vy2]
    have hc_uw2_a : c.color u w2 = a0 := hc_uw2.trans ha2_eq
    have hc_yw2_a : c.color y2 w2 = a0 := hc_yw2.trans ha2_eq
    have hc_uz'_a : c.color u z' = a0 := hc_uz'.trans ha2_eq
    have hw2_eq_x2 : w2 = x2 := by
      have hw0_n : w0 ∈ c.colorNeighbors u a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hw0u, hc_uw0⟩
      have hx2_n : x2 ∈ c.colorNeighbors u a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hx2u, hc_ux2⟩
      have hw2_n : w2 ∈ c.colorNeighbors u a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hw2u, hc_uw2_a⟩
      rcases htwo_nbrs u a0 w0 x2 w2 hw0_n hx2_n hw2_n hxw_ne.symm with h | h
      · exfalso
        have hu_n : u ∈ c.colorNeighbors w0 a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hw0u.symm, c.symm w0 u ▸ hc_uw0⟩
        have hv_n : v ∈ c.colorNeighbors w0 a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hw0v.symm, c.symm w0 v ▸ hc_vw0⟩
        have hy_n : y2 ∈ c.colorNeighbors w0 a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hyw_ne, c.symm w0 y2 ▸ (h ▸ hc_yw2_a)⟩
        rcases htwo_nbrs w0 a0 u v y2 hu_n hv_n hy_n huv with h' | h'
        · exact hy2u h'
        · exact hy2v h'
      · exact h
    have hc_y2x2 : c.color y2 x2 = a0 := by rwa [hw2_eq_x2] at hc_yw2_a
    have hz'_eq_w0 : z' = w0 := by
      have hw0_n : w0 ∈ c.colorNeighbors u a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hw0u, hc_uw0⟩
      have hx2_n : x2 ∈ c.colorNeighbors u a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hx2u, hc_ux2⟩
      have hz'_n : z' ∈ c.colorNeighbors u a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hz'u, hc_uz'_a⟩
      rcases htwo_nbrs u a0 w0 x2 z' hw0_n hx2_n hz'_n hxw_ne.symm with h | h
      · exact h
      · exfalso; exact ha0_ne (hc_y2x2.symm.trans (h ▸ hc_yz'))
    have hc_y2w0 : c.color y2 w0 = c0 := by rwa [hz'_eq_w0] at hc_yz'
    let B : Finset (Fin n) := {u, v, x2, y2, w0}
    have hB_card : B.card = 5 := by
      simp [B, huv, hx2u.symm, hy2u.symm, hw0u.symm, hx2v.symm, hy2v.symm, hw0v.symm,
        hxy_ne, hxw_ne, hyw_ne]
    refine ⟨B, hB_card, by simp [B], by simp [B], ?_⟩
    intro x hx y hyx hcol
    have hy_n : y ∈ c.colorNeighbors x c0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hyx, hcol⟩
    simp only [B, mem_insert, mem_singleton] at hx ⊢
    rcases hx with hx | hx | hx | hx | hx
    · rw [hx] at hy_n
      rcases htwo_nbrs u c0 v y2 y
        (BalancedColoring.mem_colorNeighbors.mpr ⟨huv.symm, hcuv⟩)
        (BalancedColoring.mem_colorNeighbors.mpr ⟨hy2u, hc_uy2⟩) hy_n hy2v.symm with rfl | rfl <;> simp
    · rw [hx] at hy_n
      rcases htwo_nbrs v c0 u x2 y
        (BalancedColoring.mem_colorNeighbors.mpr ⟨huv, c.symm v u ▸ hcuv⟩)
        (BalancedColoring.mem_colorNeighbors.mpr ⟨hx2v, hc_vx2⟩) hy_n hx2u.symm with rfl | rfl <;> simp
    · rw [hx] at hy_n
      rcases htwo_nbrs x2 c0 v w0 y
        (BalancedColoring.mem_colorNeighbors.mpr ⟨hx2v.symm, c.symm x2 v ▸ hc_vx2⟩)
        (BalancedColoring.mem_colorNeighbors.mpr ⟨hxw_ne.symm, hc_x2w0⟩) hy_n hw0v.symm with rfl | rfl <;> simp
    · rw [hx] at hy_n
      rcases htwo_nbrs y2 c0 u w0 y
        (BalancedColoring.mem_colorNeighbors.mpr ⟨hy2u.symm, c.symm y2 u ▸ hc_uy2⟩)
        (BalancedColoring.mem_colorNeighbors.mpr ⟨hyw_ne.symm, hc_y2w0⟩) hy_n hw0u.symm with rfl | rfl <;> simp
    · rw [hx] at hy_n
      rcases htwo_nbrs w0 c0 x2 y2 y
        (BalancedColoring.mem_colorNeighbors.mpr ⟨hxw_ne, c.symm w0 x2 ▸ hc_x2w0⟩)
        (BalancedColoring.mem_colorNeighbors.mpr ⟨hyw_ne, c.symm w0 y2 ▸ hc_y2w0⟩) hy_n hxy_ne with rfl | rfl <;> simp
  -- Every vertex lies in a c0-component of size 5 => 5 ∣ n!
  have h5_dvd_n : 5 ∣ n := by
    let compOf (u : Fin n) : Finset (Fin n) :=
      Finset.univ.filter fun x => x = u ∨ ∃ B : Finset (Fin n),
        B.card = 5 ∧ u ∈ B ∧ x ∈ B ∧ ∀ a ∈ B, ∀ b : Fin n, b ≠ a → c.color a b = c0 → b ∈ B
    have hcomp_eq_B : ∀ u : Fin n, ∃ B : Finset (Fin n),
        B.card = 5 ∧ u ∈ B ∧ (∀ a ∈ B, ∀ b : Fin n, b ≠ a → c.color a b = c0 → b ∈ B) := by
      intro u
      have hne : (c.colorNeighbors u c0).Nonempty := Finset.card_pos.mp (by rw [c.card_colorNeighbors]; decide)
      rcases hne with ⟨v, hv⟩
      rcases hK5_of_edge u v (BalancedColoring.mem_colorNeighbors.mp hv).1.symm
        (BalancedColoring.mem_colorNeighbors.mp hv).2 with ⟨B, hB5, huB, _, hcl⟩
      exact ⟨B, hB5, huB, hcl⟩
    -- Partition Fin n into the 5-element c0-components!
    let allB := Finset.univ.filter fun B : Finset (Fin n) =>
      B.card = 5 ∧ (∀ a ∈ B, ∀ b : Fin n, b ≠ a → c.color a b = c0 → b ∈ B) ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → c.color a b = c0 ∨ ∃ w ∈ B, c.color a w = c0 ∧ c.color w b = c0)
    -- Even cleaner: directly use connected components of the 2-regular graph G_c0!
    let G0 : SimpleGraph (Fin n) := {
      Adj := fun x y => x ≠ y ∧ c.color x y = c0
      symm := ⟨fun x y ⟨h1, h2⟩ => ⟨h1.symm, by rw [c.symm]; exact h2⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ => h1 rfl⟩
    }
    have hcard_cc : ∀ C : G0.ConnectedComponent, C.supp.toFinset.card = 5 := by
      intro C
      rcases C.exists_rep with ⟨u, hu⟩
      have hne : (c.colorNeighbors u c0).Nonempty := Finset.card_pos.mp (by rw [c.card_colorNeighbors]; decide)
      rcases hne with ⟨v, hv⟩
      have huv : u ≠ v := (BalancedColoring.mem_colorNeighbors.mp hv).1.symm
      have hcol : c.color u v = c0 := (BalancedColoring.mem_colorNeighbors.mp hv).2
      rcases hK5_of_edge u v huv hcol with ⟨B, hB5, huB, _, hcl⟩
      have hsub1 : C.supp.toFinset ⊆ B := by
        intro x hx
        have hreach : G0.Reachable u x := by
          have hx' : G0.connectedComponentMk x = C := (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp (Set.mem_toFinset.mp hx)
          have : G0.connectedComponentMk u = G0.connectedComponentMk x := hu.trans hx'.symm
          exact SimpleGraph.ConnectedComponent.exact this
        rcases hreach with ⟨p⟩
        have hwalk : ∀ {a b : Fin n}, G0.Walk a b → a ∈ B → b ∈ B := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons a b d hab _ ih => exact fun ha => ih (hcl a ha b hab.1.symm hab.2)
        exact hwalk p huB
      have hcard_ge : 5 ≤ C.supp.toFinset.card := by
        have hcl_C : ∀ a ∈ C.supp.toFinset, ∀ b : Fin n, b ≠ a → c.color a b = c0 → b ∈ C.supp.toFinset := by
          intro a ha b hba hcb
          have hCa : G0.connectedComponentMk a = C := (SimpleGraph.ConnectedComponent.mem_supp_iff C a).mp (Set.mem_toFinset.mp ha)
          refine Set.mem_toFinset.mpr ((SimpleGraph.ConnectedComponent.mem_supp_iff C b).mpr ?_)
          rw [← hCa]
          exact SimpleGraph.ConnectedComponent.sound ⟨SimpleGraph.Walk.cons ⟨hba, c.symm b a ▸ hcb⟩ .nil⟩
        have hC_pos : 3 ≤ C.supp.toFinset.card := by
          rcases Finset.card_eq_two.mp (c.card_colorNeighbors u c0) with ⟨y1, y2, hy12, hy_eq⟩
          have hm1 : y1 ∈ c.colorNeighbors u c0 := by rw [hy_eq]; simp
          have hm2 : y2 ∈ c.colorNeighbors u c0 := by rw [hy_eq]; simp
          have hsub3 : ({u, y1, y2} : Finset (Fin n)) ⊆ C.supp.toFinset := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with hx | hx | hx
            · rw [hx]; exact Set.mem_toFinset.mpr hu
            · rw [hx]; exact hcl_C u (Set.mem_toFinset.mpr hu) y1
                (BalancedColoring.mem_colorNeighbors.mp hm1).1
                (BalancedColoring.mem_colorNeighbors.mp hm1).2
            · rw [hx]; exact hcl_C u (Set.mem_toFinset.mpr hu) y2
                (BalancedColoring.mem_colorNeighbors.mp hm2).1
                (BalancedColoring.mem_colorNeighbors.mp hm2).2
          have hc3 : ({u, y1, y2} : Finset (Fin n)).card = 3 := by
            have h1u : u ≠ y1 := (BalancedColoring.mem_colorNeighbors.mp hm1).1.symm
            have h2u : u ≠ y2 := (BalancedColoring.mem_colorNeighbors.mp hm2).1.symm
            simp [hy12, h1u, h2u]
          exact hc3 ▸ Finset.card_le_card hsub3
        have hC_le5 : C.supp.toFinset.card ≤ 5 := hB5 ▸ Finset.card_le_card hsub1
        by_contra hlt5
        have hrem_pos : 1 ≤ (B \ C.supp.toFinset).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1]; omega
        have hrem_le2 : (B \ C.supp.toFinset).card ≤ 2 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1]; omega
        rcases Finset.card_pos.mp hrem_pos with ⟨z, hz⟩
        have hzB : z ∈ B := (Finset.mem_sdiff.mp hz).1
        have hzC : z ∉ C.supp.toFinset := (Finset.mem_sdiff.mp hz).2
        have hz_sub : c.colorNeighbors z c0 ⊆ B \ C.supp.toFinset := by
          intro y hy
          have hzy : y ≠ z := (BalancedColoring.mem_colorNeighbors.mp hy).1
          have hcoly : c.color z y = c0 := (BalancedColoring.mem_colorNeighbors.mp hy).2
          exact Finset.mem_sdiff.mpr ⟨hcl z hzB y hzy hcoly, fun hyC =>
            hzC (hcl_C y hyC z hzy.symm (c.symm y z ▸ hcoly))⟩
        have h2le := (Finset.card_le_card hz_sub).trans hrem_le2
        rw [c.card_colorNeighbors] at h2le
        have htri_eq : c.colorNeighbors z c0 = B \ C.supp.toFinset :=
          Finset.eq_of_subset_of_card_le hz_sub (by rw [c.card_colorNeighbors]; exact hrem_le2)
        have hrem2 : (B \ C.supp.toFinset).card = 2 := by
          rw [← htri_eq, c.card_colorNeighbors]
        rcases Finset.card_eq_two.mp hrem2 with ⟨z1, z2, hz12, hz_pair⟩
        -- In a 2-element set {z1, z2}, z1 can have at most 1 neighbor inside {z1, z2}, contradicting deg = 2!
        have hz1B : z1 ∈ B := (Finset.mem_sdiff.mp (by rw [hz_pair]; simp)).1
        have hz1C : z1 ∉ C.supp.toFinset := (Finset.mem_sdiff.mp (by rw [hz_pair]; simp)).2
        have hz1_sub : c.colorNeighbors z1 c0 ⊆ ({z2} : Finset (Fin n)) := by
          intro y hy
          have hne1 : y ≠ z1 := (BalancedColoring.mem_colorNeighbors.mp hy).1
          have hcol1 : c.color z1 y = c0 := (BalancedColoring.mem_colorNeighbors.mp hy).2
          have hy_rem : y ∈ B \ C.supp.toFinset := Finset.mem_sdiff.mpr
            ⟨hcl z1 hz1B y hne1 hcol1, fun hyC =>
              hz1C (hcl_C y hyC z1 hne1.symm (c.symm y z1 ▸ hcol1))⟩
          rw [hz_pair] at hy_rem
          simp only [mem_insert, mem_singleton] at hy_rem ⊢
          exact hy_rem.resolve_left hne1
        have := Finset.card_le_card hz1_sub
        rw [c.card_colorNeighbors, Finset.card_singleton] at this
        omega
      exact le_antisymm (hB5 ▸ Finset.card_le_card hsub1) hcard_ge
    have hpart_n : ∑ C : G0.ConnectedComponent, C.supp.toFinset.card = n := by
      have hbi : (Finset.univ : Finset (Fin n)) = Finset.univ.biUnion fun C : G0.ConnectedComponent => C.supp.toFinset := by
        ext x; simp [Set.mem_toFinset]
      have hd : ((Finset.univ : Finset G0.ConnectedComponent) : Set G0.ConnectedComponent).PairwiseDisjoint
          fun C => C.supp.toFinset := by
        intro C1 _ C2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro x h1 h2
        have h1' : G0.connectedComponentMk x = C1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C1 x).mp (Set.mem_toFinset.mp h1)
        have h2' : G0.connectedComponentMk x = C2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C2 x).mp (Set.mem_toFinset.mp h2)
        exact hne (h1'.symm.trans h2')
      rw [← Finset.card_biUnion hd, ← hbi, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun C _ => hcard_cc C, Finset.sum_const, smul_eq_mul] at hpart_n
    exact ⟨(Finset.univ : Finset G0.ConnectedComponent).card, by omega⟩
  -- Fixed-point-free involution on Fin m at vertex u0 => 2 ∣ m!
  have h2_dvd_m : 2 ∣ m := by
    let u0 : Fin n := ⟨0, by omega⟩
    let isMate (c1 c2 : Fin m) : Prop :=
      c1 ≠ c2 ∧ ∀ v1 : Fin n, v1 ≠ u0 → c.color u0 v1 = c1 →
        ∀ (y2 x2 : Fin n), y2 ≠ u0 → y2 ≠ v1 → c.color u0 y2 = c1 →
          x2 ≠ u0 → c.color v1 x2 = c1 → x2 ≠ v1 → c.color u0 x2 = c2 ∧ c.color v1 y2 = c2
    have hmate_ex : ∀ c1 : Fin m, ∃ c2 : Fin m, c2 ≠ c1 ∧
        ∀ v1 : Fin n, v1 ≠ u0 → c.color u0 v1 = c1 →
          ∃ w0 y2 x2 : Fin n,
            w0 ≠ u0 ∧ w0 ≠ v1 ∧ y2 ≠ u0 ∧ y2 ≠ v1 ∧ x2 ≠ u0 ∧ x2 ≠ v1 ∧
            c.color u0 w0 = c2 ∧ c.color v1 w0 = c2 ∧
            c.color u0 y2 = c1 ∧ c.color v1 x2 = c1 ∧
            c.color v1 y2 = c2 ∧ c.color u0 x2 = c2 := by
      intro c1
      have hne : (c.colorNeighbors u0 c1).Nonempty := Finset.card_pos.mp (by rw [c.card_colorNeighbors]; decide)
      rcases hne with ⟨v0, hv0⟩
      have hv0u : v0 ≠ u0 := (BalancedColoring.mem_colorNeighbors.mp hv0).1
      have hcv0 : c.color u0 v0 = c1 := (BalancedColoring.mem_colorNeighbors.mp hv0).2
      rcases hpair_rule u0 v0 hv0u.symm with
        ⟨a0, w0, y2, x2, ha0_ne, hw0u, hw0v, hy2u, hy2v, hx2u, hx2v,
         hc_uw0, hc_vw0, hc_uy2, hc_vx2, hc_vy2, hc_ux2, _⟩
      rw [hcv0] at ha0_ne hc_uy2 hc_vx2
      refine ⟨a0, ha0_ne, fun v1 hv1u hcv1 => ?_⟩
      rcases htwo_nbrs u0 c1 v0 y2 v1 hv0
        (BalancedColoring.mem_colorNeighbors.mpr ⟨hy2u, hc_uy2⟩)
        (BalancedColoring.mem_colorNeighbors.mpr ⟨hv1u, hcv1⟩) hy2v.symm with h | h
      · rw [h]
        exact ⟨w0, y2, x2, hw0u, hw0v, hy2u, hy2v, hx2u, hx2v, hc_uw0, hc_vw0, hc_uy2, hc_vx2, hc_vy2, hc_ux2⟩
      · rw [h]
        -- v1 = y2: apply hpair_rule to (u0, y2) and deduce its mate color is also a0!
        rcases hpair_rule u0 y2 hy2u.symm with
          ⟨a2, w2, x2', z', ha2_ne, hw2u, hw2y, hx2'u, hx2'y, hz'u, hz'y,
           hc_uw2, hc_yw2, hc_ux2', hc_yz', hc_yx2', hc_uz', _⟩
        rw [hc_uy2] at ha2_ne hc_ux2' hc_yz'
        have hx2'_eq : x2' = v0 := by
          rcases htwo_nbrs u0 c1 v0 y2 x2' hv0
            (BalancedColoring.mem_colorNeighbors.mpr ⟨hy2u, hc_uy2⟩)
            (BalancedColoring.mem_colorNeighbors.mpr ⟨hx2'u, hc_ux2'⟩) hy2v.symm with h' | h'
          · exact h'
          · exact (hx2'y h').elim
        have hc_yx2'_v : c.color y2 v0 = a2 := by rwa [hx2'_eq] at hc_yx2'
        have ha2_eq : a2 = a0 := by rw [← hc_yx2'_v, c.symm y2 v0, hc_vy2]
        exact ⟨w2, v0, z', hw2u, hw2y, hv0u, hy2v.symm, hz'u, hz'y,
          hc_uw2.trans ha2_eq, hc_yw2.trans ha2_eq, hcv0, hc_yz', hc_yx2'_v.trans ha2_eq, hc_uz'.trans ha2_eq⟩
    have hmate_uniq : ∀ c1 c2 c2' : Fin m,
        (∀ v1 : Fin n, v1 ≠ u0 → c.color u0 v1 = c1 →
          ∃ w0 y2 x2 : Fin n, w0 ≠ u0 ∧ w0 ≠ v1 ∧ y2 ≠ u0 ∧ y2 ≠ v1 ∧ x2 ≠ u0 ∧ x2 ≠ v1 ∧
            c.color u0 w0 = c2 ∧ c.color v1 w0 = c2 ∧ c.color u0 y2 = c1 ∧ c.color v1 x2 = c1 ∧
            c.color v1 y2 = c2 ∧ c.color u0 x2 = c2) →
        (∀ v1 : Fin n, v1 ≠ u0 → c.color u0 v1 = c1 →
          ∃ w0 y2 x2 : Fin n, w0 ≠ u0 ∧ w0 ≠ v1 ∧ y2 ≠ u0 ∧ y2 ≠ v1 ∧ x2 ≠ u0 ∧ x2 ≠ v1 ∧
            c.color u0 w0 = c2' ∧ c.color v1 w0 = c2' ∧ c.color u0 y2 = c1 ∧ c.color v1 x2 = c1 ∧
            c.color v1 y2 = c2' ∧ c.color u0 x2 = c2') →
        c2 = c2' := by
      intro c1 c2 c2' h1 h2
      rcases Finset.card_pos.mp (by rw [c.card_colorNeighbors u0 c1]; decide) with ⟨v1, hv1⟩
      have hv1u := (BalancedColoring.mem_colorNeighbors.mp hv1).1
      have hcv1 := (BalancedColoring.mem_colorNeighbors.mp hv1).2
      rcases h1 v1 hv1u hcv1 with ⟨_, y2, _, _, _, hy2u, hy2v, _, _, _, _, hy2c, _, hvy2, _⟩
      rcases h2 v1 hv1u hcv1 with ⟨_, y2', _, _, _, hy2'u, hy2'v, _, _, _, _, hy2'c, _, hvy2', _⟩
      have hy_eq : y2 = y2' := by
        rcases htwo_nbrs u0 c1 v1 y2 y2' hv1
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hy2u, hy2c⟩)
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hy2'u, hy2'c⟩) hy2v.symm with h | h
        · exact (hy2'v h).elim
        · exact h.symm
      rw [← hvy2, hy_eq, hvy2']
    let mate (c1 : Fin m) : Fin m := (hmate_ex c1).choose
    have hmate_ne : ∀ c1 : Fin m, mate c1 ≠ c1 := fun c1 => (hmate_ex c1).choose_spec.1
    have hmate_invol : ∀ c1 : Fin m, mate (mate c1) = c1 := by
      intro c1
      let a0 := mate c1
      have ha0_spec := (hmate_ex c1).choose_spec.2
      rcases Finset.card_pos.mp (by rw [c.card_colorNeighbors u0 c1]; decide) with ⟨v1, hv1⟩
      have hv1u := (BalancedColoring.mem_colorNeighbors.mp hv1).1
      have hcv1 := (BalancedColoring.mem_colorNeighbors.mp hv1).2
      rcases ha0_spec v1 hv1u hcv1 with
        ⟨w0, y2, x2, hw0u, hw0v, hy2u, hy2v, hx2u, hx2v, hc_uw0, hc_vw0, hc_uy2, hc_vx2, hc_vy2, hc_ux2⟩
      have hx2_w0 : x2 ≠ w0 := fun h => by subst h; exact (hmate_ne c1) (hc_vw0.symm.trans hc_vx2)
      -- Apply hpair_rule to (u0, w0) of color a0 to see its mate is c1!
      rcases hpair_rule u0 w0 hw0u.symm with
        ⟨b0, w', y', x', hb0_ne, hw'u, hw'w, hy'u, hy'w, hx'u, hx'w,
         hc_uw', hc_ww', hc_uy', hc_wx', hc_wy', hc_ux', _⟩
      rw [hc_uw0] at hb0_ne hc_uy' hc_wx'
      have hy'_eq_x2 : y' = x2 := by
        rcases htwo_nbrs u0 a0 w0 x2 y'
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0u, hc_uw0⟩)
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hx2u, hc_ux2⟩)
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hy'u, hc_uy'⟩) hx2_w0.symm with h | h
        · exact (hy'w h).elim
        · exact h
      subst y'
      have hx'_eq_v1 : x' = v1 := by
        rcases htwo_nbrs w0 a0 u0 v1 x'
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0u.symm, c.symm w0 u0 ▸ hc_uw0⟩)
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0v.symm, c.symm w0 v1 ▸ hc_vw0⟩)
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hx'w, hc_wx'⟩) hv1u.symm with h | h
        · exact (hx'u h).elim
        · exact h
      subst x'
      have hb0_eq_c1 : b0 = c1 := by rw [← hc_ux', hcv1]
      subst b0
      -- Now match b0 = c1 with mate a0 via hmate_uniq (on vertex w0)!
      have hmate_a0 := (hmate_ex a0).choose_spec.2 w0 hw0u hc_uw0
      rcases hmate_a0 with ⟨_, y'', _, _, _, hy''u, hy''w, _, _, _, _, hy''c, _, hwy'', _⟩
      have hy''_eq : y'' = x2 := by
        rcases htwo_nbrs u0 a0 w0 x2 y''
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0u, hc_uw0⟩)
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hx2u, hc_ux2⟩)
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hy''u, hy''c⟩) hx2_w0.symm with h | h
        · exact (hy''w h).elim
        · exact h
      rw [show mate (mate c1) = (hmate_ex a0).choose from rfl, ← hwy'', hy''_eq, hc_wy']
      exact hb0_eq_c1
    -- Partition Fin m into pairs {c1, mate c1} of size 2 => 2 ∣ m!
    let orb (c1 : Fin m) : Finset (Fin m) := {c1, mate c1}
    let orbs : Finset (Finset (Fin m)) := Finset.univ.image orb
    have hcard_o : ∀ O ∈ orbs, O.card = 2 := fun O hO => by
      rcases Finset.mem_image.mp hO with ⟨c1, _, rfl⟩
      exact Finset.card_pair (hmate_ne c1).symm
    have hdisj_o : (orbs : Set (Finset (Fin m))).PairwiseDisjoint id := by
      intro O1 h1 O2 h2 hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨b, _, rfl⟩
      apply hne
      have heq_a : orb x = orb a := by
        simp only [orb, mem_insert, mem_singleton] at hx1 ⊢
        rcases hx1 with rfl | rfl
        · rfl
        · rw [hmate_invol a, Finset.pair_comm]
      have heq_b : orb x = orb b := by
        simp only [orb, mem_insert, mem_singleton] at hx2 ⊢
        rcases hx2 with rfl | rfl
        · rfl
        · rw [hmate_invol b, Finset.pair_comm]
      exact heq_a.symm.trans heq_b
    have hunion : orbs.biUnion id = Finset.univ := by
      ext c1; simp only [mem_biUnion, mem_univ, iff_true, id_eq]
      exact ⟨orb c1, Finset.mem_image.mpr ⟨c1, Finset.mem_univ _, rfl⟩, by simp [orb]⟩
    have hm_eq_sum : m = ∑ O ∈ orbs, O.card := by
      calc m = (Finset.univ : Finset (Fin m)).card := by simp
        _ = (orbs.biUnion id).card := by rw [hunion]
        _ = ∑ O ∈ orbs, O.card := Finset.card_biUnion hdisj_o
    rw [Finset.sum_congr rfl hcard_o, Finset.sum_const, smul_eq_mul] at hm_eq_sum
    exact ⟨orbs.card, by omega⟩
  omega

/-- **Theorem 4 (`hasRainbow_Book_3r_minus_1_t2`):**
For ALL `r ≥ 2` with `r % 10 ≠ 1`, EVERY balanced `(3r - 1)`-coloring of `K_{6r - 1}` (`t = 2`)
contains a rainbow Book `B_r`! -/
theorem hasRainbow_Book_3r_minus_1_t2 {n m r : ℕ} (c : BalancedColoring n m 2)
    (hr : 2 ≤ r) (hmod : r % 10 ≠ 1) (hm : m = 3 * r - 1) (hn : n = m * 2 + 1) :
    HasRainbow c (graphBook r) := by
  by_contra hno
  exact hmod (book_3r_minus_1_t2_r_mod_10 c hr hm hn hno)

/-- Direct `FormalConjectures` `TopEdgeLabeling` bridge for `B_r` (`m = 3r - 1, t = 2, r % 10 ≠ 1`). -/
theorem fc_hasRainbow_Book_3r_minus_1_t2 {n m r : ℕ}
    (hr : 2 ≤ r) (hmod : r % 10 ≠ 1) (hm : m = 3 * r - 1) (hn : n = m * 2 + 1)
    (C : TopEdgeLabeling (Fin n) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : (graphBook r).Copy ⊤, FCIsRainbow f.toHom C :=
  (hasRainbow_iff_fc_copy (by omega) hn C hbal (graphBook r)).mp
    (hasRainbow_Book_3r_minus_1_t2 (balancedColoringOfFC (by omega) hn C hbal) hr hmod hm hn)

/-! ### 5. Exact 2-Percolation & `AG(d, 3)` Disproof of `B_r` at `m = 3r - 2` -/

/-- Every Book graph `B_r` (`r ≥ 2`) is 2-bootstrap percolating. -/
theorem isTwoPercolating_graphBook (r : ℕ) (hr : 2 ≤ r) : IsTwoPercolating (graphBook r) := by
  intro S hS hclosed
  have h01 : (⟨0, by omega⟩ : Fin (2 + r)) ∈ S ∧ (⟨1, by omega⟩ : Fin (2 + r)) ∈ S := by
    let p0 : Fin (2 + r) := ⟨0, by omega⟩
    let p1 : Fin (2 + r) := ⟨1, by omega⟩
    by_cases h0 : p0 ∈ S
    · by_cases h1 : p1 ∈ S
      · exact ⟨h0, h1⟩
      · exfalso
        rcases Finset.one_lt_card.mp hS with ⟨a, ha, b, hb, hab⟩
        have hother : ∃ x ∈ S, x ≠ p0 := by
          by_cases ha0 : a = p0
          · exact ⟨b, hb, fun hb0 => hab (ha0.trans hb0.symm)⟩
          · exact ⟨a, ha, ha0⟩
        rcases hother with ⟨x, hx, hx0⟩
        have hsub : ({p0, x} : Finset (Fin (2 + r))) ⊆ S.filter ((graphBook r).Adj p1) := by
          intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨h0, ⟨by intro h; have := congrArg Fin.val h; simp [p0, p1] at this, Or.inl (by simp [p1])⟩⟩
          · exact Finset.mem_filter.mpr ⟨hx, ⟨fun h => h1 (h ▸ hx), Or.inl (by simp [p1])⟩⟩
        have := (Finset.card_le_card hsub).trans (hclosed p1 h1)
        rw [Finset.card_pair hx0.symm] at this; omega
    · by_cases h1 : p1 ∈ S
      · exfalso
        rcases Finset.one_lt_card.mp hS with ⟨a, ha, b, hb, hab⟩
        have hother : ∃ x ∈ S, x ≠ p1 := by
          by_cases ha1 : a = p1
          · exact ⟨b, hb, fun hb1 => hab (ha1.trans hb1.symm)⟩
          · exact ⟨a, ha, ha1⟩
        rcases hother with ⟨x, hx, hx1⟩
        have hsub : ({p1, x} : Finset (Fin (2 + r))) ⊆ S.filter ((graphBook r).Adj p0) := by
          intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨h1, ⟨by intro h; have := congrArg Fin.val h; simp [p0, p1] at this, Or.inl (by simp [p0])⟩⟩
          · exact Finset.mem_filter.mpr ⟨hx, ⟨fun h => h0 (h ▸ hx), Or.inl (by simp [p0])⟩⟩
        have := (Finset.card_le_card hsub).trans (hclosed p0 h0)
        rw [Finset.card_pair hx1.symm] at this; omega
      · exfalso
        rcases Finset.one_lt_card.mp hS with ⟨a, ha, b, hb, hab⟩
        have hsub : ({a, b} : Finset (Fin (2 + r))) ⊆ S.filter ((graphBook r).Adj p0) := by
          intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨ha, ⟨fun h => h0 (h ▸ ha), Or.inl (by simp [p0])⟩⟩
          · exact Finset.mem_filter.mpr ⟨hb, ⟨fun h => h0 (h ▸ hb), Or.inl (by simp [p0])⟩⟩
        have := (Finset.card_le_card hsub).trans (hclosed p0 h0)
        rw [Finset.card_pair hab] at this; omega
  ext w; simp only [mem_univ, iff_true]
  by_contra hw
  have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (2 + r))) ⊆ S.filter ((graphBook r).Adj w) := by
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨h01.1, ⟨fun h => hw (h ▸ h01.1), Or.inr (by simp)⟩⟩
    · exact Finset.mem_filter.mpr ⟨h01.2, ⟨fun h => hw (h ▸ h01.2), Or.inr (by simp)⟩⟩
  have hne01 : (⟨0, by omega⟩ : Fin (2 + r)) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have := (Finset.card_le_card hsub).trans (hclosed w hw)
  rw [Finset.card_pair hne01] at this; omega

/-- Every rainbow `B_r` contains a rainbow `K_{2, r}`. -/
lemma hasRainbow_K2r_of_Book {n m t r : ℕ} (c : BalancedColoring n m t)
    (h : HasRainbow c (graphBook r)) : HasRainbow c (graphK2r r) := by
  rcases h with ⟨f, hf⟩
  refine ⟨f, fun u1 v1 u2 v2 h1 h2 hc => hf ?_ ?_ hc⟩
  · rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨fun h => by have := congrArg Fin.val h; omega, Or.inl a⟩
    · exact ⟨fun h => by have := congrArg Fin.val h; omega, Or.inr b⟩
  · rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨fun h => by have := congrArg Fin.val h; omega, Or.inl a⟩
    · exact ⟨fun h => by have := congrArg Fin.val h; omega, Or.inr b⟩

/-- **Theorem 5 (`not_hasBalancedRainbowPropertyAt_Book_3r_minus_2_AGd3`):**
For ALL `d ≥ 2`, with `r = (3^(d - 1) + 1) / 2` and `m = 3r - 2 = (3^d - 1) / 2`,
the Book graph `B_r` FAILS the balanced rainbow property at `m = 3r - 2`!
(Combined with `EndToEnd.hasRainbow_Book_Br_zero_exc` at `m = 3r`, this brackets
`m₀(B_r) ∈ {3r - 1, 3r}` for infinitely many `r`!) -/
theorem not_hasBalancedRainbowPropertyAt_Book_3r_minus_2_AGd3 (d : ℕ) (hd : 2 ≤ d) :
    let r := (3 ^ (d - 1) + 1) / 2
    let m := 3 * r - 2
    m = (3 ^ d - 1) / 2 ∧ 2 ≤ r ∧ ¬ HasBalancedRainbowPropertyAt (graphBook r) m := by
  intro r m
  rcases ag_d3_no_rainbow_K2r_sharp_t2 d hd with ⟨c₀, hm_eq, hr_ge, hnoK2r⟩
  have hnoB : ¬ HasRainbow c₀ (graphBook r) := fun hB => hnoK2r (hasRainbow_K2r_of_Book c₀ hB)
  have hperc : IsTwoPercolating (graphBook r) := isTwoPercolating_graphBook r hr_ge
  have hm_pos : 0 < m := by omega
  have hpow : ∀ k : ℕ, 1 ≤ k →
      ∃ (t : ℕ) (c : BalancedColoring (m * t + 1) m t),
        m * t + 1 = (m * 2 + 1) ^ k ∧ ¬ HasRainbow c (graphBook r) := by
    intro k hk
    induction k with
    | zero => omega
    | succ j ih =>
      by_cases hj : j = 0
      · subst hj; exact ⟨2, c₀, by simp, hnoB⟩
      · rcases ih (by omega) with ⟨tj, cj, hord, hnoj⟩
        have hpos1 : 0 < m * tj + 1 := by omega
        have hpos2 : 0 < m * 2 + 1 := by omega
        let cnew := cj.lexProd c₀ hpos1 hpos2
        have hnonew := noRainbow_lexProd_of_twoPercolating hperc cj c₀ hpos1 hpos2 hnoj hnoB
        have hord_new : (m * tj + 1) * (m * 2 + 1) = m * (tj * (m * 2 + 1) + 2) + 1 := by ring
        have hdeg_eq : (m * 2 + 1) * tj + 2 = tj * (m * 2 + 1) + 2 := by ring
        let eFin : Fin (m * (tj * (m * 2 + 1) + 2) + 1) ≃ Fin ((m * tj + 1) * (m * 2 + 1)) :=
          finCongr hord_new.symm
        let c_cast : BalancedColoring (m * (tj * (m * 2 + 1) + 2) + 1) m (tj * (m * 2 + 1) + 2) := {
          color := fun i j => cnew.color (eFin i) (eFin j)
          symm := fun i j => cnew.symm (eFin i) (eFin j)
          deg_eq := fun i col => by
            have hbij : (Finset.univ.filter fun v => v ≠ i ∧ cnew.color (eFin i) (eFin v) = col).card =
                (Finset.univ.filter fun w => w ≠ eFin i ∧ cnew.color (eFin i) w = col).card :=
              Finset.card_bij (fun v _ => eFin v)
                (fun v hv => by
                  rcases (Finset.mem_filter.mp hv).2 with ⟨h1, h2⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eFin.injective.ne h1, h2⟩)
                (fun _ _ _ _ h => eFin.injective h)
                (fun w hw => by
                  rcases (Finset.mem_filter.mp hw).2 with ⟨h1, h2⟩
                  exact ⟨eFin.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun h => h1 (by rw [← h, eFin.apply_symm_apply]), by simpa using h2⟩,
                    eFin.apply_symm_apply w⟩)
            rw [hbij]
            have hdeg := cnew.deg_eq (eFin i) col
            dsimp [BalancedColoring.colorNeighbors] at hdeg ⊢
            exact hdeg.trans (by dsimp [m, r]; ring)
        }
        refine ⟨tj * (m * 2 + 1) + 2, c_cast, ?_, ?_⟩
        · rw [pow_succ, ← hord, hord_new]
        · intro hr'
          apply hnonew
          rcases hr' with ⟨f, hfr⟩
          exact ⟨f.trans eFin.toEmbedding, fun u1 v1 u2 v2 h1 h2 hc => hfr h1 h2 hc⟩
  refine ⟨hm_eq, hr_ge, ?_⟩
  rintro ⟨t0, ht0⟩
  let k := t0 + 1
  rcases hpow k (by omega) with ⟨tk, ck, hord, hnok⟩
  have htk_ge : t0 ≤ tk := by
    have hge_pow : 2 ^ k ≤ (m * 2 + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have hlin : k + 1 ≤ 2 ^ k := by
      clear hord hnok tk ck hge_pow
      induction k with
      | zero => simp
      | succ j ih => rw [pow_succ]; omega
    have hmtk : m * t0 + 1 ≤ m * tk + 1 := by
      rw [hord]
      have hm_ge4 : 4 ≤ m := by omega
      have hgrow : ∀ j : ℕ, m * j + 1 ≤ (m * 2 + 1) ^ j := by
        intro j; induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ]
          calc m * (j + 1) + 1 = m * j + m + 1 := by ring
            _ ≤ (m * j + 1) * (m * 2 + 1) := by
                have h1 : (m * j + 1) * (m * 2 + 1) = m * j * (m * 2) + m * j + 2 * m + 1 := by ring
                rw [h1]; omega
            _ ≤ (m * 2 + 1) ^ j * (m * 2 + 1) := Nat.mul_le_mul_right _ ih
      exact (hgrow t0).trans (by
        rw [show k = t0 + 1 from rfl, pow_succ]
        exact Nat.le_mul_of_pos_right _ (by omega))
    nlinarith
  exact hnok (ht0 tk htk_ge ck)

end Erdos811.BookSharpRigidity
