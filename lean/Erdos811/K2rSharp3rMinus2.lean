import Erdos811.SlackEndToEnd
import Erdos811.ProjectiveBipartite
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Sharp Universal `K_{2, r}` at `m = 3r - 2` (`t₀ = 3`, Sharp at `t = 2` via `AG(d, 3)`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `native_decide`, 0 `maxHeartbeats`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

- **`hasRainbow_K2r_3r_minus_2`**: For ALL `r ≥ 2`, `m = 3r - 2`, and ALL `t ≥ 3`,
  every balanced `m`-coloring of `K_{mt+1}` contains a rainbow `K_{2, r}`.
- **`hasRainbow_K2r_ge_3r_minus_2`**: Combined with `EndToEnd.hasRainbow_K2r_zero_exc`
  (`m ≥ 3r - 1, t ≥ 1`), settles ALL `r ≥ 2, m ≥ 3r - 2, t ≥ 3`.
- **`hasRainbow_K24_ge10`**: Lowers `m₀(K_{2,4})` from `11` to `10` (`t ≥ 3` at `m = 10`,
  `t ≥ 1` for `m ≥ 11`).
- **`ag_d3_no_rainbow_K2r_sharp_t2`**: Exact sharpness of `t₀ = 3` for infinitely many `r`:
  for ALL `d ≥ 2`, with `r = (3^(d - 1) + 1) / 2` and `m = 3r - 2 = (3^d - 1) / 2`,
  `AG(d, 3) = 𝔽_3^d / {±1}` gives a balanced `m`-coloring of `K_{3^d}` (`t = 2`) with
  NO rainbow `K_{2, r}`.
- **`hasBalancedRainbowProperty_of_core_K2r_ge_3r_minus_2`**: 2-core extension via
  `greedy_forest_extension`.
- **`fc_hasRainbow_K2r_ge_3r_minus_2` & `fc_hasRainbow_K24_ge10`**: Direct DeepMind
  `FormalConjectures` `TopEdgeLabeling` bridges.
- **`hasRainbow_K24_contract_of_B3`**: Via `K_{2,4}/e ≅ B_3`, any rainbow `B_3` yields a
  rainbow `K_{2,4}/e` (keeping this module decoupled from `BookB3Ge8` for CI;
  `Erdos811.no_lex_base_K24_m8` combines it with `BookB3Ge8.hasRainbow_B3_m8`).
-/

namespace Erdos811.K2rSharp3rMinus2

open Finset SimpleGraph
open scoped BigOperators
open Erdos811 Erdos811.EndToEnd Erdos811.TheoryOf811 Erdos811.ProjectiveBipartite

/-! ### Helper 1: Extract a rainbow `K_{2, r}` from a matching of size `≥ r` in `H_{u,v}` -/

private lemma matching_to_rainbow_K2r_local {n m t r : ℕ} (c : BalancedColoring n m t)
    {u v : Fin n} (huv : u ≠ v)
    (H : SimpleGraph (Fin m))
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
        · rintro ⟨hae, _⟩
          have hae' : a ∈ s(e.out.1, e.out.2) := by rwa [ho]
          exact Sym2.mem_iff.mp hae'
        · rintro (rfl | rfl)
          · exact ⟨by have h : e.out.1 ∈ s(e.out.1, e.out.2) := Sym2.mem_mk_left _ _; rwa [ho] at h, ha1⟩
          · exact ⟨by have h : e.out.2 ∈ s(e.out.1, e.out.2) := Sym2.mem_mk_right _ _; rwa [ho] at h, ha2⟩
      rw [hset, Finset.card_pair hne12]
    have hVfin : M.verts.toFinset =
        Efin.biUnion (fun e => Finset.univ.filter (fun a : Fin m => a ∈ e ∧ a ∈ M.verts)) := by
      ext a; simp only [Set.mem_toFinset, mem_biUnion, mem_filter, mem_univ, true_and]
      constructor
      · intro ha
        rcases hM ha with ⟨b, hab, _⟩
        exact ⟨s(a, b), Set.mem_toFinset.mpr ((M.mem_edgeSet).mpr hab), Sym2.mem_mk_left a b, ha⟩
      · rintro ⟨_, _, _, ha⟩; exact ha
    have hdisj : (Efin : Set (Sym2 (Fin m))).PairwiseDisjoint
        (fun e => Finset.univ.filter (fun a : Fin m => a ∈ e ∧ a ∈ M.verts)) := by
      intro e₁ h₁ e₂ h₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro a ha1 ha2
      have hpair : ∀ (e : Sym2 (Fin m)), e ∈ M.edgeSet → a ∈ e → ∃ b, M.Adj a b ∧ e = s(a, b) := by
        intro e he hae
        have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
        have hadj : M.Adj e.out.1 e.out.2 := (M.mem_edgeSet).mp (ho.symm ▸ he)
        have hae' : a ∈ s(e.out.1, e.out.2) := by rwa [ho]
        rcases Sym2.mem_iff.mp hae' with h | h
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
    have hpair_m : ∀ k : Fin r, M.Adj (c.color u (xs k)) (c.color v (xs k)) := by
      intro k
      have hme : s(c.color u (xs k), c.color v (xs k)) ∈ M.edgeSet := by
        rw [hxs_eq k]; exact Set.mem_toFinset.mp (hEsub_sub (eEnum.symm k).2)
      exact (M.mem_edgeSet).mp hme
    have hmem_m : ∀ k : Fin r, ∀ c0 ∈ s(c.color u (xs k), c.color v (xs k)),
        ∃ d0, M.Adj c0 d0 ∧ s(c0, d0) = (eEnum.symm k).1 := by
      intro k c0 hc0
      rcases Sym2.mem_iff.mp hc0 with rfl | rfl
      · exact ⟨c.color v (xs k), hpair_m k, hxs_eq k⟩
      · exact ⟨c.color u (xs k), M.symm.symm _ _ (hpair_m k), by rw [Sym2.eq_swap, hxs_eq k]⟩
    rcases hmem_m i a ha1 with ⟨d1, hd1, he1⟩
    rcases hmem_m j a ha2 with ⟨d2, hd2, he2⟩
    have hd_eq : d1 = d2 := hM.eq_of_adj_left hd1 hd2
    have heq : (eEnum.symm i).1 = (eEnum.symm j).1 := by rw [← he1, ← he2, hd_eq]
    exact hij (eEnum.symm.injective (Subtype.ext heq))
  have hxs_ne : ∀ i : Fin r, c.color u (xs i) ≠ c.color v (xs i) := by
    intro i
    have hme : s(c.color u (xs i), c.color v (xs i)) ∈ M.edgeSet := by
      rw [hxs_eq i]; exact Set.mem_toFinset.mp (hEsub_sub (eEnum.symm i).2)
    exact H.ne_of_adj (M.adj_sub ((M.mem_edgeSet).mp hme))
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
        have hi := congrArg Fin.val (hxs_inj hpq)
        dsimp at hi; exact Fin.ext (by omega)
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
  subst hss
  exact he1.trans he2.symm

/-! ### Helper 2: Partition refinement of Tutte–Berge output on `Sᶜ` -/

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
    have hab : a ≠ b := fun h => hne (by rw [h])
    exact Finset.disjoint_singleton.mpr hab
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

/-! ### Theorem A: Sharp Universal `K_{2, r}` at `m = 3r - 2`, `t ≥ 3` -/

/-- **Sharp Universal `K_{2, r}` Theorem at `m = 3r - 2` (`∀ r ≥ 2, ∀ t ≥ 3`)**:
Every balanced `(3r - 2)`-coloring of `K_{(3r - 2)t + 1}` with `t ≥ 3` contains a rainbow `K_{2, r}`.
The threshold `t₀ = 3` is exact for infinitely many `r` (see `ag_d3_no_rainbow_K2r_sharp_t2`). -/
theorem hasRainbow_K2r_3r_minus_2 {n m t r : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hr : 2 ≤ r) (hm : m = 3 * r - 2) (ht : 3 ≤ t) :
    HasRainbow c (graphK2r r) := by
  classical
  by_contra hno_rain
  let mono (u v : Fin n) : ℕ :=
    (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w)).card
  have hlocal : ∀ u v : Fin n, u ≠ v →
      t - 1 ≤ mono u v ∧
      (mono u v = t - 1 →
        (∀ w : Fin n, w ≠ u → w ≠ v → c.color u w = c.color v w → c.color u w = c.color u v) ∧
        (∀ b : Fin m, b ≠ c.color u v →
          (Finset.univ.filter (fun d : Fin m => d ≠ b ∧
            ∃ w : Fin n, w ≠ u ∧ w ≠ v ∧
              ((c.color u w = b ∧ c.color v w = d) ∨ (c.color u w = d ∧ c.color v w = b)))).card ≤ 2)) := by
    intro u v huv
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
      intro M hM
      by_contra hbig
      exact hno_rain (matching_to_rainbow_K2r_local c huv H hH_iff M hM (Nat.lt_of_not_ge hbig))
    rcases tutte_berge_partition H hno_match with ⟨S, comps, hdisj, hprop, hcov_v, hcov_e, htb⟩
    let singles := comps.filter (fun C => C.card = 1)
    let evens := comps.filter (fun C => C.card % 2 = 0)
    let bigOdd := comps.filter (fun C => C.card % 2 = 1 ∧ 3 ≤ C.card)
    have hpart_comp : ∀ C ∈ comps, C.card = 1 ∨ C.card % 2 = 0 ∨ (C.card % 2 = 1 ∧ 3 ≤ C.card) := by
      intro C hC
      have hpos : 0 < C.card := (hprop C hC).1.card_pos
      by_cases hmod : C.card % 2 = 0
      · exact Or.inr (Or.inl hmod)
      · have h1 : C.card % 2 = 1 := by omega
        by_cases hcard1 : C.card = 1
        · exact Or.inl hcard1
        · exact Or.inr (Or.inr ⟨h1, by omega⟩)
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
        rcases hpart_comp C hC with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨hC, h1⟩)
        · exact Or.inl (Or.inr ⟨hC, h2⟩)
        · exact Or.inr ⟨hC, h3⟩
      · rintro ((⟨hC, _⟩ | ⟨hC, _⟩) | ⟨hC, _⟩) <;> exact hC
    have hsum_comps : S.card + ∑ C ∈ comps, C.card = m := by
      have hbi_eq : comps.biUnion id = Finset.univ \ S := by
        ext a; simp only [mem_biUnion, id_eq, mem_sdiff, mem_univ, true_and]
        constructor
        · rintro ⟨C, hC, haC⟩; exact Finset.disjoint_left.mp (hprop C hC).2 haC
        · exact hcov_v a
      have hcard_bi : (comps.biUnion id).card = ∑ C ∈ comps, C.card := Finset.card_biUnion hdisj
      have hcard_sdiff : (Finset.univ \ S).card = m - S.card := by
        rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
        simp [Finset.inter_univ]
      have hSle : S.card ≤ m := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      have heq_card : (comps.biUnion id).card = (Finset.univ \ S).card := congrArg Finset.card hbi_eq
      omega
    have hparity : ∑ C ∈ comps, C.card =
        2 * (∑ C ∈ comps, C.card / 2) + singles.card + bigOdd.card := by
      have hpt : ∀ C ∈ comps, C.card = 2 * (C.card / 2) + (C.card % 2) := fun C _ => (Nat.div_add_mod C.card 2).symm
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc]
      congr 1
      rw [hcomps_eq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdj_sb, hdj_eb⟩),
        Finset.sum_union hdj_se]
      have hs1 : ∑ C ∈ singles, C.card % 2 = singles.card := by
        rw [Finset.sum_congr rfl fun C hC => by rw [(Finset.mem_filter.mp hC).2]]
        simp [singles]
      have hse : ∑ C ∈ evens, C.card % 2 = 0 :=
        Finset.sum_eq_zero fun C hC => (Finset.mem_filter.mp hC).2
      have hsb : ∑ C ∈ bigOdd, C.card % 2 = bigOdd.card := by
        rw [Finset.sum_congr rfl fun C hC => (Finset.mem_filter.mp hC).2.1]
        simp [bigOdd]
      rw [hs1, hse, hsb]
      omega
    have hsum_s : ∑ C ∈ singles, C.card = singles.card := by
      rw [Finset.sum_congr rfl fun C hC => (Finset.mem_filter.mp hC).2]
      simp [singles]
    have hsum_e_ge : 2 * evens.card ≤ ∑ C ∈ evens, C.card := by
      calc 2 * evens.card = ∑ _C ∈ evens, 2 := by simp [mul_comm]
        _ ≤ ∑ C ∈ evens, C.card := Finset.sum_le_sum fun C hC => by
            have hpos := (hprop C (Finset.mem_filter.mp hC).1).1.card_pos
            have hev := (Finset.mem_filter.mp hC).2
            omega
    have hsum_b_ge : 3 * bigOdd.card ≤ ∑ C ∈ bigOdd, C.card := by
      calc 3 * bigOdd.card = ∑ _C ∈ bigOdd, 3 := by simp [mul_comm]
        _ ≤ ∑ C ∈ bigOdd, C.card := Finset.sum_le_sum fun C hC => (Finset.mem_filter.mp hC).2.2
    have hsum_split : ∑ C ∈ comps, C.card = singles.card + ∑ C ∈ evens, C.card + ∑ C ∈ bigOdd, C.card := by
      rw [hcomps_eq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdj_sb, hdj_eb⟩),
        Finset.sum_union hdj_se, hsum_s]
    have hn1_ge : 2 * S.card + evens.card + 1 ≤ singles.card := by omega
    let I1 : Finset (Fin m) := singles.biUnion id
    have hI1_card : I1.card = singles.card := by
      rw [Finset.card_biUnion (hdisj.subset (Finset.filter_subset _ _))]
      simp only [id_eq]
      exact hsum_s
    have hI1_disj_S : Disjoint I1 S := by
      rw [Finset.disjoint_left]; intro a ha1 haS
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
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hC1_in hC2 hne) haC1 haC2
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
    have hinc_eq : ∀ K : Finset (Fin m),
        incS K = 2 * K.card * t - 2 * (if c.color u v ∈ K then 1 else 0) := by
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
      have hvu : c.color v u = c.color u v := c.symm v u
      have h1 := hside u v huv
      have h2 : (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color v w ∈ K)).card =
          K.card * t - (if c.color u v ∈ K then 1 else 0) := by
        have h2' := hside v u huv.symm
        rw [hvu] at h2'
        have hfeq : Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color v w ∈ K) =
            Finset.univ.filter (fun w : Fin n => w ≠ v ∧ w ≠ u ∧ c.color v w ∈ K) := by
          ext w; simp only [mem_filter, mem_univ, true_and]; tauto
        rw [hfeq]; exact h2'
      dsimp only [incS]
      rw [h1, h2]
      have h2mul : 2 * K.card * t = K.card * t + K.card * t := by ring
      rw [h2mul]
      by_cases hk : c.color u v ∈ K
      · simp [hk]
        have : 1 ≤ K.card * t := by
          have hpos : 0 < K.card := Finset.card_pos.mpr ⟨c.color u v, hk⟩
          exact Nat.mul_pos hpos (by omega)
        omega
      · simp [hk]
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
          have h4S : c.color v w ∉ S := Finset.disjoint_left.mp hI1_disj_S h4
          exact hI1_isol _ h3 _ hne h4S ⟨hne, w, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
        · rintro ⟨h1, h2, heq, h3⟩; exact ⟨⟨h1, h2, h3⟩, ⟨h1, h2, heq ▸ h3⟩⟩
      have hAB_union : A ∪ B = Mset ∪ Cset := by
        ext w; simp only [A, B, Mset, Cset, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · by_cases heq : c.color u w = c.color v w
            · exact Or.inl ⟨h1, h2, heq, h3⟩
            · have hvS : c.color v w ∈ S := by
                by_contra hns
                exact hI1_isol _ h3 _ heq hns ⟨heq, w, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
              exact Or.inr ⟨h1, h2, heq, Or.inl ⟨h3, hvS⟩⟩
          · by_cases heq : c.color u w = c.color v w
            · exact Or.inl ⟨h1, h2, heq, heq ▸ h3⟩
            · have huS : c.color u w ∈ S := by
                by_contra hns
                exact hI1_isol _ h3 _ (Ne.symm heq) hns ⟨Ne.symm heq, w, h1, h2, Or.inr ⟨rfl, rfl⟩⟩
              exact Or.inr ⟨h1, h2, heq, Or.inr ⟨huS, h3⟩⟩
        · rintro (⟨h1, h2, heq, h3⟩ | ⟨h1, h2, _, ⟨h3, _⟩ | ⟨_, h3⟩⟩)
          · exact Or.inl ⟨h1, h2, h3⟩
          · exact Or.inl ⟨h1, h2, h3⟩
          · exact Or.inr ⟨h1, h2, h3⟩
      have hdj_MC : Disjoint Mset Cset := Finset.disjoint_left.mpr fun w h1 h2 =>
        (Finset.mem_filter.mp h2).2.2.2.1 (Finset.mem_filter.mp h1).2.2.2.1
      have hcard_ab := Finset.card_union_add_card_inter A B
      rw [hAB_union, hAB_inter, Finset.card_union_of_disjoint hdj_MC] at hcard_ab
      dsimp only [incS, monoI1, crossI1S, A, B, Mset, Cset] at *
      omega
    have hcross_le : crossI1S ≤ incS S := by
      let C1 := Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ∈ S ∧ c.color v w ∈ I1)
      let C2 := Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color v w ∈ S ∧ c.color u w ∈ I1)
      have hsub : Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w ∧
          ((c.color u w ∈ I1 ∧ c.color v w ∈ S) ∨ (c.color u w ∈ S ∧ c.color v w ∈ I1))) ⊆ C1 ∪ C2 := by
        intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨h1, h2, _, ⟨hi, hs⟩ | ⟨hs, hi⟩⟩
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1, h2, hs, hi⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1, h2, hs, hi⟩)
      have h1 : C1.card ≤ (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ∈ S)).card :=
        Finset.card_le_card fun w hw => by
          rcases (Finset.mem_filter.mp hw).2 with ⟨a, b, hs, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, a, b, hs⟩
      have h2 : C2.card ≤ (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color v w ∈ S)).card :=
        Finset.card_le_card fun w hw => by
          rcases (Finset.mem_filter.mp hw).2 with ⟨a, b, hs, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, a, b, hs⟩
      calc crossI1S ≤ (C1 ∪ C2).card := Finset.card_le_card hsub
        _ ≤ C1.card + C2.card := Finset.card_union_le _ _
        _ ≤ incS S := Nat.add_le_add h1 h2
    have hmonoI1_le : monoI1 ≤ mono u v :=
      Finset.card_le_card fun w hw => by
        rcases (Finset.mem_filter.mp hw).2 with ⟨h1, h2, h3, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1, h2, h3⟩
    have hI1_inc := hinc_eq I1
    have hS_inc := hinc_eq S
    rw [hI1_card] at hI1_inc
    have hnot_both : ¬ (c.color u v ∈ I1 ∧ c.color u v ∈ S) :=
      fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hI1_disj_S h1 h2
    have h2n1 : 2 * singles.card * t = 2 * (singles.card * t) := by ring
    have h2S : 2 * S.card * t = 2 * (S.card * t) := by ring
    have hI1_inc' : incS I1 = 2 * (singles.card * t) - 2 * (if c.color u v ∈ I1 then 1 else 0) := by
      rwa [h2n1] at hI1_inc
    have hS_inc' : incS S = 2 * (S.card * t) - 2 * (if c.color u v ∈ S then 1 else 0) := by
      rwa [h2S] at hS_inc
    have h2sub : 2 * (singles.card * t) = 2 * (S.card * t) + 2 * ((singles.card - S.card) * t) := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right t (show S.card ≤ singles.card by omega)
      omega
    have hns_ge : 1 ≤ singles.card - S.card := by omega
    have hmul_1 : t ≤ (singles.card - S.card) * t := by
      simpa using Nat.mul_le_mul_right t hns_ge
    have hmono_ge : t - 1 ≤ mono u v := by
      by_cases hi : c.color u v ∈ I1 <;> by_cases hs : c.color u v ∈ S
      · exact (hnot_both ⟨hi, hs⟩).elim
      · simp [hi, hs] at hI1_inc' hS_inc'; omega
      · simp [hi, hs] at hI1_inc' hS_inc'; omega
      · simp [hi, hs] at hI1_inc' hS_inc'; omega
    refine ⟨hmono_ge, fun hmono_eq => ?_⟩
    have h_s0 : S.card = 0 := by
      by_contra hne
      have hmul2 : 2 * t ≤ (singles.card - S.card) * t := Nat.mul_le_mul_right t (by omega)
      by_cases hi : c.color u v ∈ I1 <;> by_cases hs : c.color u v ∈ S
      · exact (hnot_both ⟨hi, hs⟩).elim
      · simp [hi, hs] at hI1_inc' hS_inc'; omega
      · simp [hi, hs] at hI1_inc' hS_inc'; omega
      · simp [hi, hs] at hI1_inc' hS_inc'; omega
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp h_s0
    have hS_inc0 : incS S = 0 := by rw [hS_empty]; simp [incS]
    have hcross0 : crossI1S = 0 := by omega
    have h_n1 : singles.card = 1 := by
      by_contra hne
      have hmul2 : 2 * t ≤ singles.card * t := Nat.mul_le_mul_right t (by omega)
      by_cases hi : c.color u v ∈ I1
      · simp [hi] at hI1_inc'; omega
      · simp [hi] at hI1_inc'; omega
    have h_cuv_I1 : c.color u v ∈ I1 := by
      by_contra hi
      simp [hi, h_n1] at hI1_inc'; omega
    have h_I1_eq : I1 = {c.color u v} := by
      rcases Finset.card_eq_one.mp (hI1_card.trans h_n1) with ⟨x, hx⟩
      rw [hx] at h_cuv_I1 ⊢
      rw [Finset.mem_singleton.mp h_cuv_I1]
    have h_monoI1_eq : monoI1 = mono u v := by
      simp [h_cuv_I1, h_n1] at hI1_inc'; omega
    have h_ev0 : evens.card = 0 := by omega
    have h_b_eq : bigOdd.card = r - 1 := by omega
    have h_sum_b_eq : ∑ C ∈ bigOdd, C.card = 3 * bigOdd.card := by omega
    have h_all_b3 : ∀ C ∈ bigOdd, C.card = 3 := by
      have := (Finset.sum_eq_sum_iff_of_le (s := bigOdd)
        (f := fun _ => 3) (g := fun C => C.card)
        (fun C hC => (Finset.mem_filter.mp hC).2.2)).mp
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm, h_sum_b_eq])
      exact fun C hC => (this C hC).symm
    have hrig1 : ∀ w : Fin n, w ≠ u → w ≠ v → c.color u w = c.color v w → c.color u w = c.color u v := by
      have hsub_m : Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I1) =
          Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w) :=
        Finset.eq_of_subset_of_card_le
          (fun w hw => by
            rcases (Finset.mem_filter.mp hw).2 with ⟨h1, h2, h3, _⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1, h2, h3⟩)
          (by dsimp only [monoI1, mono] at h_monoI1_eq; omega)
      intro w hwu hwv heq
      have hw : w ∈ Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu, hwv, heq⟩
      rw [← hsub_m] at hw
      have hmem := (Finset.mem_filter.mp hw).2.2.2.2
      rwa [h_I1_eq, Finset.mem_singleton] at hmem
    have hrig2 : ∀ b : Fin m, b ≠ c.color u v →
        (Finset.univ.filter (fun d : Fin m => H.Adj b d)).card ≤ 2 := by
      intro b hbne
      rcases hcov_v b (by simp [hS_empty]) with ⟨C, hC, hbC⟩
      have hC_big : C ∈ bigOdd := by
        have hC_in := hC
        rw [hcomps_eq] at hC_in
        rcases Finset.mem_union.mp hC_in with hse | hbig
        · rcases Finset.mem_union.mp hse with hsing | hev
          · exfalso
            have hbI1 : b ∈ I1 := Finset.mem_biUnion.mpr ⟨C, hsing, hbC⟩
            rw [h_I1_eq, Finset.mem_singleton] at hbI1
            exact hbne hbI1
          · exfalso; rw [Finset.card_eq_zero.mp h_ev0] at hev; simp at hev
        · exact hbig
      have hsub_nbr : Finset.univ.filter (fun d : Fin m => H.Adj b d) ⊆ C.erase b := by
        intro d hd
        have hadj : H.Adj b d := (Finset.mem_filter.mp hd).2
        have hbd : b ≠ d := hadj.1
        rcases hcov_e b d hbd (by simp [hS_empty]) (by simp [hS_empty]) hadj with ⟨C2, hC2, hb2, hd2⟩
        have hCeq : C = C2 := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hC hC2 hne) hbC hb2
        subst hCeq
        exact Finset.mem_erase.mpr ⟨hbd.symm, hd2⟩
      calc (Finset.univ.filter (fun d : Fin m => H.Adj b d)).card
          ≤ (C.erase b).card := Finset.card_le_card hsub_nbr
        _ = C.card - 1 := Finset.card_erase_of_mem hbC
        _ = 2 := by rw [h_all_b3 C hC_big]
    exact ⟨hrig1, fun b hbne => by simpa [H, ne_comm] using hrig2 b hbne⟩
  -- Step 4: Global double count ∑_{u ≠ v} mono(u, v) = n * (m * t) * (t - 1)
  let pairs := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  have hpairs_card : pairs.card = n * (m * t) := by
    have : pairs = Finset.univ.biUnion (fun u : Fin n => (Finset.univ.erase u).image (fun v => (u, v))) := by
      ext ⟨u, v⟩; simp [pairs, ne_comm]
    have hd : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun u => (Finset.univ.erase u).image (fun v => (u, v))) := by
      intro u1 _ u2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, he1⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, he2⟩
      exact hne ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)
    rw [this, Finset.card_biUnion hd]
    have hinner : ∀ u : Fin n, ((Finset.univ.erase u).image (fun v => (u, v))).card = m * t := fun u => by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.sum_congr rfl (fun u _ => hinner u), Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_exact : ∑ p ∈ pairs, mono p.1 p.2 = n * (m * t) * (t - 1) := by
    dsimp only [mono]
    simp_rw [Finset.card_filter]
    have hswap : ∑ p ∈ pairs, ∑ w : Fin n, (if w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w then 1 else 0) =
        ∑ w : Fin n, ∑ p ∈ pairs, (if w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w then 1 else 0) :=
      Finset.sum_comm
    rw [hswap]
    have hper_w : ∀ w : Fin n,
        ∑ p ∈ pairs, (if w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w then 1 else 0) =
        m * t * (t - 1) := by
      intro w
      let triples := Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 ≠ p.2 ∧ w ≠ p.1 ∧ w ≠ p.2 ∧ c.color w p.1 = c.color w p.2)
      have h1 : ∑ p ∈ pairs, (if w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w then 1 else 0) =
          triples.card := by
        rw [Finset.card_filter]
        calc _ = ∑ p : Fin n × Fin n, (if p.1 ≠ p.2 ∧ w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w then 1 else 0) := by
                rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => ?_
                by_cases h : p.1 ≠ p.2 <;> simp [h]
          _ = _ := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [c.symm p.1 w, c.symm p.2 w]
      rw [h1]
      have hbi : triples = Finset.univ.biUnion (fun a : Fin m =>
          (c.colorNeighbors w a).offDiag) := by
        ext ⟨u, v⟩
        simp only [triples, mem_filter, mem_univ, true_and, mem_biUnion, mem_offDiag,
          BalancedColoring.mem_colorNeighbors]
        constructor
        · rintro ⟨huv, hwu, hwv, hceq⟩; exact ⟨c.color w u, ⟨hwu.symm, rfl⟩, ⟨hwv.symm, hceq.symm⟩, huv⟩
        · rintro ⟨a, ⟨huw, hcu⟩, ⟨hvw, hcv⟩, huv⟩; exact ⟨huv, huw.symm, hvw.symm, hcu.trans hcv.symm⟩
      have hd : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (fun a => (c.colorNeighbors w a).offDiag) := by
        intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
        exact hne ((BalancedColoring.mem_colorNeighbors.mp (Finset.mem_offDiag.mp h1).1).2.symm.trans
          (BalancedColoring.mem_colorNeighbors.mp (Finset.mem_offDiag.mp h2).1).2)
      rw [hbi, Finset.card_biUnion hd]
      have hcard_a : ∀ a : Fin m, ((c.colorNeighbors w a).offDiag).card = t * (t - 1) := fun a => by
        rw [Finset.offDiag_card, c.card_colorNeighbors w a]
        cases t with
        | zero => simp
        | succ k => simp [Nat.succ_mul, Nat.mul_succ]
      rw [Finset.sum_congr rfl (fun a _ => hcard_a a), Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl (fun w _ => hper_w w), Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hall_eq : ∀ u v : Fin n, u ≠ v → mono u v = t - 1 := by
    have hsum_eq : ∑ p ∈ pairs, (t - 1) = ∑ p ∈ pairs, mono p.1 p.2 := by
      rw [Finset.sum_const, hpairs_card, smul_eq_mul, hsum_exact]
    have hpt := (Finset.sum_eq_sum_iff_of_le (s := pairs)
      (f := fun _ => t - 1) (g := fun p => mono p.1 p.2)
      (fun p hp => (hlocal p.1 p.2 (Finset.mem_filter.mp hp).2).1)).mp hsum_eq
    intro u v huv
    exact (hpt (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)).symm
  have hmono_eq : ∀ u v w : Fin n, u ≠ v → w ≠ u → w ≠ v → c.color u w = c.color v w → c.color u w = c.color u v :=
    fun u v w huv hwu hwv heq => (hlocal u v huv).2 (hall_eq u v huv) |>.1 w hwu hwv heq
  -- Step 5: 6-line contradiction t ≤ 2!
  have hn_pos : 0 < n := by omega
  have hm_ge4 : 4 ≤ m := by omega
  let x : Fin n := ⟨0, hn_pos⟩
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
  have hne_a : (c.colorNeighbors x a).Nonempty :=
    Finset.card_pos.mp (by rw [c.card_colorNeighbors x a]; omega)
  rcases hne_a with ⟨u, hu⟩
  have hux : u ≠ x := (BalancedColoring.mem_colorNeighbors.mp hu).1
  have hc_xu : c.color x u = a := (BalancedColoring.mem_colorNeighbors.mp hu).2
  let Sb := c.colorNeighbors x b
  let f : Fin n → Fin m := fun v => c.color u v
  have hmaps : ∀ v ∈ Sb, f v ∈ Finset.univ.filter (fun d : Fin m => d ≠ b ∧
      ∃ w : Fin n, w ≠ x ∧ w ≠ u ∧
        ((c.color x w = b ∧ c.color u w = d) ∨ (c.color x w = d ∧ c.color u w = b))) := by
    intro v hv
    have hvx : v ≠ x := (BalancedColoring.mem_colorNeighbors.mp hv).1
    have hc_xv : c.color x v = b := (BalancedColoring.mem_colorNeighbors.mp hv).2
    have hvu : v ≠ u := fun h => hab (hc_xu.symm.trans (h ▸ hc_xv))
    have hfne : f v ≠ b := by
      intro hfb
      have := hmono_eq x u v hux.symm hvx hvu (hc_xv.trans hfb.symm)
      rw [hc_xv, hc_xu] at this
      exact hab this.symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfne, v, hvx, hvu, Or.inl ⟨hc_xv, rfl⟩⟩
  have hinj : Set.InjOn f (Sb : Set (Fin n)) := by
    intro v1 hv1 v2 hv2 heq
    by_contra hne
    have hv1x : v1 ≠ x := (BalancedColoring.mem_colorNeighbors.mp hv1).1
    have hv2x : v2 ≠ x := (BalancedColoring.mem_colorNeighbors.mp hv2).1
    have hc_xv1 : c.color x v1 = b := (BalancedColoring.mem_colorNeighbors.mp hv1).2
    have hc_xv2 : c.color x v2 = b := (BalancedColoring.mem_colorNeighbors.mp hv2).2
    have hv1u : v1 ≠ u := fun h => hab (hc_xu.symm.trans (h ▸ hc_xv1))
    have hv2u : v2 ≠ u := fun h => hab (hc_xu.symm.trans (h ▸ hc_xv2))
    have h1 : c.color v1 x = c.color v2 x := by rw [c.symm v1 x, c.symm v2 x, hc_xv1, hc_xv2]
    have h2 : c.color v1 u = c.color v2 u := by rw [c.symm v1 u, c.symm v2 u]; exact heq
    have hb_eq : b = c.color v1 v2 := by
      have := hmono_eq v1 v2 x hne hv1x.symm hv2x.symm h1
      rwa [c.symm v1 x, hc_xv1] at this
    have hd_eq : f v1 = c.color v1 v2 := by
      have := hmono_eq v1 v2 u hne hv1u.symm hv2u.symm h2
      rwa [c.symm v1 u] at this
    have hfb : f v1 = b := hd_eq.trans hb_eq.symm
    exact (Finset.mem_filter.mp (hmaps v1 hv1)).2.1 hfb
  have hle2 := (hlocal x u hux.symm).2 (hall_eq x u hux.symm) |>.2 b (by rw [hc_xu]; exact hab.symm)
  have ht_le : t ≤ 2 := by
    calc t = Sb.card := (c.card_colorNeighbors x b).symm
      _ ≤ (Finset.univ.filter (fun d : Fin m => d ≠ b ∧
            ∃ w : Fin n, w ≠ x ∧ w ≠ u ∧
              ((c.color x w = b ∧ c.color u w = d) ∨ (c.color x w = d ∧ c.color u w = b)))).card :=
          Finset.card_le_card_of_injOn f (fun v hv => hmaps v hv) hinj
      _ ≤ 2 := hle2
  omega

/-- **Unified `K_{2, r}` Theorem for ALL `r ≥ 2, m ≥ 3r - 2, t ≥ 3`**
(combines `hasRainbow_K2r_3r_minus_2` at `m = 3r - 2` with `EndToEnd.hasRainbow_K2r_zero_exc`
for `m ≥ 3r - 1, t ≥ 1`). -/
theorem hasRainbow_K2r_ge_3r_minus_2 {n m t r : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hr : 2 ≤ r) (hm : 3 * r - 2 ≤ m) (ht : 3 ≤ t) :
    HasRainbow c (graphK2r r) := by
  by_cases heq : m = 3 * r - 2
  · exact hasRainbow_K2r_3r_minus_2 c hn hr heq ht
  · exact hasRainbow_K2r_zero_exc c hn hr (by omega) (by omega)

/-- **Concrete `K_{2, 4}` Threshold Improvement**: `m₀(K_{2, 4}) ≤ 10` (`t ≥ 3` at `m = 10`,
`t ≥ 1` for `m ≥ 11`), improving the previous `m₀(K_{2, 4}) ≤ 11`. -/
theorem hasRainbow_K24_ge10 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 10 ≤ m) (ht : 3 ≤ t) :
    HasRainbow c (graphK2r 4) :=
  hasRainbow_K2r_ge_3r_minus_2 c hn (by decide) (by omega) ht

/-! ### Theorem B: Exact Sharpness of `t₀ = 3` via `AG(d, 3) = 𝔽_3^d / {±1}` -/

private lemma exists_balanced_no_K2r_of_eq {n₁ n₂ m₁ m₂ t₁ t₂ r : ℕ}
    (hn : n₁ = n₂) (hm : m₁ = m₂) (ht : t₁ = t₂)
    (h : ∃ c : BalancedColoring n₁ m₁ t₁, ¬ HasRainbow c (graphKab 2 r)) :
    ∃ c : BalancedColoring n₂ m₂ t₂, ¬ HasRainbow c (graphK2r r) := by
  subst hn; subst hm; subst ht
  rcases h with ⟨c, hno⟩
  refine ⟨c, fun hr => hno ?_⟩
  rcases hr with ⟨f, hrain⟩
  have hconv : ∀ {u v : Fin (2 + r)}, (graphKab 2 r).Adj u v → (graphK2r r).Adj u v := by
    intro u v huv
    change (u.val < 2) ≠ (v.val < 2) at huv
    change (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)
    by_cases hu : u.val < 2 <;> by_cases hv : v.val < 2
    · exact absurd (propext ⟨fun _ => hv, fun _ => hu⟩) huv
    · exact Or.inl ⟨hu, by omega⟩
    · exact Or.inr ⟨by omega, hv⟩
    · exact absurd (propext ⟨fun h => absurd h hu, fun h => absurd h hv⟩) huv
  exact ⟨f, fun u v u' v' h1 h2 hc => hrain (hconv h1) (hconv h2) hc⟩

/-- **Infinite Sharpness Family (`t₀ = 3` is exact for infinitely many `r`)**:
For every `d ≥ 2`, setting `r = (3^(d - 1) + 1) / 2` and `m = 3r - 2 = (3^d - 1) / 2`,
the balanced `m`-coloring `AG(d, 3) = 𝔽_3^d / {±1}` of `K_{3^d}` (`t = 2`) contains
ZERO rainbow copies of `K_{2, r}`. -/
theorem ag_d3_no_rainbow_K2r_sharp_t2 (d : ℕ) (hd : 2 ≤ d) :
    let r := (3 ^ (d - 1) + 1) / 2
    let m := 3 * r - 2
    ∃ c₀ : BalancedColoring (m * 2 + 1) m 2,
      m = (3 ^ d - 1) / 2 ∧ 2 ≤ r ∧ ¬ HasRainbow c₀ (graphK2r r) := by
  intro r m
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hodd : Odd (Fintype.card (ZMod 3)) := by
    rw [ZMod.card]; exact ⟨1, rfl⟩
  let H : Subgroup (ZMod 3)ˣ := ⊤
  have ht_eq : Fintype.card H = 2 := by
    have h1 : Fintype.card H = Fintype.card (ZMod 3)ˣ :=
      Fintype.card_congr ⟨Subtype.val, fun x => ⟨x, trivial⟩, fun _ => rfl, fun _ => rfl⟩
    rw [h1, Fintype.card_units, ZMod.card]
  have heven : Even (Fintype.card H) := by rw [ht_eq]; exact ⟨1, rfl⟩
  have hpow_ge : 3 ≤ 3 ^ (d - 1) := by
    calc 3 = 3 ^ 1 := by ring
      _ ≤ 3 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_odd : 3 ^ (d - 1) % 2 = 1 := by
    have : ∀ k : ℕ, 3 ^ k % 2 = 1 := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ]; omega
    exact this (d - 1)
  have hpow_d : 3 ^ d = 3 * 3 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  have hm_eq : m = (3 ^ d - 1) / 2 := by
    dsimp only [m, r]; omega
  have hr_ge : 2 ≤ r := by
    dsimp only [r]; omega
  have hq_eq : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hm_cast : (Fintype.card (ZMod 3) - 1) / Fintype.card H *
      ((Fintype.card (ZMod 3) ^ d - 1) / (Fintype.card (ZMod 3) - 1)) = m := by
    rw [hq_eq, ht_eq]; simp [hm_eq]
  have hn_cast : (Fintype.card (ZMod 3) - 1) / Fintype.card H *
      ((Fintype.card (ZMod 3) ^ d - 1) / (Fintype.card (ZMod 3) - 1)) * Fintype.card H + 1 = m * 2 + 1 := by
    rw [hm_cast, ht_eq]
  rcases exists_fqd_mod_H_no_K2b (F := ZMod 3) hodd hd H heven with ⟨c₀, hnoKab, _⟩
  have hno_r : ¬ HasRainbow c₀ (graphKab 2 r) := hnoKab r (by
    rw [hq_eq, ht_eq]; simp; omega)
  rcases exists_balanced_no_K2r_of_eq hn_cast hm_cast ht_eq ⟨c₀, hno_r⟩ with ⟨c₁, hno₁⟩
  exact ⟨c₁, hm_eq, hr_ge, hno₁⟩

/-! ### Theorem C: 2-Core Extension, `FormalConjectures` Bridges, & `K_{2,4}/e ≅ B_3` Corollary -/

/-- Any graph `H` on `k` vertices whose `K_{2, r}` core peels up to `univ` satisfies
the balanced rainbow property for every `m ≥ max (3r - 2) e(H)` and sufficiently large `t`. -/
theorem hasBalancedRainbowProperty_of_core_K2r_ge_3r_minus_2 {k r : ℕ} (hr : 2 ≤ r)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (S : Finset (Fin k))
    (hpeel : PeelsFrom H S Finset.univ)
    (hcore : ∀ {n m t : ℕ} (c : BalancedColoring n m t),
      HasRainbow c (graphK2r r) → HasRainbowOn c H S) :
    ∀ {n m t : ℕ} (c : BalancedColoring n m t),
      n = m * t + 1 → 3 * r - 2 ≤ m → H.edgeFinset.card ≤ m →
      max (k - 1) 3 ≤ t →
      HasRainbow c H := by
  intro n m t c hn hm he ht
  have hk := hasRainbow_K2r_ge_3r_minus_2 c hn hr hm (le_trans (le_max_right _ _) ht)
  have hbase := hcore c hk
  have hext := greedy_forest_extension c H hn he (by omega) (le_trans (le_max_left _ _) ht) hpeel hbase
  rcases hext with ⟨f, hinj, hrain⟩
  exact ⟨⟨f, fun a b h => hinj (mem_univ a) (mem_univ b) h⟩,
    fun u1 v1 u2 v2 h1 h2 hc => hrain (mem_univ u1) (mem_univ v1) (mem_univ u2) (mem_univ v2) h1 h2 hc⟩

/-- Direct DeepMind `FormalConjectures` `TopEdgeLabeling` bridge: `K_{2, r}` (`r ≥ 2, m ≥ 3r - 2, t ≥ 3`). -/
theorem fc_hasRainbow_K2r_ge_3r_minus_2 {n m t r : ℕ}
    (hn : n = m * t + 1) (hr : 2 ≤ r) (hm : 3 * r - 2 ≤ m) (ht : 3 ≤ t)
    (C : TopEdgeLabeling (Fin n) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : (graphK2r r).Copy ⊤, FCIsRainbow f.toHom C :=
  (hasRainbow_iff_fc_copy (by omega) hn C hbal (graphK2r r)).mp
    (hasRainbow_K2r_ge_3r_minus_2 (balancedColoringOfFC (by omega) hn C hbal) hn hr hm ht)

/-- Direct DeepMind `FormalConjectures` `TopEdgeLabeling` bridge: `K_{2, 4}` (`m ≥ 10, t ≥ 3`). -/
theorem fc_hasRainbow_K24_ge10 {n m t : ℕ}
    (hn : n = m * t + 1) (hm : 10 ≤ m) (ht : 3 ≤ t)
    (C : TopEdgeLabeling (Fin n) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : (graphK2r 4).Copy ⊤, FCIsRainbow f.toHom C :=
  fc_hasRainbow_K2r_ge_3r_minus_2 hn (by decide) (by omega) ht C hbal

/-- **Graph Embedding Reduction (`K_{2, 4} / e ↪ B_3`)**:
Since `K_{2, 4} / e ≅ B_3`, any rainbow copy of the Book graph `B_3` yields a rainbow
copy of the contracted complete bipartite graph `K_{2, 4} / e`. Combined with
`BookB3Ge8.hasRainbow_B3_m8` in `Erdos811.no_lex_base_K24_m8`, no balanced `8`-coloring
at `t ≥ 406,319` is `(K_{2, 4}, K_{2, 4} / e)`-free. -/
theorem hasRainbow_K24_contract_of_B3 {n m t : ℕ} (c : BalancedColoring n m t)
    (hB3 : HasRainbow c (graphBook 3)) :
    HasRainbow c (graphKabContract 2 4) := by
  rcases hB3 with ⟨f, hrain⟩
  let g : (graphKabContract 2 4) ↪g (graphBook 3) := {
    toFun := id
    inj' := Function.injective_id
    map_rel_iff' := by
      intro u v
      fin_cases u <;> fin_cases v <;> decide
  }
  refine ⟨g.toEmbedding.trans f, ?_⟩
  intro u1 v1 u2 v2 h1 h2 hc
  have h1' : (graphBook 3).Adj (g u1) (g v1) := g.map_rel_iff'.mpr h1
  have h2' : (graphBook 3).Adj (g u2) (g v2) := g.map_rel_iff'.mpr h2
  have heq := hrain h1' h2' hc
  rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨ha, hb⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨ha, hb⟩)

end Erdos811.K2rSharp3rMinus2
