import Erdos811.Core
import Erdos811.SlackEndToEnd
import Erdos811.K2rSharp3rMinus2
import Erdos811.K24m9Rigidity
import Erdos811.BookSharpRigidity
import Erdos811.BowtieOneVertexRigidity

/-!
# Sharp Rigidity Reinforcement (`K_{2,4}` `m = 9`, `Book B_r` `m = 3r - 1`, `Bowtie` `m = 6`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Zero-Exception `K_{2,4}` (`m = 9`) Type-T `(3,3,3)` Forcing (`∀ t ≥ 1`):**
   Closes the last two non-Type-T exceptions `t = 3` (`K_{28}`, resolvable `S(2,4,28)`) and
   `t = 7` (`K_{64}`, resolvable `S(2,8,64)`), combining with `K24m9Rigidity.hasRainbow_K24_m9_t1`
   and `K24m9Rigidity.hasRainbow_K24_m9_of_no_333`:
   - `hasRainbow_K24_m9_of_no_333_all_t`
   - `exists_triplePartition_of_no_K24_m9`
   - `fc_hasRainbow_K24_m9_of_no_333_all_t`

2. **Universal `K_1({a₀}) ⊔ (r - 1) K_3` Rigidity for `Book B_r` at `m = 3r - 1` (`∀ r ≥ 2, ∀ t ≥ 1`):**
   - `exists_pair_monoCount_le_pred`: global average `monoCount = t - 1` guarantees a pair `≤ t - 1`.
   - `book_3r_minus_1_low_mono_K1_triples`: every `monoCount c u v ≤ t - 1` pair forces `S = ∅`,
     a unique isolated color `a₀`, and `r - 1` disjoint `K_3` color triples on `Fin m \ {c(u,v), a₀}`.
   - `book_3r_minus_1_exists_K1_triples_pair`: combines the two for every `B_r`-free coloring.

3. **Unconditional `W_cut(3,3)` Defect-Explosion Gap for `Bowtie` (`m = 6`, `∀ t ≥ 1`, zero `M = 0`):**
   - `wcut_sum_triCount_single_inColor_le`: `2 * ∑_{e<f ∈ {3,4,5}} tri_v(a, e, f) ≤ 9 t²` for EVERY
     balanced `6`-coloring of `K_{6t+1}` and every `a ∈ {0,1,2}` (no `W_cut` or `M = 0` needed!).
   - `wcut_uncond_defect_explosion_no_kill_two_inColors`: killing any two colors' `(1-in, 2-out)`
     triples on a `W_cut(3,3)` vertex is unconditionally impossible (`18 t² ≤ 9 t²`, gap `(9/2) t²`).
-/

namespace Erdos811.SharpRigidityReinforcement

open Finset SimpleGraph
open scoped BigOperators
open Erdos811 Erdos811.EndToEnd Erdos811.K24m9Rigidity Erdos811.BowtieOneVertexRigidity

/-! ### Shared Local Helpers -/

private lemma monoCount_sum_eq {n m t : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1) :
    ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, monoCount c p.1 p.2 =
      ((Finset.univ : Finset (Fin n)).offDiag).card * (t - 1) := by
  classical
  let pairs := (Finset.univ : Finset (Fin n)).offDiag
  have h1 : ∑ p ∈ pairs, monoCount c p.1 p.2 =
      ∑ w : Fin n, ∑ a : Fin m, (c.colorNeighbors w a).card * ((c.colorNeighbors w a).card - 1) := by
    have hL : ∑ p ∈ pairs, monoCount c p.1 p.2 =
        ∑ p ∈ pairs, ∑ w : Fin n,
          if w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w then 1 else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [monoCount]; rw [Finset.card_filter]
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hinner :
        ∑ p ∈ pairs, (if w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w then 1 else 0) =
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
          exact ⟨huv, huw.symm, hvw.symm,
            (c.symm u w).trans (hcu.trans (hcv.symm.trans (c.symm w v)))⟩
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
    rw [Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]
  rw [h1]
  have h2 : ∑ w : Fin n, ∑ a : Fin m, (c.colorNeighbors w a).card * ((c.colorNeighbors w a).card - 1) =
      n * (m * (t * (t - 1))) := by
    simp_rw [c.card_colorNeighbors, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [h2, show pairs.card = n * (n - 1) by simp [pairs, Finset.offDiag_card, Nat.mul_sub]]
  have hnm : n - 1 = m * t := by omega
  rw [hnm]; ring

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
      exact ⟨Finset.singleton_nonempty a,
        Finset.disjoint_singleton_left.mpr (Finset.mem_filter.mp ha).2.1⟩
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
    H.ne_of_adj (M.adj_sub ((M.mem_edgeSet).mp (by
      rw [hxs_eq i]; exact Set.mem_toFinset.mp (hEsub_sub (eEnum.symm i).2))))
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

/-! ### Section 1: Zero-Exception `K_{2,4}` (`m = 9`) Type-T `(3,3,3)` Forcing (`∀ t ≥ 1`) -/

private lemma no_K24_m9_no_333_t3_or_t7 {n t : ℕ} (c : BalancedColoring n 9 t)
    (hn : n = 9 * t + 1) (ht37 : t = 3 ∨ t = 7)
    (hno333 : ∀ u v : Fin n, u ≠ v → ¬ HasTripleBlockPartition c u v)
    (hno_rain : ¬ HasRainbow c (graphK2r 4)) : False := by
  classical
  have ht1 : 1 ≤ t := by omega
  have hdich : ∀ u v : Fin n, u ≠ v →
      t - 1 ≤ monoCount c u v ∧
      (monoCount c u v = t - 1 →
        ∀ w : Fin n, w ≠ u → w ≠ v → c.color u w = c.color v w → c.color u w = c.color u v) := by
    intro u v huv
    rcases tutte_berge_3r_minus_3_dichotomy c hn (by decide : 3 ≤ 4) rfl ht1 hno_rain huv with h3 | ⟨hge, hrig⟩
    · exact (hno333 u v huv h3).elim
    · exact ⟨hge, fun heq => (hrig heq).resolve_left (hno333 u v huv)⟩
  let pairs := (Finset.univ : Finset (Fin n)).offDiag
  have hsum_eq := monoCount_sum_eq c hn
  have hall_eq : ∀ u v : Fin n, u ≠ v → monoCount c u v = t - 1 := by
    have h := (Finset.sum_eq_sum_iff_of_le (s := pairs)
      (f := fun _ => t - 1) (g := fun p => monoCount c p.1 p.2)
      (fun p hp => (hdich p.1 p.2 (mem_offDiag.mp hp).2.2).1)).mp
      (by rw [Finset.sum_const, smul_eq_mul, hsum_eq])
    intro u v huv
    exact (h (u, v) (mem_offDiag.mpr ⟨mem_univ u, mem_univ v, huv⟩)).symm
  have hrig : ∀ u v w : Fin n, u ≠ v → w ≠ u → w ≠ v →
      c.color u w = c.color v w → c.color u w = c.color u v :=
    fun u v w huv hwu hwv heq => (hdich u v huv).2 (hall_eq u v huv) w hwu hwv heq
  have htrans : ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z →
      c.color x y = c.color x z → c.color y z = c.color x y := by
    intro x y z hxy hxz hyz heq
    have h1 : c.color y x = c.color z x := by rw [c.symm y x, c.symm z x, heq]
    have h2 := hrig y z x hyz hxy hxz h1
    rw [c.symm y x] at h2
    exact h2.symm.trans (by rw [c.symm x y])
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp [u, v] at this; omega
  let c0 : Fin 9 := c.color u v
  let V' : Finset (Fin 9) := Finset.univ.erase c0
  have hV'_card : V'.card = 8 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin]
  have hw_props : ∀ a ∈ V', ∀ w ∈ c.colorNeighbors u a,
      w ≠ u ∧ w ≠ v ∧ c.color v w ∈ V' ∧ c.color v w ≠ a := by
    intro a ha w hw
    have ha_ne : a ≠ c0 := (Finset.mem_erase.mp ha).1
    rcases BalancedColoring.mem_colorNeighbors.mp hw with ⟨hwu, hcuw⟩
    have hwv : w ≠ v := fun h => ha_ne (by rw [← hcuw, h])
    have hcvw_c0 : c.color v w ≠ c0 := by
      intro hc
      have hvu : c.color v u = c.color v w := by rw [c.symm v u, hc]
      have h1 := htrans v u w huv.symm hwv.symm hwu.symm hvu
      rw [c.symm v u] at h1
      exact ha_ne (hcuw.symm.trans h1)
    have hcvw_a : c.color v w ≠ a := by
      intro hc
      exact ha_ne (hcuw.symm.trans (hrig u v w huv hwu hwv (hcuw.trans hc.symm)))
    exact ⟨hwu, hwv, Finset.mem_erase.mpr ⟨hcvw_c0, Finset.mem_univ _⟩, hcvw_a⟩
  have hw_inj : ∀ a ∈ V', Set.InjOn (fun w : Fin n => c.color v w) (c.colorNeighbors u a : Set (Fin n)) := by
    intro a ha w1 hw1 w2 hw2 heq
    by_contra hne
    have h1 := BalancedColoring.mem_colorNeighbors.mp hw1
    have h2 := BalancedColoring.mem_colorNeighbors.mp hw2
    have hp1 := hw_props a ha w1 hw1
    have hp2 := hw_props a ha w2 hw2
    have hcol12_a : c.color w1 w2 = a :=
      (htrans u w1 w2 h1.1.symm h2.1.symm hne (h1.2.trans h2.2.symm)).trans h1.2
    have hcol12_b : c.color w1 w2 = c.color v w1 :=
      (htrans v w1 w2 hp1.2.1.symm hp2.2.1.symm hne heq).trans rfl
    exact hp1.2.2.2 (hcol12_b.symm.trans hcol12_a)
  -- Cherry graph on `Fin 9`
  let H : SimpleGraph (Fin 9) := {
    Adj := fun a b => a ≠ b ∧ ∃ w : Fin n, w ≠ u ∧ w ≠ v ∧
      ((c.color u w = a ∧ c.color v w = b) ∨ (c.color u w = b ∧ c.color v w = a))
    symm := ⟨fun a b ⟨hne, w, hwu, hwv, hor⟩ => ⟨hne.symm, w, hwu, hwv, hor.symm⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
  }
  have hno_match : ∀ M : H.Subgraph, M.IsMatching → M.verts.ncard ≤ 2 * 3 := by
    intro M hM; by_contra hbig
    exact hno_rain (matching_to_rainbow_K2r_loc c huv H (fun _ _ => Iff.rfl) M hM (Nat.lt_of_not_ge hbig))
  rcases tutte_berge_part_loc H hno_match with ⟨S0, comps0, hdisj0, hprop0, hcov_v0, hcov_e0, htb0⟩
  -- Strip `c0` from `S0` and `comps0` (note: `c0` has NO edges to `V'`? Actually strip `c0` only if isolated!)
  -- Wait: prove `c0` is isolated in `H`!
  have hc0_iso : ∀ b : Fin 9, ¬ H.Adj c0 b := by
    intro b ⟨hbne, w, hwu, hwv, hor⟩
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hc := htrans u v w huv hwu.symm hwv.symm h1.symm
      exact hbne (h2.symm.trans (hc.trans (by rfl))).symm
    · have hvu : c.color v u = c0 := by rw [c.symm v u]
      have hc := htrans v u w huv.symm hwv.symm hwu.symm (hvu.trans h2.symm)
      exact hbne (h1.symm.trans (hc.trans hvu)).symm
  let S : Finset (Fin 9) := S0.erase c0
  let comps : Finset (Finset (Fin 9)) := (comps0.image (fun C => C.erase c0)).filter Finset.Nonempty
  have hdisj : (comps : Set (Finset (Fin 9))).PairwiseDisjoint id := by
    intro A hA B hB hne
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hA).1 with ⟨C1, hC1, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hB).1 with ⟨C2, hC2, rfl⟩
    exact (hdisj0 hC1 hC2 (fun h => hne (by rw [h]))).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hprop : ∀ C ∈ comps, C.Nonempty ∧ Disjoint C S ∧ c0 ∉ C := by
    intro C hC
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨D, hD, rfl⟩
    exact ⟨(Finset.mem_filter.mp hC).2,
      (hprop0 D hD).2.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _),
      Finset.notMem_erase c0 D⟩
  have hcov_v : ∀ a ∈ V', a ∉ S → ∃ C ∈ comps, a ∈ C := by
    intro a ha haS
    have hac : a ≠ c0 := (Finset.mem_erase.mp ha).1
    rcases hcov_v0 a (fun h => haS (Finset.mem_erase.mpr ⟨hac, h⟩)) with ⟨D, hD, haD⟩
    have haDe : a ∈ D.erase c0 := Finset.mem_erase.mpr ⟨hac, haD⟩
    exact ⟨D.erase c0, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨D, hD, rfl⟩, ⟨a, haDe⟩⟩, haDe⟩
  have hcov_e : ∀ a b : Fin 9, a ≠ b → a ∈ V' → b ∈ V' → a ∉ S → b ∉ S → H.Adj a b →
      ∃ C ∈ comps, a ∈ C ∧ b ∈ C := by
    intro a b hab ha hb haS hbS hadj
    have hac : a ≠ c0 := (Finset.mem_erase.mp ha).1
    have hbc : b ≠ c0 := (Finset.mem_erase.mp hb).1
    rcases hcov_e0 a b hab (fun h => haS (Finset.mem_erase.mpr ⟨hac, h⟩))
        (fun h => hbS (Finset.mem_erase.mpr ⟨hbc, h⟩)) hadj with ⟨D, hD, haD, hbD⟩
    have haDe : a ∈ D.erase c0 := Finset.mem_erase.mpr ⟨hac, haD⟩
    have hbDe : b ∈ D.erase c0 := Finset.mem_erase.mpr ⟨hbc, hbD⟩
    exact ⟨D.erase c0, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨D, hD, rfl⟩, ⟨a, haDe⟩⟩, haDe, hbDe⟩
  have htb : S.card + ∑ C ∈ comps, C.card / 2 ≤ 3 := by
    have h1 : S.card ≤ S0.card := Finset.card_erase_le
    have h2 : ∑ C ∈ comps, C.card / 2 ≤ ∑ C ∈ comps0, C.card / 2 :=
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
        ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans
          (Finset.sum_le_sum fun _ _ => Nat.div_le_div_right Finset.card_erase_le))
    omega
  have hS_sub : S ⊆ V' := fun a ha => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, Finset.mem_univ _⟩
  have hpart_sum : S.card + ∑ C ∈ comps, C.card = 8 := by
    have hU : V' = S ∪ comps.biUnion id := by
      ext a; simp only [mem_union, mem_biUnion, id_eq]
      constructor
      · intro ha; by_cases haS : a ∈ S
        · exact Or.inl haS
        · exact Or.inr (hcov_v a ha haS)
      · rintro (haS | ⟨C, hC, haC⟩)
        · exact hS_sub haS
        · exact Finset.mem_erase.mpr ⟨fun h => (hprop C hC).2.2 (h ▸ haC), Finset.mem_univ _⟩
    have hdj_SU : Disjoint S (comps.biUnion id) := Finset.disjoint_left.mpr fun a haS haU => by
      rcases Finset.mem_biUnion.mp haU with ⟨C, hC, haC⟩
      exact Finset.disjoint_left.mp (hprop C hC).2.1 haC haS
    have := congrArg Finset.card hU
    rw [hV'_card, Finset.card_union_of_disjoint hdj_SU, Finset.card_biUnion hdisj] at this
    exact this.symm
  -- Key degree lower bound: for every `C ∈ comps`, `t + 1 ≤ S.card + C.card`!
  have hcomp_lb : ∀ C ∈ comps, t + 1 ≤ S.card + C.card := by
    intro C hC
    rcases (hprop C hC).1 with ⟨a, haC⟩
    have haV' : a ∈ V' := Finset.mem_erase.mpr ⟨fun h => (hprop C hC).2.2 (h ▸ haC), Finset.mem_univ _⟩
    have haS : a ∉ S := Finset.disjoint_left.mp (hprop C hC).2.1 haC
    let img := (c.colorNeighbors u a).image (fun w => c.color v w)
    have himg_card : img.card = t := by
      rw [Finset.card_image_of_injOn (hw_inj a haV'), c.card_colorNeighbors]
    have himg_sub : img ⊆ S ∪ C.erase a := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨w, hw, rfl⟩
      have hp := hw_props a haV' w hw
      by_cases hS : c.color v w ∈ S
      · exact Finset.mem_union_left _ hS
      · have hadj : H.Adj a (c.color v w) :=
          ⟨hp.2.2.2.symm, w, hp.1, hp.2.1, Or.inl ⟨(BalancedColoring.mem_colorNeighbors.mp hw).2, rfl⟩⟩
        rcases hcov_e a (c.color v w) hp.2.2.2.symm haV' hp.2.2.1 haS hS hadj with ⟨C2, hC2, haC2, hbC2⟩
        have hCeq : C = C2 := by
          by_contra hne; exact Finset.disjoint_left.mp (hdisj hC hC2 hne) haC haC2
        subst hCeq
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hp.2.2.2, hbC2⟩)
    have hcard_rhs : (S ∪ C.erase a).card ≤ S.card + (C.card - 1) :=
      (Finset.card_union_le S (C.erase a)).trans (by rw [Finset.card_erase_of_mem haC])
    have hle := (Finset.card_le_card himg_sub).trans hcard_rhs
    have hCpos : 1 ≤ C.card := (hprop C hC).1.card_pos
    omega
  rcases ht37 with rfl | rfl
  · -- Case `t = 3`: exhaustive split on `S.card ∈ {0, 1, 2, 3}`
    have hS_le : S.card ≤ 3 := by omega
    by_cases hS0 : S.card = 0
    · have hsum8 : ∑ C ∈ comps, C.card = 8 := by omega
      have hall4 : ∀ C ∈ comps, 4 ≤ C.card := fun C hC => by have := hcomp_lb C hC; omega
      by_cases hc1 : comps.card ≤ 1
      · have hpos : comps.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hsum8
        have hcard1 : comps.card = 1 := by have := hpos.card_pos; omega
        rcases Finset.card_eq_one.mp hcard1 with ⟨C, hCeq⟩
        rw [hCeq, Finset.sum_singleton] at hsum8
        rw [hCeq, Finset.sum_singleton] at htb
        omega
      · have hge2 : ∑ C ∈ comps, 2 ≤ ∑ C ∈ comps, C.card / 2 :=
          Finset.sum_le_sum fun C hC => by have := hall4 C hC; omega
        rw [Finset.sum_const, smul_eq_mul] at hge2
        omega
    · by_cases hS1 : S.card = 1
      · have hsum7 : ∑ C ∈ comps, C.card = 7 := by omega
        have hall3 : ∀ C ∈ comps, 3 ≤ C.card := fun C hC => by have := hcomp_lb C hC; omega
        have h3c : 3 * comps.card ≤ 7 := by
          calc 3 * comps.card = ∑ _C ∈ comps, 3 := by simp [mul_comm]
            _ ≤ ∑ C ∈ comps, C.card := Finset.sum_le_sum hall3
            _ = 7 := hsum7
        have hparity : ∑ C ∈ comps, C.card ≤ 2 * (∑ C ∈ comps, C.card / 2) + comps.card := by
          calc ∑ C ∈ comps, C.card
              ≤ ∑ C ∈ comps, (2 * (C.card / 2) + 1) := Finset.sum_le_sum fun C _ => by omega
            _ = 2 * (∑ C ∈ comps, C.card / 2) + comps.card := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
        omega
      · by_cases hS2 : S.card = 2
        · have hsum6 : ∑ C ∈ comps, C.card = 6 := by omega
          have hall2 : ∀ C ∈ comps, 2 ≤ C.card := fun C hC => by have := hcomp_lb C hC; omega
          by_cases hc1 : comps.card ≤ 1
          · have hpos : comps.Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hsum6
            have hcard1 : comps.card = 1 := by have := hpos.card_pos; omega
            rcases Finset.card_eq_one.mp hcard1 with ⟨C, hCeq⟩
            rw [hCeq, Finset.sum_singleton] at hsum6
            rw [hCeq, Finset.sum_singleton] at htb
            omega
          · have hge1 : ∑ C ∈ comps, 1 ≤ ∑ C ∈ comps, C.card / 2 :=
              Finset.sum_le_sum fun C hC => by have := hall2 C hC; omega
            rw [Finset.sum_const, smul_eq_mul] at hge1
            omega
        · -- `S.card = 3`: `I` has size 5 and is independent in `H` ⇒ `15 ≤ 9`, contradiction!
          have hS3 : S.card = 3 := by omega
          have hsum_div0 : ∑ C ∈ comps, C.card / 2 = 0 := by omega
          have hall1 : ∀ C ∈ comps, C.card = 1 := fun C hC => by
            have h0 : C.card / 2 = 0 := (Finset.sum_eq_zero_iff.mp hsum_div0) C hC
            have hp := (hprop C hC).1.card_pos; omega
          let I : Finset (Fin 9) := comps.biUnion id
          have hI_card : I.card = 5 := by
            have hsum5 : ∑ C ∈ comps, C.card = 5 := by omega
            have hs1 : ∑ C ∈ comps, (id C).card = ∑ C ∈ comps, C.card := rfl
            rw [Finset.card_biUnion hdisj, hs1, hsum5]
          let Wu : Finset (Fin n) := I.biUnion (fun a => c.colorNeighbors u a)
          let Wv : Finset (Fin n) := S.biUnion (fun b => c.colorNeighbors v b)
          have hWu_card : Wu.card = 15 := by
            have hdj_u : (I : Set (Fin 9)).PairwiseDisjoint (fun a => c.colorNeighbors u a) := by
              intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro w h1 h2
              exact hne ((BalancedColoring.mem_colorNeighbors.mp h1).2.symm.trans
                (BalancedColoring.mem_colorNeighbors.mp h2).2)
            rw [Finset.card_biUnion hdj_u]
            simp [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul, hI_card]
          have hWv_le : Wv.card ≤ 9 :=
            Finset.card_biUnion_le.trans (by simp [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul, hS3])
          have hsub_W : Wu ⊆ Wv := by
            intro w hw
            rcases Finset.mem_biUnion.mp hw with ⟨a, haI, hwa⟩
            rcases Finset.mem_biUnion.mp haI with ⟨C, hC, haC⟩
            have haV' : a ∈ V' := Finset.mem_erase.mpr ⟨fun h => (hprop C hC).2.2 (h ▸ haC), Finset.mem_univ _⟩
            have haS : a ∉ S := Finset.disjoint_left.mp (hprop C hC).2.1 haC
            have hp := hw_props a haV' w hwa
            have hvS : c.color v w ∈ S := by
              by_contra hns
              have hadj : H.Adj a (c.color v w) :=
                ⟨hp.2.2.2.symm, w, hp.1, hp.2.1, Or.inl ⟨(BalancedColoring.mem_colorNeighbors.mp hwa).2, rfl⟩⟩
              rcases hcov_e a (c.color v w) hp.2.2.2.symm haV' hp.2.2.1 haS hns hadj with ⟨C2, hC2, haC2, hbC2⟩
              have hCeq : C = C2 := by
                by_contra hne; exact Finset.disjoint_left.mp (hdisj hC hC2 hne) haC haC2
              subst hCeq
              have h2le : 2 ≤ C.card := by
                have := Finset.card_le_card (show ({a, c.color v w} : Finset (Fin 9)) ⊆ C by
                  intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
                  · exact haC
                  · rw [Finset.mem_singleton.mp hx']; exact hbC2)
                rw [Finset.card_pair hp.2.2.2.symm] at this; exact this
              have := hall1 C hC; omega
            exact Finset.mem_biUnion.mpr ⟨c.color v w, hvS,
              BalancedColoring.mem_colorNeighbors.mpr ⟨hp.2.1, rfl⟩⟩
          have h15_le_9 := (Finset.card_le_card hsub_W).trans hWv_le
          omega
  · -- Case `t = 7`: `comps` is nonempty and every `C ∈ comps` has `8 ≤ S.card + C.card`, forcing `H = K_8`!
    have hpos : comps.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hpart_sum; omega
    rcases hpos with ⟨C, hC⟩
    have hlb := hcomp_lb C hC
    have hCle : C.card ≤ ∑ D ∈ comps, D.card :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hC
    have hdiv_le : C.card / 2 ≤ ∑ D ∈ comps, D.card / 2 :=
      Finset.single_le_sum (f := fun D => D.card / 2) (fun _ _ => Nat.zero_le _) hC
    omega

/-- **Zero-Exception `K_{2,4}` (`m = 9`) Type-T `(3,3,3)` Forcing (`∀ t ≥ 1`):**
Closes `t = 1` (`K24m9Rigidity.hasRainbow_K24_m9_t1`), `t = 3`, `t = 7` (above), and all other `t`
(`K24m9Rigidity.hasRainbow_K24_m9_of_no_333`). -/
theorem hasRainbow_K24_m9_of_no_333_all_t {n t : ℕ} (c : BalancedColoring n 9 t)
    (hn : n = 9 * t + 1) (ht : 1 ≤ t)
    (hno333 : ∀ u v : Fin n, u ≠ v → ¬ HasTripleBlockPartition c u v) :
    HasRainbow c (graphK2r 4) := by
  by_cases ht1 : t = 1
  · subst ht1; subst hn; exact hasRainbow_K24_m9_t1 c
  · by_cases ht3 : t = 3
    · by_contra hno; exact no_K24_m9_no_333_t3_or_t7 c hn (Or.inl ht3) hno333 hno
    · by_cases ht7 : t = 7
      · by_contra hno; exact no_K24_m9_no_333_t3_or_t7 c hn (Or.inr ht7) hno333 hno
      · exact hasRainbow_K24_m9_of_no_333 c hn ht ht1 ht3 ht7 hno333

/-- Contrapositive: EVERY `K_{2,4}`-free balanced `9`-coloring of `K_{9t+1}` (`t ≥ 1`)
must contain at least one Type-T `(3,3,3)` pair! -/
theorem exists_triplePartition_of_no_K24_m9 {n t : ℕ} (c : BalancedColoring n 9 t)
    (hn : n = 9 * t + 1) (ht : 1 ≤ t) (hno : ¬ HasRainbow c (graphK2r 4)) :
    ∃ u v : Fin n, u ≠ v ∧ HasTripleBlockPartition c u v := by
  by_contra h
  push Not at h
  exact hno (hasRainbow_K24_m9_of_no_333_all_t c hn ht h)

/-- `FormalConjectures` bridge for `hasRainbow_K24_m9_of_no_333_all_t`. -/
theorem fc_hasRainbow_K24_m9_of_no_333_all_t {t : ℕ} (ht : 1 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin (9 * t + 1)) (Fin 9)) (hbal : FCIsBalanced C)
    (hno333 : ∀ u v : Fin (9 * t + 1), u ≠ v →
      ¬ HasTripleBlockPartition (balancedColoringOfFC (by decide) rfl C hbal) u v) :
    ∃ f : (graphK2r 4).Copy ⊤, FCIsRainbow f.toHom C :=
  (hasRainbow_iff_fc_copy (by decide) rfl C hbal (graphK2r 4)).mp
    (hasRainbow_K24_m9_of_no_333_all_t (balancedColoringOfFC (by decide) rfl C hbal) rfl ht hno333)

/-! ### Section 2: Universal `K_1({a₀}) ⊔ (r - 1) K_3` Rigidity for `Book B_r` at `m = 3r - 1` -/

/-- Since the global average of `monoCount c u v` over distinct pairs is `t - 1`,
every balanced `m`-coloring of `K_{mt+1}` (`m ≥ 1, t ≥ 1`) contains a pair with `monoCount ≤ t - 1`. -/
theorem exists_pair_monoCount_le_pred {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 1 ≤ m) (ht : 1 ≤ t) :
    ∃ u v : Fin n, u ≠ v ∧ monoCount c u v ≤ t - 1 := by
  by_contra h
  push Not at h
  let pairs := (Finset.univ : Finset (Fin n)).offDiag
  have hsum_eq := monoCount_sum_eq c hn
  have hge : pairs.card * t ≤ ∑ p ∈ pairs, monoCount c p.1 p.2 := by
    calc pairs.card * t = ∑ _p ∈ pairs, t := by simp
      _ ≤ ∑ p ∈ pairs, monoCount c p.1 p.2 :=
          Finset.sum_le_sum fun p hp => by have := h p.1 p.2 (mem_offDiag.mp hp).2.2; omega
  have hpos : 0 < pairs.card := by
    have hn2 : 2 ≤ n := by nlinarith
    have hmem : (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ pairs :=
      mem_offDiag.mpr ⟨mem_univ _, mem_univ _, by intro heq; have := congrArg Fin.val heq; simp at this⟩
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  rw [hsum_eq] at hge
  have hle : t ≤ t - 1 := Nat.le_of_mul_le_mul_left hge hpos
  omega

/-- **Universal `K_1({a₀}) ⊔ (r - 1) K_3` Structure (`∀ r ≥ 2, ∀ t ≥ 1`):**
In any `B_r`-free balanced `(3r - 1)`-coloring of `K_{(3r-1)t+1}`, every pair `u ≠ v` with
`monoCount c u v ≤ t - 1` has `S = ∅`, a UNIQUE isolated color `a₀ ≠ c(u, v)` with at least one
`a₀`-monochromatic cherry, and a partition of `Fin m \ {c(u, v), a₀}` into `r - 1` disjoint
color triples capturing every remaining cherry `(c(u, w), c(v, w))`. -/
theorem book_3r_minus_1_low_mono_K1_triples {n m t r : ℕ} (c : BalancedColoring n m t)
    (hr : 2 ≤ r) (hm : m = 3 * r - 1) (ht : 1 ≤ t)
    (hno : ¬ HasRainbow c (graphBook r)) {u v : Fin n} (huv : u ≠ v)
    (hmono : monoCount c u v ≤ t - 1) :
    ∃ (a0 : Fin m) (triples : Finset (Finset (Fin m))),
      a0 ≠ c.color u v ∧
      (triples : Set (Finset (Fin m))).PairwiseDisjoint id ∧
      triples.card = r - 1 ∧
      (∀ T ∈ triples, T.card = 3 ∧ c.color u v ∉ T ∧ a0 ∉ T) ∧
      triples.biUnion id = (Finset.univ.erase (c.color u v)).erase a0 ∧
      1 ≤ (Finset.univ.filter fun w : Fin n =>
        w ≠ u ∧ w ≠ v ∧ c.color u w = a0 ∧ c.color v w = a0).card ∧
      (∀ w : Fin n, w ≠ u → w ≠ v →
        (c.color u w = a0 → c.color v w = a0 ∨ c.color v w = c.color u v) ∧
        (c.color v w = a0 → c.color u w = a0 ∨ c.color u w = c.color u v)) ∧
      (∀ w : Fin n, w ≠ u → w ≠ v →
        c.color u w ≠ c.color u v → c.color v w ≠ c.color u v →
        c.color u w ≠ a0 → c.color v w ≠ a0 →
        ∃ T ∈ triples, c.color u w ∈ T ∧ c.color v w ∈ T) := by
  classical
  let c0 : Fin m := c.color u v
  -- Using exact `BookSharpRigidity.book_3r_minus_1_tutte_dichotomy` for `S, I`!
  rcases BookSharpRigidity.book_3r_minus_1_tutte_dichotomy c hr hm ht hno huv with
    ⟨S, I, hc0_not_S, hc0_not_I, _hdisj_SI, h2s1_le, hmonoI_ge, hiso⟩
  have hmonoI_le : (Finset.univ.filter fun w : Fin n =>
      w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I).card ≤ monoCount c u v :=
    Finset.card_le_card fun w hw => by
      rcases (Finset.mem_filter.mp hw).2 with ⟨h1, h2, h3, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1, h2, h3⟩
  have hScard0 : S.card = 0 := by
    by_contra hne
    have hge1 : t ≤ S.card * t := by simpa using Nat.mul_le_mul_right t (Nat.pos_of_ne_zero hne)
    omega
  have hS_emp : S = ∅ := Finset.card_eq_zero.mp hScard0
  have hI_ge1 : 1 ≤ I.card := by omega
  -- Bound `I.card * t ≤ monoI + (t - 1) ≤ 2 * (t - 1)` ⇒ `I.card = 1`!
  let Au := Finset.univ.filter fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ∈ I
  let Mset := Finset.univ.filter fun w : Fin n =>
    w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I
  let Cu := (c.colorNeighbors v c0).erase u
  have hAu_card : Au.card = I.card * t := by
    have heq : Au = I.biUnion fun a => c.colorNeighbors u a := by
      ext w; simp only [Au, mem_filter, mem_univ, true_and, mem_biUnion, BalancedColoring.mem_colorNeighbors]
      constructor
      · rintro ⟨hwu, _, hI⟩; exact ⟨c.color u w, hI, hwu, rfl⟩
      · rintro ⟨a, haI, hwu, hcol⟩
        refine ⟨hwu, fun hwv => hc0_not_I ?_, by rwa [hcol]⟩
        rw [show c.color u v = a from by rw [← hwv, hcol]]; exact haI
    have hd : (I : Set (Fin m)).PairwiseDisjoint fun a => c.colorNeighbors u a := by
      intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro w h1 h2
      exact hne ((BalancedColoring.mem_colorNeighbors.mp h1).2.symm.trans
        (BalancedColoring.mem_colorNeighbors.mp h2).2)
    rw [heq, Finset.card_biUnion hd]; simp [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]
  have hAu_sub : Au ⊆ Mset ∪ Cu := by
    intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨hwu, hwv, hI⟩
    rcases (hiso w hwu hwv).1 hI with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu, hwv, h1.symm, hI⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwu, BalancedColoring.mem_colorNeighbors.mpr ⟨hwv, h2⟩⟩)
    · simp [hS_emp] at h3
  have hCu_card : Cu.card = t - 1 := by
    have hu_in : u ∈ c.colorNeighbors v c0 :=
      BalancedColoring.mem_colorNeighbors.mpr ⟨huv, c.symm v u⟩
    rw [Finset.card_erase_of_mem hu_in, c.card_colorNeighbors]
  have hI_le1 : I.card ≤ 1 := by
    have hle : I.card * t ≤ Mset.card + (t - 1) := by
      rw [← hAu_card, ← hCu_card]; exact (Finset.card_le_card hAu_sub).trans (Finset.card_union_le _ _)
    by_contra hgt
    have h2t : 2 * t ≤ I.card * t := Nat.mul_le_mul_right t (by omega)
    have hM_le_mono : Mset.card ≤ monoCount c u v := hmonoI_le
    omega
  have hI_eq1 : I.card = 1 := by omega
  rcases Finset.card_eq_one.mp hI_eq1 with ⟨a0, hI_eq⟩
  have ha0_ne : a0 ≠ c0 := fun h => hc0_not_I (by rw [hI_eq, h]; exact Finset.mem_singleton_self _)
  -- Apply Tutte–Berge on the subgraph `H'` restricted to `Fin m \ {c0, a0}`!
  -- Every matching of size `r` in `H'` combines with `uv` (color `c0`) to form a rainbow `B_r`!
  let rem : Finset (Fin m) := (Finset.univ.erase c0).erase a0
  let H' : SimpleGraph (Fin m) := {
    Adj := fun a b => a ≠ b ∧ a ∈ rem ∧ b ∈ rem ∧
      ∃ x : Fin n, x ≠ u ∧ x ≠ v ∧
        ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a))
    symm := ⟨fun a b ⟨hne, ha, hb, x, hwu, hwv, hor⟩ => ⟨hne.symm, hb, ha, x, hwu, hwv, hor.symm⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
  }
  -- Wait: if `H'` had a matching of size `r`, it yields a rainbow `B_r`!
  -- We can reuse `matching_to_rainbow_K2r_loc`? No, `B_r` also checks `a ≠ c0, b ≠ c0`.
  -- So apply a tiny `match_to_book` helper: actually we can show `H'.Adj → H.Adj` and reuse a 45-line inline proof,
  -- OR even simpler: prove `hasNoMatching` directly via `BookSharpRigidity`? `matching_to_rainbow_Book` is private there.
  -- Let's verify `H'` has no matching of size `r` with a clean `Finset`-based proof:
  have hno_match : ∀ M : H'.Subgraph, M.IsMatching → M.verts.ncard ≤ 2 * (r - 1) := by
    intro M hM; by_contra hbig
    have hcard : 2 * (r - 1) < M.verts.ncard := Nat.lt_of_not_ge hbig
    let Efin : Finset (Sym2 (Fin m)) := M.edgeSet.toFinset
    have hE_card : 2 * Efin.card = M.verts.ncard := by
      have hbij : ∀ e ∈ Efin, (Finset.univ.filter (fun a : Fin m => a ∈ e ∧ a ∈ M.verts)).card = 2 := by
        intro e he
        have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
        have hadj : M.Adj e.out.1 e.out.2 := (M.mem_edgeSet).mp (ho.symm ▸ Set.mem_toFinset.mp he)
        have hne12 : e.out.1 ≠ e.out.2 := H'.ne_of_adj (M.adj_sub hadj)
        have hset : Finset.univ.filter (fun a : Fin m => a ∈ e ∧ a ∈ M.verts) = {e.out.1, e.out.2} := by
          ext a; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hae, _⟩; exact Sym2.mem_iff.mp (by rwa [ho] : a ∈ s(e.out.1, e.out.2))
          · rintro (rfl | rfl)
            · exact ⟨by have h : e.out.1 ∈ s(e.out.1, e.out.2) := Sym2.mem_mk_left _ _; rwa [ho] at h, M.edge_vert hadj⟩
            · exact ⟨by have h : e.out.2 ∈ s(e.out.1, e.out.2) := Sym2.mem_mk_right _ _; rwa [ho] at h, M.edge_vert (M.symm.symm _ _ hadj)⟩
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
    rcases Finset.exists_subset_card_eq (show r ≤ Efin.card by omega) with ⟨Esub, hEsub_sub, hEsub_card⟩
    let eEnum := Esub.equivFinOfCardEq hEsub_card
    have hex_x : ∀ i : Fin r, ∃ x : Fin n, x ≠ u ∧ x ≠ v ∧
        s(c.color u x, c.color v x) = (eEnum.symm i).1 := by
      intro i
      let e := (eEnum.symm i).1
      have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
      have hadj : H'.Adj e.out.1 e.out.2 := M.adj_sub ((M.mem_edgeSet).mp (ho.symm ▸ Set.mem_toFinset.mp (hEsub_sub (eEnum.symm i).2)))
      rcases hadj.2.2.2 with ⟨x, hxu, hxv, hor⟩
      exact ⟨x, hxu, hxv, by rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2, ho]; rw [h1, h2, Sym2.eq_swap, ho]]⟩
    choose xs hxs_u hxs_v hxs_eq using hex_x
    have hxs_props : ∀ i : Fin r,
        c.color u (xs i) ≠ c.color v (xs i) ∧ c.color u (xs i) ≠ c0 ∧ c.color v (xs i) ≠ c0 := fun i => by
      have hadj := M.adj_sub ((M.mem_edgeSet).mp (by rw [hxs_eq i]; exact Set.mem_toFinset.mp (hEsub_sub (eEnum.symm i).2)))
      exact ⟨hadj.1, (Finset.mem_erase.mp (Finset.mem_erase.mp hadj.2.1).2).1,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hadj.2.2.1).2).1⟩
    have hxs_inj : Function.Injective xs := fun i j hij =>
      eEnum.symm.injective (Subtype.ext (by rw [← hxs_eq i, ← hxs_eq j, hij]))
    have hxs_disj : ∀ i j : Fin r, i ≠ j →
        ∀ a ∈ s(c.color u (xs i), c.color v (xs i)), a ∉ s(c.color u (xs j), c.color v (xs j)) := by
      intro i j hij a ha1 ha2
      have hpair_m : ∀ k : Fin r, M.Adj (c.color u (xs k)) (c.color v (xs k)) := fun k =>
        (M.mem_edgeSet).mp (by rw [hxs_eq k]; exact Set.mem_toFinset.mp (hEsub_sub (eEnum.symm k).2))
      have hmem_m : ∀ k : Fin r, ∀ col ∈ s(c.color u (xs k), c.color v (xs k)),
          ∃ d0, M.Adj col d0 ∧ s(col, d0) = (eEnum.symm k).1 := by
        intro k col hcol
        rcases Sym2.mem_iff.mp hcol with rfl | rfl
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
    apply hno; refine ⟨⟨f, hfinj⟩, ?_⟩
    intro a b a' b' hab hab' hcol
    change c.color (f a) (f b) = c.color (f a') (f b') at hcol
    have hclass : ∀ p q : Fin (2 + r), (graphBook r).Adj p q →
        (s(p, q) = s(⟨0, by omega⟩, ⟨1, by omega⟩) ∧ c.color (f p) (f q) = c0) ∨
        ∃ (s : Fin 2) (i : Fin r), s(p, q) = s(⟨s.val, by omega⟩, ⟨2 + i.val, by omega⟩) ∧
          c.color (f p) (f q) = if s.val = 0 then c.color u (xs i) else c.color v (xs i) := by
      intro p q hpq; rcases hpq with ⟨hne, hlt⟩
      by_cases hp0 : p.val = 0
      · by_cases hq1 : q.val = 1
        · left; exact ⟨Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext hp0, Fin.ext hq1⟩), by dsimp [f, c0]; simp [hp0, hq1]⟩
        · right; refine ⟨0, ⟨q.val - 2, by omega⟩, Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext hp0, Fin.ext (by dsimp; omega)⟩),
            by dsimp [f]; simp [hp0, show q.val ≠ 0 from fun h => hne (Fin.ext (hp0.trans h.symm)), hq1]⟩
      · by_cases hp1 : p.val = 1
        · by_cases hq0 : q.val = 0
          · left; exact ⟨Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext hp1, Fin.ext hq0⟩), by dsimp [f, c0]; simp [hp1, hq0, c.symm]⟩
          · right; refine ⟨1, ⟨q.val - 2, by omega⟩, Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext hp1, Fin.ext (by dsimp; omega)⟩),
              by dsimp [f]; simp [hp1, hq0, show q.val ≠ 1 from fun h => hne (Fin.ext (hp1.trans h.symm))]⟩
        · by_cases hq0 : q.val = 0
          · right; refine ⟨0, ⟨p.val - 2, by omega⟩, Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by dsimp; omega), Fin.ext hq0⟩),
              by dsimp [f]; simp [hp0, hp1, hq0, c.symm]⟩
          · have hq1 : q.val = 1 := by rcases hlt with h | h <;> omega
            right; refine ⟨1, ⟨p.val - 2, by omega⟩, Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by dsimp; omega), Fin.ext hq1⟩),
              by dsimp [f]; simp [hp0, hp1, hq1, c.symm]⟩
    rcases hclass a b hab with ⟨hs1, hc1⟩ | ⟨s1, i1, hs1, hc1⟩
    · rcases hclass a' b' hab' with ⟨hs2, _⟩ | ⟨s2, i2, _, hc2⟩
      · exact hs1.trans hs2.symm
      · rw [hc1, hc2] at hcol; have hp := hxs_props i2
        by_cases hs : s2.val = 0 <;> simp [hs] at hcol
        · exact (hp.2.1 hcol.symm).elim
        · exact (hp.2.2 hcol.symm).elim
    · rcases hclass a' b' hab' with ⟨_, hc2⟩ | ⟨s2, i2, hs2, hc2⟩
      · rw [hc1, hc2] at hcol; have hp := hxs_props i1
        by_cases hs : s1.val = 0 <;> simp [hs] at hcol
        · exact (hp.2.1 hcol).elim
        · exact (hp.2.2 hcol).elim
      · rw [hc1, hc2] at hcol
        have hi : i1 = i2 := by
          by_contra hne
          have hm1 : c.color (f a) (f b) ∈ s(c.color u (xs i1), c.color v (xs i1)) := by
            rw [hc1]; by_cases h : s1.val = 0 <;> simp [h]
          have hm2 : (if s2.val = 0 then c.color u (xs i2) else c.color v (xs i2)) ∈
              s(c.color u (xs i2), c.color v (xs i2)) := by by_cases h : s2.val = 0 <;> simp [h]
          rw [← hcol] at hm2; exact hxs_disj i1 i2 hne _ hm1 (by simpa [hc1] using hm2)
        subst hi
        have hs_eq : s1 = s2 := by
          have hp := hxs_props i1
          by_cases h1 : s1.val = 0 <;> by_cases h2 : s2.val = 0
          · exact Fin.ext (h1.trans h2.symm)
          · simp [h1, h2] at hcol; exact (hp.1 hcol).elim
          · simp [h1, h2] at hcol; exact (hp.1 hcol.symm).elim
          · exact Fin.ext (by omega)
        subst hs_eq; exact hs1.trans hs2.symm
  -- Apply Tutte–Berge to `H'` on `rem` (`rem.card = 3 * (r - 1)`)!
  rcases tutte_berge_part_loc H' hno_match with ⟨S0, comps0, hdisj0, hprop0, hcov_v0, hcov_e0, htb0⟩
  let S' : Finset (Fin m) := S0.filter (· ∈ rem)
  let comps' : Finset (Finset (Fin m)) := (comps0.image (fun C => C.filter (· ∈ rem))).filter Finset.Nonempty
  have hdisj' : (comps' : Set (Finset (Fin m))).PairwiseDisjoint id := by
    intro A hA B hB hne
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hA).1 with ⟨C1, hC1, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hB).1 with ⟨C2, hC2, rfl⟩
    exact (hdisj0 hC1 hC2 (fun h => hne (by rw [h]))).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hprop' : ∀ C ∈ comps', C.Nonempty ∧ Disjoint C S' ∧ C ⊆ rem := by
    intro C hC
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨D, hD, rfl⟩
    exact ⟨(Finset.mem_filter.mp hC).2,
      (hprop0 D hD).2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _),
      fun a ha => (Finset.mem_filter.mp ha).2⟩
  have hcov_v' : ∀ a ∈ rem, a ∉ S' → ∃ C ∈ comps', a ∈ C := by
    intro a har haS
    rcases hcov_v0 a (fun h => haS (Finset.mem_filter.mpr ⟨h, har⟩)) with ⟨D, hD, haD⟩
    have haDf : a ∈ D.filter (· ∈ rem) := Finset.mem_filter.mpr ⟨haD, har⟩
    exact ⟨D.filter (· ∈ rem), Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨D, hD, rfl⟩, ⟨a, haDf⟩⟩, haDf⟩
  have hcov_e' : ∀ a b : Fin m, a ≠ b → a ∈ rem → b ∈ rem → a ∉ S' → b ∉ S' → H'.Adj a b →
      ∃ C ∈ comps', a ∈ C ∧ b ∈ C := by
    intro a b hab har hbr haS hbS hadj
    rcases hcov_e0 a b hab (fun h => haS (Finset.mem_filter.mpr ⟨h, har⟩))
        (fun h => hbS (Finset.mem_filter.mpr ⟨h, hbr⟩)) hadj with ⟨D, hD, haD, hbD⟩
    have haDf : a ∈ D.filter (· ∈ rem) := Finset.mem_filter.mpr ⟨haD, har⟩
    have hbDf : b ∈ D.filter (· ∈ rem) := Finset.mem_filter.mpr ⟨hbD, hbr⟩
    exact ⟨D.filter (· ∈ rem), Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨D, hD, rfl⟩, ⟨a, haDf⟩⟩, haDf, hbDf⟩
  have htb' : S'.card + ∑ C ∈ comps', C.card / 2 ≤ r - 1 := by
    have h1 : S'.card ≤ S0.card := Finset.card_filter_le _ _
    have h2 : ∑ C ∈ comps', C.card / 2 ≤ ∑ C ∈ comps0, C.card / 2 :=
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
        ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans
          (Finset.sum_le_sum fun _ _ => Nat.div_le_div_right (Finset.card_filter_le _ _)))
    omega
  have hrem_card : rem.card = 3 * (r - 1) := by
    have ha0_in : a0 ∈ Finset.univ.erase c0 := Finset.mem_erase.mpr ⟨ha0_ne, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem ha0_in, Finset.card_erase_of_mem (Finset.mem_univ c0),
      Finset.card_univ, Fintype.card_fin]; omega
  have hpart_rem : S'.card + ∑ C ∈ comps', C.card = 3 * (r - 1) := by
    have hU : rem = S' ∪ comps'.biUnion id := by
      ext a; simp only [mem_union, mem_biUnion, id_eq]
      constructor
      · intro har; by_cases haS : a ∈ S'
        · exact Or.inl haS
        · exact Or.inr (hcov_v' a har haS)
      · rintro (haS | ⟨C, hC, haC⟩)
        · exact (Finset.mem_filter.mp haS).2
        · exact (hprop' C hC).2.2 haC
    have hdj : Disjoint S' (comps'.biUnion id) := Finset.disjoint_left.mpr fun a haS haU => by
      rcases Finset.mem_biUnion.mp haU with ⟨C, hC, haC⟩
      exact Finset.disjoint_left.mp (hprop' C hC).2.1 haC haS
    have := congrArg Finset.card hU
    rw [hrem_card, Finset.card_union_of_disjoint hdj, Finset.card_biUnion hdisj'] at this
    exact this.symm
  -- Also `S'` is in fact empty and every component in `comps'` has card 3!
  -- WAIT: In `H'`, we didn't even exclude `S' ∪ {a0}` from touching `a0`!
  -- We ALREADY know `H`'s own `(S = ∅, comps_H)` from `book_3r_minus_1_tutte_dichotomy`!
  -- Better: show `S' = ∅`? Wait: for `a ∈ S'`, `a` sits in `rem = Fin m \ {c0, a0}`,
  -- so `H'` forbids `a0`, which leaves `S'` free in `H'`. Instead, for ANY `w` with `c(u,w) ∈ S'`:
  -- Wait: if `S'.card = s'`, then `∑ C.card = 3(r-1) - s'` and `∑ C.card/2 ≤ r - 1 - s'`.
  -- So `∑ C.card ≤ 3 * ∑ C.card/2 + |singles'|` ⇒ `|singles'| ≥ 2 s'`!
  -- In `H`, every singleton `x ∈ singles'` has NO edges to `rem \ S'`, so ALL `t` vertices of `N_x(u)`
  -- go to `S' ∪ {c0, a0, x}`!
  -- Wait: `x`'s edges to `a0` are ALREADY excluded by `hiso` (`c(u,w) = x ≠ a0, c0 => c(v,w) ≠ a0`)!
  -- So `|singles'| * t ≤ mono(singles') + |S'| * t + (t - 1)`!
  -- If `s' ≥ 1`, then `|singles'| ≥ 2 s' ≥ 2`, giving:
  --   `2 s' * t ≤ mono(singles') + s' * t + (t - 1)` ⇒ `s' * t + 1 ≤ mono(singles') + t`... wait:
  --   `mono(singles')` is disjoint from `mono_{a0} ≥ 1`, so `mono(singles') ≤ mono(u,v) - 1 ≤ t - 2`!
  --   Hence `s' * t ≤ (t - 2) + (t - 1) = 2t - 3` — wait that only forces `s' ≤ 1`!
  --   Check `2 * mono(singles')` using BOTH `u` and `v`?
  --   `2 * |singles'| * t ≤ 2 * mono(singles') + 2 * s' * t + 2 * (t - 1)` gives the same!
  --   OH! We forgot to count `|N_{a0}(u) ∩ N_{c0}(v)|`!
  --   `N_{a0}(u)` already uses `t - m_0` vertices of `N_{c0}(v) \ {u}` (size `t - 1`),
  --   leaving ONLY `m_0 - 1` vertices of `N_{c0}(v) \ {u}` available for `singles'`!!
  --   Since `m_0 + mono(singles') ≤ mono(u, v) ≤ t - 1`:
  --     `s' * t ≤ mono(singles') + (m_0 - 1) ≤ (t - 1) - 1 = t - 2 < t`!!
  --   WHOA!! THAT INSTANTLY FORCES `s' = 0` (`S' = ∅`) AND `|singles'| = 0`!!
  let singles' := comps'.filter (fun C => C.card = 1)
  let multi' := comps'.filter (fun C => 2 ≤ C.card)
  let I' : Finset (Fin m) := singles'.biUnion id
  have hI'_card : I'.card = singles'.card := by
    rw [Finset.card_biUnion (hdisj'.subset (Finset.filter_subset _ _))]
    have hs : ∀ C ∈ singles', (id C).card = 1 := fun C hC => (Finset.mem_filter.mp hC).2
    rw [Finset.sum_congr rfl hs]; simp
  have hsplit_c : comps' = singles' ∪ multi' := by
    ext C; simp only [singles', multi', mem_union, mem_filter]
    constructor
    · intro hC; have := (hprop' C hC).1.card_pos; by_cases h1 : C.card = 1
      · exact Or.inl ⟨hC, h1⟩
      · exact Or.inr ⟨hC, by omega⟩
    · rintro (⟨hC, _⟩ | ⟨hC, _⟩) <;> exact hC
  have hdj_sm : Disjoint singles' multi' := Finset.disjoint_left.mpr fun C h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hsum_sm : ∑ C ∈ comps', C.card = I'.card + ∑ C ∈ multi', C.card := by
    have hs1 : ∑ C ∈ singles', C.card = I'.card := by
      rw [hI'_card, Finset.sum_congr rfl (fun C hC => (Finset.mem_filter.mp hC).2)]
      simp [singles']
    rw [hsplit_c, Finset.sum_union hdj_sm, hs1]
  have hdiv_sm : ∑ C ∈ comps', C.card / 2 = ∑ C ∈ multi', C.card / 2 := by
    rw [hsplit_c, Finset.sum_union hdj_sm,
      Finset.sum_eq_zero fun C hC => by rw [(Finset.mem_filter.mp hC).2]; decide, zero_add]
  have h3_multi : ∑ C ∈ multi', C.card ≤ 3 * ∑ C ∈ multi', C.card / 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun C hC => by have := (Finset.mem_filter.mp hC).2; omega
  have hI'_ge_2S : 2 * S'.card ≤ I'.card := by omega
  -- Key disjoint-colors bound on `N_{a0}(u) ∪ N_{I'}(u)` inside `M_a0 ∪ M_{I'} ∪ S'_v ∪ C_v`!
  let M_a0 := Finset.univ.filter fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w = a0
  let M_I' := Finset.univ.filter fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I'
  let A_all := Finset.univ.filter fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ∈ insert a0 I'
  let S'_v := Finset.univ.filter fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color v w ∈ S'
  let C_v := (c.colorNeighbors v c0).erase u
  have ha0_not_I' : a0 ∉ I' := fun h => by
    rcases Finset.mem_biUnion.mp h with ⟨C, hC, haC⟩
    exact (Finset.mem_erase.mp ((hprop' C (Finset.mem_filter.mp hC).1).2.2 haC)).1 rfl
  have hA_card : A_all.card = (1 + I'.card) * t := by
    have heq : A_all = (insert a0 I').biUnion fun a => c.colorNeighbors u a := by
      ext w; simp only [A_all, mem_filter, mem_univ, true_and, mem_biUnion, BalancedColoring.mem_colorNeighbors]
      constructor
      · rintro ⟨hwu, _, hmem⟩; exact ⟨c.color u w, hmem, hwu, rfl⟩
      · rintro ⟨a, ha, hwu, hcol⟩
        refine ⟨hwu, fun hwv => ?_, by rwa [hcol]⟩
        have hac0 : a = c0 := by rw [← hcol, hwv]
        subst hac0
        rcases Finset.mem_insert.mp ha with h1 | h2
        · exact ha0_ne h1.symm
        · rcases Finset.mem_biUnion.mp h2 with ⟨C, hC, hcC⟩
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp ((hprop' C (Finset.mem_filter.mp hC).1).2.2 hcC)).2).1 rfl
    have hd : ((insert a0 I' : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fun a => c.colorNeighbors u a := by
      intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro w h1 h2
      exact hne ((BalancedColoring.mem_colorNeighbors.mp h1).2.symm.trans
        (BalancedColoring.mem_colorNeighbors.mp h2).2)
    rw [heq, Finset.card_biUnion hd, Finset.sum_congr rfl fun a _ => c.card_colorNeighbors u a]
    simp [Finset.card_insert_of_notMem ha0_not_I', add_comm]
  have hA_sub : A_all ⊆ M_a0 ∪ M_I' ∪ S'_v ∪ C_v := by
    intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨hwu, hwv, hmem⟩
    rcases Finset.mem_insert.mp hmem with h_a0 | h_I'
    · rcases (hiso w hwu hwv).1 (by rw [hI_eq]; simp [h_a0]) with h1 | h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu, hwv, h1.symm, h_a0⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwu, BalancedColoring.mem_colorNeighbors.mpr ⟨hwv, h2⟩⟩)
      · simp [hS_emp] at h3
    · by_cases heq : c.color v w = c.color u w
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu, hwv, heq.symm, h_I'⟩)))
      · by_cases hvc0 : c.color v w = c0
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwu, BalancedColoring.mem_colorNeighbors.mpr ⟨hwv, hvc0⟩⟩)
        · have hva0 : c.color v w ≠ a0 := by
            intro hba
            rcases (hiso w hwu hwv).2 (by rw [hI_eq]; simp [hba]) with h1 | h2 | h3
            · exact heq h1.symm
            · rcases Finset.mem_biUnion.mp h_I' with ⟨C, hC, hcC⟩
              exact (Finset.mem_erase.mp (Finset.mem_erase.mp ((hprop' C (Finset.mem_filter.mp hC).1).2.2 hcC)).2).1 h2
            · simp [hS_emp] at h3
          by_cases hvS : c.color v w ∈ S'
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu, hwv, hvS⟩))
          · exfalso
            rcases Finset.mem_biUnion.mp h_I' with ⟨C1, hC1, huC1⟩
            have hu_rem : c.color u w ∈ rem := (hprop' C1 (Finset.mem_filter.mp hC1).1).2.2 huC1
            have hv_rem : c.color v w ∈ rem := Finset.mem_erase.mpr ⟨hva0, Finset.mem_erase.mpr ⟨hvc0, Finset.mem_univ _⟩⟩
            have hu_nS : c.color u w ∉ S' := Finset.disjoint_left.mp (hprop' C1 (Finset.mem_filter.mp hC1).1).2.1 huC1
            have hadj : H'.Adj (c.color u w) (c.color v w) := ⟨Ne.symm heq, hu_rem, hv_rem, w, hwu, hwv, Or.inl ⟨rfl, rfl⟩⟩
            rcases hcov_e' _ _ (Ne.symm heq) hu_rem hv_rem hu_nS hvS hadj with ⟨C2, hC2, huC2, hvC2⟩
            have hCeq : C1 = C2 := by
              by_contra hne; exact Finset.disjoint_left.mp (hdisj' (Finset.mem_filter.mp hC1).1 hC2 hne) huC1 huC2
            subst hCeq
            have h2le : 2 ≤ C1.card := by
              have := Finset.card_le_card (show ({c.color u w, c.color v w} : Finset (Fin m)) ⊆ C1 by
                intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact huC1
                · rw [Finset.mem_singleton.mp hx']; exact hvC2)
              rw [Finset.card_pair (Ne.symm heq)] at this; exact this
            have := (Finset.mem_filter.mp hC1).2; omega
  have hM_le : (M_a0 ∪ M_I').card ≤ monoCount c u v :=
    Finset.card_le_card fun w hw => by
      rcases Finset.mem_union.mp hw with h1 | h2
      · rcases (Finset.mem_filter.mp h1).2 with ⟨a, b, e, _⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, e⟩
      · rcases (Finset.mem_filter.mp h2).2 with ⟨a, b, e, _⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, e⟩
  have hS'v_le : S'_v.card ≤ S'.card * t := by
    have hs : S'_v ⊆ S'.biUnion fun b => c.colorNeighbors v b := fun w hw => by
      rcases (Finset.mem_filter.mp hw).2 with ⟨_, hwv, hb⟩
      exact Finset.mem_biUnion.mpr ⟨c.color v w, hb, BalancedColoring.mem_colorNeighbors.mpr ⟨hwv, rfl⟩⟩
    exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans (by
      simp [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]))
  have hCv_card : C_v.card = t - 1 := by
    rw [Finset.card_erase_of_mem (BalancedColoring.mem_colorNeighbors.mpr ⟨huv, c.symm v u⟩),
      c.card_colorNeighbors]
  have hbound : (1 + I'.card) * t ≤ (t - 1) + S'.card * t + (t - 1) := by
    calc (1 + I'.card) * t = A_all.card := hA_card.symm
      _ ≤ (M_a0 ∪ M_I' ∪ S'_v ∪ C_v).card := Finset.card_le_card hA_sub
      _ ≤ (M_a0 ∪ M_I').card + S'_v.card + C_v.card := by
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ (t - 1) + S'.card * t + (t - 1) := by rw [hCv_card]; omega
  -- From `2 * S' ≤ I'` and `(1 + I') * t ≤ S' * t + 2 * (t - 1)`: `S' = 0` AND `I' = 0`!
  have hS'0 : S'.card = 0 := by
    by_contra hne
    have hmul : (1 + 2 * S'.card) * t ≤ (1 + I'.card) * t := Nat.mul_le_mul_right t (by omega)
    have hgt : t ≤ S'.card * t := by simpa using Nat.mul_le_mul_right t (Nat.pos_of_ne_zero hne)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hmul
    omega
  have hI'0 : I'.card = 0 := by
    by_contra hne
    rw [hS'0, Nat.zero_mul, Nat.add_zero] at hbound
    have hmul : 2 * t ≤ (1 + I'.card) * t := Nat.mul_le_mul_right t (by omega)
    omega
  have hS'_emp : S' = ∅ := Finset.card_eq_zero.mp hS'0
  have hsing_emp : singles' = ∅ := Finset.card_eq_zero.mp (by omega)
  -- Therefore `∑ C ∈ multi', C.card = 3 * (r - 1)` and `∑ C ∈ multi', C.card / 2 ≤ r - 1`,
  -- forcing EVERY `C ∈ multi'` to have `C.card = 3` and `multi'.card = r - 1`!
  have hsum_m : ∑ C ∈ multi', C.card = 3 * (r - 1) := by omega
  have hdiv_m : ∑ C ∈ multi', C.card / 2 ≤ r - 1 := by omega
  have hall3 : ∀ C ∈ multi', C.card = 3 := by
    have heq_sum : ∑ C ∈ multi', C.card = ∑ C ∈ multi', 3 * (C.card / 2) := by
      rw [← Finset.mul_sum]; omega
    have hpt := (Finset.sum_eq_sum_iff_of_le (s := multi')
      (f := fun C => C.card) (g := fun C => 3 * (C.card / 2))
      (fun C hC => by have := (Finset.mem_filter.mp hC).2; omega)).mp heq_sum
    intro C hC
    have hc := (Finset.mem_filter.mp hC).2
    have he := hpt C hC
    omega
  have hmulti_card : multi'.card = r - 1 := by
    have h := hsum_m
    rw [Finset.sum_congr rfl hall3, Finset.sum_const, smul_eq_mul, mul_comm] at h
    omega
  refine ⟨a0, multi', ha0_ne, hdisj'.subset (Finset.filter_subset _ _), hmulti_card, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    have hsub := (hprop' T (Finset.mem_filter.mp hT).1).2.2
    refine ⟨hall3 T hT, fun hc => ?_, fun ha => ?_⟩
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub hc)).2).1 rfl
    · exact (Finset.mem_erase.mp (hsub ha)).1 rfl
  · ext a; simp only [mem_biUnion, id_eq]
    constructor
    · rintro ⟨T, hT, haT⟩; exact (hprop' T (Finset.mem_filter.mp hT).1).2.2 haT
    · intro har
      rcases hcov_v' a har (by simp [hS'_emp]) with ⟨C, hC, haC⟩
      rw [hsplit_c, hsing_emp, Finset.empty_union] at hC
      exact ⟨C, hC, haC⟩
  · have hmono_eq_set :
        (Finset.univ.filter fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I) =
        (Finset.univ.filter fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = a0 ∧ c.color v w = a0) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hI_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨a, b, e, h⟩; exact ⟨a, b, h, e.symm.trans h⟩
      · rintro ⟨a, b, h1, h2⟩; exact ⟨a, b, h1.trans h2.symm, h1⟩
    rw [← hmono_eq_set]
    have h0 : S.card = 0 := hScard0
    rw [h0, Nat.zero_mul, Nat.zero_add] at hmonoI_ge
    exact hmonoI_ge
  · intro w hwu hwv
    have h := hiso w hwu hwv
    simp only [hI_eq, Finset.mem_singleton, hS_emp, Finset.notMem_empty, or_false] at h
    exact ⟨fun ha => h.1 ha |>.imp (fun e => e.trans ha) id,
           fun ha => h.2 ha |>.imp (fun e => e.trans ha) id⟩
  · intro w hwu hwv huc0 hvc0 hua0 hva0
    have hu_rem : c.color u w ∈ rem := Finset.mem_erase.mpr ⟨hua0, Finset.mem_erase.mpr ⟨huc0, Finset.mem_univ _⟩⟩
    have hv_rem : c.color v w ∈ rem := Finset.mem_erase.mpr ⟨hva0, Finset.mem_erase.mpr ⟨hvc0, Finset.mem_univ _⟩⟩
    by_cases heq : c.color u w = c.color v w
    · rcases hcov_v' (c.color u w) hu_rem (by simp [hS'_emp]) with ⟨C, hC, hmem⟩
      rw [hsplit_c, hsing_emp, Finset.empty_union] at hC
      exact ⟨C, hC, hmem, heq ▸ hmem⟩
    · have hadj : H'.Adj (c.color u w) (c.color v w) := ⟨heq, hu_rem, hv_rem, w, hwu, hwv, Or.inl ⟨rfl, rfl⟩⟩
      rcases hcov_e' _ _ heq hu_rem hv_rem (by simp [hS'_emp]) (by simp [hS'_emp]) hadj with ⟨C, hC, h1, h2⟩
      rw [hsplit_c, hsing_emp, Finset.empty_union] at hC
      exact ⟨C, hC, h1, h2⟩

/-- Combining `exists_pair_monoCount_le_pred` and `book_3r_minus_1_low_mono_K1_triples`:
EVERY `B_r`-free balanced `(3r - 1)`-coloring of `K_{(3r-1)t+1}` (`r ≥ 2, t ≥ 1`) contains
a pair `u ≠ v` admitting the rigid `K_1({a₀}) ⊔ (r - 1) K_3` decomposition. -/
theorem book_3r_minus_1_exists_K1_triples_pair {n m t r : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hr : 2 ≤ r) (hm : m = 3 * r - 1) (ht : 1 ≤ t)
    (hno : ¬ HasRainbow c (graphBook r)) :
    ∃ (u v : Fin n) (a0 : Fin m) (triples : Finset (Finset (Fin m))),
      u ≠ v ∧ monoCount c u v ≤ t - 1 ∧ a0 ≠ c.color u v ∧
      (triples : Set (Finset (Fin m))).PairwiseDisjoint id ∧
      triples.card = r - 1 ∧
      (∀ T ∈ triples, T.card = 3 ∧ c.color u v ∉ T ∧ a0 ∉ T) ∧
      triples.biUnion id = (Finset.univ.erase (c.color u v)).erase a0 := by
  rcases exists_pair_monoCount_le_pred c hn (by omega) ht with ⟨u, v, huv, hmono⟩
  rcases book_3r_minus_1_low_mono_K1_triples c hr hm ht hno huv hmono with
    ⟨a0, triples, ha0, hdj, hcard, hT, hcov, _, _, _⟩
  exact ⟨u, v, a0, triples, huv, hmono, ha0, hdj, hcard, hT, hcov⟩

/-! ### Section 3: Unconditional `W_cut(3,3)` Defect-Explosion Gap for `Bowtie` (`m = 6`) -/

/-- **Universal Single-`C_in`-Color Triangle Ceiling (NO `W_cut`, NO `M = 0`!):**
For ANY balanced `6`-coloring of `K_{6t+1}`, ANY vertex `v`, and ANY color `a ∈ {0, 1, 2}`,
`2 * (tri_v(a, 3, 4) + tri_v(a, 3, 5) + tri_v(a, 4, 5)) ≤ 9 * t²`. -/
theorem wcut_sum_triCount_single_inColor_le {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t)
    (v : Fin (6 * t + 1)) (a : Fin 6) (ha : a.val < 3) :
    2 * (triCount1v c v a 3 4 + triCount1v c v a 3 5 + triCount1v c v a 4 5) ≤ 9 * (t * t) := by
  have ha3 : a ≠ 3 := by intro h; subst h; simp at ha
  have ha4 : a ≠ 4 := by intro h; subst h; simp at ha
  have ha5 : a ≠ 5 := by intro h; subst h; simp at ha
  have hP3 := sum_O_pair_ne c v ha3
  have hP4 := sum_O_pair_ne c v ha4
  have hP5 := sum_O_pair_ne c v ha5
  have hD3 := sum_O_deg_ne c v (a := 3) (k := a) ha3
  have hD4 := sum_O_deg_ne c v (a := 4) (k := a) ha4
  have hD5 := sum_O_deg_ne c v (a := 5) (k := a) ha5
  rw [Fin.sum_univ_six] at hP3 hP4 hP5 hD3 hD4 hD5
  simp only [O_symm c v 4 3 a, O_symm c v 5 3 a, O_symm c v 5 4 a] at hD4 hD5
  unfold triCount1v
  simp only [O_symm c v 3 4 a, O_symm c v 3 5 a, O_symm c v 4 5 a] at hP3 hP4 hP5 hD3 hD4 hD5 ⊢
  omega

/-- **Unconditional `W_cut(3,3)` Defect-Explosion Impossibility (`∀ t ≥ 1`, ZERO `M = 0`):**
At any clean `W_cut(3,3)` vertex `v`, the 9 `(1-in, 2-out)` triples sum to `9 t²`, while a single
color `a ∈ {0, 1, 2}` carries at most `(9/2) t²`. Hence no two distinct colors `a₁, a₂ ∈ {0, 1, 2}`
can have all three of their `(1-in, 2-out)` triples vanish simultaneously. -/
theorem wcut_uncond_defect_explosion_no_kill_two_inColors {t : ℕ}
    (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (ht : 1 ≤ t) (hw : IsWcutVertex c v)
    (a1 a2 : Fin 6) (ha1 : a1.val < 3) (ha2 : a2.val < 3) (hne : a1 ≠ a2)
    (h1 : triCount1v c v a1 3 4 = 0 ∧ triCount1v c v a1 3 5 = 0 ∧ triCount1v c v a1 4 5 = 0)
    (h2 : triCount1v c v a2 3 4 = 0 ∧ triCount1v c v a2 3 5 = 0 ∧ triCount1v c v a2 4 5 = 0) :
    False := by
  have h34 := wcut_sum_triCount_pair_eq c v hw 3 4 (by decide) (by decide) (by decide)
  have h35 := wcut_sum_triCount_pair_eq c v hw 3 5 (by decide) (by decide) (by decide)
  have h45 := wcut_sum_triCount_pair_eq c v hw 4 5 (by decide) (by decide) (by decide)
  have hub0 := wcut_sum_triCount_single_inColor_le c v 0 (by decide)
  have hub1 := wcut_sum_triCount_single_inColor_le c v 1 (by decide)
  have hub2 := wcut_sum_triCount_single_inColor_le c v 2 (by decide)
  fin_cases a1 <;> fin_cases a2 <;> simp_all
  all_goals
    have ht2 : 0 < t * t := Nat.mul_pos ht ht
    linarith

end Erdos811.SharpRigidityReinforcement
