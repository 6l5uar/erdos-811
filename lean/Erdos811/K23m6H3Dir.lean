import Erdos811.K23m6SOS3Sound

namespace Erdos811

/-!
# `H3_dir` Finite-Graph Double-Counting Inequality for `m = 6`

Combines `pair_tb_bound_of_no_K23` (`K23m6SOS3Sound`) with `dir3Weight_ge_neg100`
and `dir3CutSum10_mul_12` (`K23m6PatK23`) to prove `sum_U5_dir3_tb_nonneg`.
-/

/-- Distinct ordered triples `(w1, w2, w3)` in `V \ {u, v}`. -/
def distTriples {n : Nat} (u v : Fin n) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t =>
    t.1 ≠ u ∧ t.1 ≠ v ∧ t.2.1 ≠ u ∧ t.2.1 ≠ v ∧ t.2.2 ≠ u ∧ t.2.2 ≠ v ∧
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

private lemma card_distTriples {n : Nat} (hn : 5 ≤ n) {u v : Fin n} (huv : u ≠ v) :
    (distTriples u v).card = (n - 2) * (n - 3) * (n - 4) := by
  let S : Finset (Fin n) := (Finset.univ.erase u).erase v
  have hScard : S.card = n - 2 := by
    have hv : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    omega
  have hcard_eq : (distTriples u v).card =
      ∑ w1 ∈ S, ∑ w2 ∈ S.erase w1, ((S.erase w1).erase w2).card := by
    calc (distTriples u v).card
        = (S.sigma fun w1 => (S.erase w1).sigma fun w2 => (S.erase w1).erase w2).card := by
          refine Finset.card_bij (fun t _ => ⟨t.1, ⟨t.2.1, t.2.2⟩⟩) ?_ ?_ ?_
          · intro ⟨w1, w2, w3⟩ ht
            simp only [distTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            simp only [Finset.mem_sigma, S, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨⟨ht.2.1, ht.1⟩, ⟨ht.2.2.2.2.2.2.1.symm, ht.2.2.2.1, ht.2.2.1⟩,
              ⟨ht.2.2.2.2.2.2.2.2.symm, ht.2.2.2.2.2.2.2.1.symm, ht.2.2.2.2.2.1, ht.2.2.2.2.1⟩⟩
          · intro ⟨a1, a2, a3⟩ _ ⟨b1, b2, b3⟩ _ heq
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
            rcases heq with ⟨rfl, rfl, rfl⟩; rfl
          · intro ⟨w1, ⟨w2, w3⟩⟩ hs
            simp only [Finset.mem_sigma, S, Finset.mem_erase, Finset.mem_univ, and_true] at hs
            refine ⟨(w1, w2, w3), ?_, rfl⟩
            simp only [distTriples, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hs.1.2, hs.1.1, hs.2.1.2.2, hs.2.1.2.1, hs.2.2.2.2.2, hs.2.2.2.2.1,
              hs.2.1.1.symm, hs.2.2.2.1.symm, hs.2.2.1.symm⟩
      _ = ∑ w1 ∈ S, ∑ w2 ∈ S.erase w1, ((S.erase w1).erase w2).card := by
          simp only [Finset.card_sigma]
  rw [hcard_eq]
  have h1 : ∀ w1 ∈ S, ∀ w2 ∈ S.erase w1, ((S.erase w1).erase w2).card = n - 4 := by
    intro w1 hw1 w2 hw2
    rw [Finset.card_erase_of_mem hw2, Finset.card_erase_of_mem hw1, hScard]; omega
  calc ∑ w1 ∈ S, ∑ w2 ∈ S.erase w1, ((S.erase w1).erase w2).card
      = ∑ w1 ∈ S, ∑ _w2 ∈ S.erase w1, (n - 4) :=
        Finset.sum_congr rfl fun w1 hw1 => Finset.sum_congr rfl fun w2 hw2 => h1 w1 hw1 w2 hw2
    _ = ∑ w1 ∈ S, (n - 3) * (n - 4) :=
        Finset.sum_congr rfl fun w1 hw1 => by
          rw [Finset.sum_const, Finset.card_erase_of_mem hw1, hScard, smul_eq_mul,
              show n - 2 - 1 = n - 3 by omega]
    _ = (n - 2) * (n - 3) * (n - 4) := by
          rw [Finset.sum_const, hScard, smul_eq_mul]; ring

private lemma pair_dist_tb_bound {n t : Nat} (c : BalancedColoring n 6 t)
    (hn : n = 6 * t + 1) (hn5 : 5 ≤ n) (hno : ¬ HasRainbow c graphK23)
    {u v : Fin n} (huv : u ≠ v) :
    0 ≤ 57149 * ((n - 2 : Int) * (n - 3) * (n - 4)) -
        5000 * (∑ tr ∈ distTriples u v,
          dir3Weight ((c.color u tr.1).val * 6 + (c.color v tr.1).val)
                     ((c.color u tr.2.1).val * 6 + (c.color v tr.2.1).val)
                     ((c.color u tr.2.2).val * 6 + (c.color v tr.2.2).val)) +
        557149 * (((n - 1 : Int) ^ 3) - (n - 2 : Int) * (n - 3) * (n - 4)) := by
  let A : Finset (Fin n × Fin n × Fin n) :=
    (Finset.univ.erase u) ×ˢ ((Finset.univ.erase u) ×ˢ (Finset.univ.erase u))
  have hsub : distTriples u v ⊆ A := by
    intro ⟨w1, w2, w3⟩ ht
    simp only [distTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [A, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨ht.1, ht.2.2.1, ht.2.2.2.2.1⟩
  have hAcard : A.card = (n - 1) ^ 3 := by
    simp only [A, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    ring
  have hDcard : (distTriples u v).card = (n - 2) * (n - 3) * (n - 4) := card_distTriples hn5 huv
  let wfn : Fin n × Fin n × Fin n → Int := fun tr =>
    dir3Weight (pairColorCode c u v tr.1) (pairColorCode c u v tr.2.1) (pairColorCode c u v tr.2.2)
  have htb : 5000 * ∑ tr ∈ A, wfn tr ≤ 57149 * ((n - 1 : Int) ^ 3) := by
    have h := pair_tb_bound_of_no_K23 c hno huv
    have hsum_eq : ∑ tr ∈ A, wfn tr =
        ∑ w1 ∈ Finset.univ.erase u, ∑ w2 ∈ Finset.univ.erase u, ∑ w3 ∈ Finset.univ.erase u,
          dir3Weight (pairColorCode c u v w1) (pairColorCode c u v w2) (pairColorCode c u v w3) := by
      simp only [A, wfn, Finset.sum_product]
    rw [hsum_eq]
    have h6t : ((6 * t : Nat) : Int) = (n - 1 : Int) := by omega
    rwa [h6t] at h
  have hsplit : ∑ tr ∈ A, wfn tr = ∑ tr ∈ distTriples u v, wfn tr + ∑ tr ∈ A \ distTriples u v, wfn tr := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hsub]
  have hrem : (-100 : Int) * ((A \ distTriples u v).card : Int) ≤ ∑ tr ∈ A \ distTriples u v, wfn tr := by
    calc (-100 : Int) * ((A \ distTriples u v).card : Int)
        = ∑ _tr ∈ A \ distTriples u v, (-100 : Int) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ tr ∈ A \ distTriples u v, wfn tr := Finset.sum_le_sum fun tr _ => dir3Weight_ge_neg100 _ _ _
  have hrem_card : ((A \ distTriples u v).card : Int) = ((n - 1 : Int) ^ 3) - (n - 2 : Int) * (n - 3) * (n - 4) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hAcard, hDcard]
    have hle : (n - 2) * (n - 3) * (n - 4) ≤ (n - 1) ^ 3 := by
      calc (n - 2) * (n - 3) * (n - 4) ≤ (n - 1) * (n - 1) * (n - 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        _ = (n - 1) ^ 3 := by ring
    rw [Nat.cast_sub hle]
    push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega]
    ring
  have hD_eq : ∑ tr ∈ distTriples u v, wfn tr =
      ∑ tr ∈ distTriples u v,
        dir3Weight ((c.color u tr.1).val * 6 + (c.color v tr.1).val)
                   ((c.color u tr.2.1).val * 6 + (c.color v tr.2.1).val)
                   ((c.color u tr.2.2).val * 6 + (c.color v tr.2.2).val) := by
    refine Finset.sum_congr rfl fun ⟨w1, w2, w3⟩ ht => ?_
    simp only [distTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [wfn, pairColorCode, pairColorAt, if_neg ht.2.1, if_neg ht.2.2.2.1, if_neg ht.2.2.2.2.2.1]
  rw [hsplit, hD_eq] at htb
  rw [hrem_card] at hrem
  linarith

/-- Double counting: summing `dir3CutSum10 (extractPat5 c u)` over all injective 5-tuples `U5 n`
equals `10` times the sum of `dir3Weight` over all ordered pairs `u ≠ v` and distinct triples in `V \ {u, v}`. -/
private lemma sum_U5_dir3CutSum10_eq {n t : Nat} (c : BalancedColoring n 6 t) :
    ∑ u ∈ U5 n, dir3CutSum10 (extractPat5 c u) =
      10 * ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then
        ∑ tr ∈ distTriples u v,
          dir3Weight ((c.color u tr.1).val * 6 + (c.color v tr.1).val)
                     ((c.color u tr.2.1).val * 6 + (c.color v tr.2.1).val)
                     ((c.color u tr.2.2).val * 6 + (c.color v tr.2.2).val)
      else 0 := by
  let term : (Fin 5 → Fin n) → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Int := fun u i j k1 k2 k3 =>
    if k1 ≠ i ∧ k1 ≠ j ∧ k2 ≠ i ∧ k2 ≠ j ∧ k3 ≠ i ∧ k3 ≠ j ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3 then
      dir3Weight (((extractPat5 c u).edge i k1 % 6) * 6 + (extractPat5 c u).edge j k1 % 6)
                 (((extractPat5 c u).edge i k2 % 6) * 6 + (extractPat5 c u).edge j k2 % 6)
                 (((extractPat5 c u).edge i k3 % 6) * 6 + (extractPat5 c u).edge j k3 % 6)
    else 0
  have h12 : (12 : Int) * ∑ u ∈ U5 n, dir3CutSum10 (extractPat5 c u) =
      ∑ i : Fin 5, ∑ j : Fin 5, if i ≠ j then
        ∑ k1 : Fin 5, ∑ k2 : Fin 5, ∑ k3 : Fin 5,
          if k1 ≠ i ∧ k1 ≠ j ∧ k2 ≠ i ∧ k2 ≠ j ∧ k3 ≠ i ∧ k3 ≠ j ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3 then
            ∑ u ∈ U5 n,
              dir3Weight ((c.color (u i) (u k1)).val * 6 + (c.color (u j) (u k1)).val)
                         ((c.color (u i) (u k2)).val * 6 + (c.color (u j) (u k2)).val)
                         ((c.color (u i) (u k3)).val * 6 + (c.color (u j) (u k3)).val)
          else 0
      else 0 := by
    rw [Finset.mul_sum]
    calc ∑ u ∈ U5 n, 12 * dir3CutSum10 (extractPat5 c u)
        = ∑ u ∈ U5 n, ∑ i : Fin 5, ∑ j : Fin 5, if i ≠ j then
            dir3PairOrderedSum (extractPat5 c u) i j else 0 :=
          Finset.sum_congr rfl fun u _ => dir3CutSum10_mul_12 (extractPat5 c u)
      _ = ∑ i : Fin 5, ∑ j : Fin 5, if i ≠ j then
            ∑ u ∈ U5 n, dir3PairOrderedSum (extractPat5 c u) i j else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : i ≠ j <;> simp [h]
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i ≠ j
          · simp only [if_pos hij, dir3PairOrderedSum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k2 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k3 _ => ?_
            by_cases hc : k1 ≠ i ∧ k1 ≠ j ∧ k2 ≠ i ∧ k2 ≠ j ∧ k3 ≠ i ∧ k3 ≠ j ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3
            · simp only [if_pos hc]
              refine Finset.sum_congr rfl fun u hu => ?_
              have hval : ∀ a b : Fin 5, a ≠ b → (extractPat5 c u).edge a b % 6 = (c.color (u a) (u b)).val := by
                intro a b hab
                rw [extractPat5_edge c u hab, Nat.mod_eq_of_lt (c.color (u a) (u b)).isLt]
              rw [hval i k1 hc.1.symm, hval j k1 hc.2.1.symm,
                  hval i k2 hc.2.2.1.symm, hval j k2 hc.2.2.2.1.symm,
                  hval i k3 hc.2.2.2.2.1.symm, hval j k3 hc.2.2.2.2.2.1.symm]
            · simp [if_neg hc]
          · simp [if_neg hij]
  -- Every fixed injective 5-tuple of indices (i, j, k1, k2, k3) evaluates to the same sum over U5 n
  let target : Int := ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then
      ∑ tr ∈ distTriples u v,
        dir3Weight ((c.color u tr.1).val * 6 + (c.color v tr.1).val)
                   ((c.color u tr.2.1).val * 6 + (c.color v tr.2.1).val)
                   ((c.color u tr.2.2).val * 6 + (c.color v tr.2.2).val)
    else 0
  have hperm_eq : ∀ (i j k1 k2 k3 : Fin 5), i ≠ j →
      k1 ≠ i ∧ k1 ≠ j ∧ k2 ≠ i ∧ k2 ≠ j ∧ k3 ≠ i ∧ k3 ≠ j ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3 →
      (∑ u ∈ U5 n,
        dir3Weight ((c.color (u i) (u k1)).val * 6 + (c.color (u j) (u k1)).val)
                   ((c.color (u i) (u k2)).val * 6 + (c.color (u j) (u k2)).val)
                   ((c.color (u i) (u k3)).val * 6 + (c.color (u j) (u k3)).val)) = target := by
    intro i j k1 k2 k3 hij hc
    -- Map i ↦ 0, j ↦ 1, k1 ↦ 2, k2 ↦ 3, k3 ↦ 4 via an Equiv.Perm (Fin 5)
    let f : Fin 5 → Fin 5 := fun
      | 0 => i | 1 => j | 2 => k1 | 3 => k2 | 4 => k3
    have hf_inj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp only [f] at hab ⊢ <;>
        first | rfl
              | exact (hij hab).elim | exact (hij hab.symm).elim
              | exact (hc.1 hab).elim | exact (hc.1 hab.symm).elim
              | exact (hc.2.1 hab).elim | exact (hc.2.1 hab.symm).elim
              | exact (hc.2.2.1 hab).elim | exact (hc.2.2.1 hab.symm).elim
              | exact (hc.2.2.2.1 hab).elim | exact (hc.2.2.2.1 hab.symm).elim
              | exact (hc.2.2.2.2.1 hab).elim | exact (hc.2.2.2.2.1 hab.symm).elim
              | exact (hc.2.2.2.2.2.1 hab).elim | exact (hc.2.2.2.2.2.1 hab.symm).elim
              | exact (hc.2.2.2.2.2.2.1 hab).elim | exact (hc.2.2.2.2.2.2.1 hab.symm).elim
              | exact (hc.2.2.2.2.2.2.2.1 hab).elim | exact (hc.2.2.2.2.2.2.2.1 hab.symm).elim
              | exact (hc.2.2.2.2.2.2.2.2 hab).elim | exact (hc.2.2.2.2.2.2.2.2 hab.symm).elim
    let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hreidx : (∑ u ∈ U5 n,
          dir3Weight ((c.color (u i) (u k1)).val * 6 + (c.color (u j) (u k1)).val)
                     ((c.color (u i) (u k2)).val * 6 + (c.color (u j) (u k2)).val)
                     ((c.color (u i) (u k3)).val * 6 + (c.color (u j) (u k3)).val)) =
        ∑ u ∈ U5 n,
          dir3Weight ((c.color (u 0) (u 2)).val * 6 + (c.color (u 1) (u 2)).val)
                     ((c.color (u 0) (u 3)).val * 6 + (c.color (u 1) (u 3)).val)
                     ((c.color (u 0) (u 4)).val * 6 + (c.color (u 1) (u 4)).val) := by
      refine Finset.sum_bij (fun u _ => u ∘ σ) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [U5, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.comp σ.injective
      · intro u1 _ u2 _ heq; funext x
        have := congrFun heq (σ.symm x); simpa using this
      · intro v hv
        refine ⟨v ∘ σ.symm, ?_, by funext x; simp⟩
        simp only [U5, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hv.comp σ.symm.injective
      · intro u _; rfl
    rw [hreidx]
    -- Biject U5 n with ∑_{u ≠ v} distTriples u v
    dsimp only [target]
    rw [show (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then
          ∑ tr ∈ distTriples u v,
            dir3Weight ((c.color u tr.1).val * 6 + (c.color v tr.1).val)
                       ((c.color u tr.2.1).val * 6 + (c.color v tr.2.1).val)
                       ((c.color u tr.2.2).val * 6 + (c.color v tr.2.2).val)
        else 0) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
        ∑ tr ∈ distTriples p.1 p.2,
          dir3Weight ((c.color p.1 tr.1).val * 6 + (c.color p.2 tr.1).val)
                     ((c.color p.1 tr.2.1).val * 6 + (c.color p.2 tr.2.1).val)
                     ((c.color p.1 tr.2.2).val * 6 + (c.color p.2 tr.2.2).val) by
      rw [Finset.sum_filter, Fintype.sum_prod_type]]
    trans ∑ x ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)).sigma (fun p => distTriples p.1 p.2),
        dir3Weight ((c.color x.1.1 x.2.1).val * 6 + (c.color x.1.2 x.2.1).val)
                   ((c.color x.1.1 x.2.2.1).val * 6 + (c.color x.1.2 x.2.2.1).val)
                   ((c.color x.1.1 x.2.2.2).val * 6 + (c.color x.1.2 x.2.2.2).val)
    swap; · exact Finset.sum_sigma _ _ _
    refine Finset.sum_bij (fun u _ => ⟨(u 0, u 1), (u 2, u 3, u 4)⟩) ?_ ?_ ?_ ?_
    · intro u hu
      have hinj : Function.Injective u := (Finset.mem_filter.mp hu).2
      have hne : ∀ a b : Fin 5, a ≠ b → u a ≠ u b := fun _ _ h e => h (hinj e)
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, distTriples]
      exact ⟨hne 0 1 (by decide), hne 2 0 (by decide), hne 2 1 (by decide),
        hne 3 0 (by decide), hne 3 1 (by decide), hne 4 0 (by decide), hne 4 1 (by decide),
        hne 2 3 (by decide), hne 2 4 (by decide), hne 3 4 (by decide)⟩
    · intro u1 _ u2 _ heq
      simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at heq
      funext x; fin_cases x
      · exact heq.1.1
      · exact heq.1.2
      · exact heq.2.1
      · exact heq.2.2.1
      · exact heq.2.2.2
    · intro ⟨⟨u0, u1⟩, ⟨u2, u3, u4⟩⟩ hs
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, distTriples] at hs
      let g : Fin 5 → Fin n := fun
        | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => u4
      refine ⟨g, ?_, rfl⟩
      simp only [U5, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp only [g] at hab ⊢ <;>
        first | rfl
              | exact (hs.1 hab).elim | exact (hs.1 hab.symm).elim
              | exact (hs.2.1 hab).elim | exact (hs.2.1 hab.symm).elim
              | exact (hs.2.2.1 hab).elim | exact (hs.2.2.1 hab.symm).elim
              | exact (hs.2.2.2.1 hab).elim | exact (hs.2.2.2.1 hab.symm).elim
              | exact (hs.2.2.2.2.1 hab).elim | exact (hs.2.2.2.2.1 hab.symm).elim
              | exact (hs.2.2.2.2.2.1 hab).elim | exact (hs.2.2.2.2.2.1 hab.symm).elim
              | exact (hs.2.2.2.2.2.2.1 hab).elim | exact (hs.2.2.2.2.2.2.1 hab.symm).elim
              | exact (hs.2.2.2.2.2.2.2.1 hab).elim | exact (hs.2.2.2.2.2.2.2.1 hab.symm).elim
              | exact (hs.2.2.2.2.2.2.2.2.1 hab).elim | exact (hs.2.2.2.2.2.2.2.2.1 hab.symm).elim
              | exact (hs.2.2.2.2.2.2.2.2.2 hab).elim | exact (hs.2.2.2.2.2.2.2.2.2 hab.symm).elim
    · intro u _; rfl
  -- Replace every nonzero entry with `target`; count = 120!
  have h120 : (12 : Int) * ∑ u ∈ U5 n, dir3CutSum10 (extractPat5 c u) = 120 * target := by
    rw [h12]
    have hconst : (∑ i : Fin 5, ∑ j : Fin 5, if i ≠ j then
          ∑ k1 : Fin 5, ∑ k2 : Fin 5, ∑ k3 : Fin 5,
            if k1 ≠ i ∧ k1 ≠ j ∧ k2 ≠ i ∧ k2 ≠ j ∧ k3 ≠ i ∧ k3 ≠ j ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3 then
              ∑ u ∈ U5 n,
                dir3Weight ((c.color (u i) (u k1)).val * 6 + (c.color (u j) (u k1)).val)
                           ((c.color (u i) (u k2)).val * 6 + (c.color (u j) (u k2)).val)
                           ((c.color (u i) (u k3)).val * 6 + (c.color (u j) (u k3)).val)
            else 0
        else 0) =
      ∑ i : Fin 5, ∑ j : Fin 5, if i ≠ j then
          ∑ k1 : Fin 5, ∑ k2 : Fin 5, ∑ k3 : Fin 5,
            if k1 ≠ i ∧ k1 ≠ j ∧ k2 ≠ i ∧ k2 ≠ j ∧ k3 ≠ i ∧ k3 ≠ j ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3 then
              target
            else 0
        else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i ≠ j
      · simp only [if_pos hij]
        refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => Finset.sum_congr rfl fun k3 _ => ?_
        by_cases hc : k1 ≠ i ∧ k1 ≠ j ∧ k2 ≠ i ∧ k2 ≠ j ∧ k3 ≠ i ∧ k3 ≠ j ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3
        · rw [if_pos hc, if_pos hc]; exact hperm_eq i j k1 k2 k3 hij hc
        · rw [if_neg hc, if_neg hc]
      · simp [if_neg hij]
    rw [hconst]
    have hcnt : (∑ i : Fin 5, ∑ j : Fin 5, if i ≠ j then
          ∑ k1 : Fin 5, ∑ k2 : Fin 5, ∑ k3 : Fin 5,
            if k1 ≠ i ∧ k1 ≠ j ∧ k2 ≠ i ∧ k2 ≠ j ∧ k3 ≠ i ∧ k3 ≠ j ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3 then
              (1 : Int)
            else 0
        else 0) = 120 := by decide
    have hpull : (∑ i : Fin 5, ∑ j : Fin 5, if i ≠ j then
          ∑ k1 : Fin 5, ∑ k2 : Fin 5, ∑ k3 : Fin 5,
            if k1 ≠ i ∧ k1 ≠ j ∧ k2 ≠ i ∧ k2 ≠ j ∧ k3 ≠ i ∧ k3 ≠ j ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3 then
              target
            else 0
        else 0) =
      (∑ i : Fin 5, ∑ j : Fin 5, if i ≠ j then
          ∑ k1 : Fin 5, ∑ k2 : Fin 5, ∑ k3 : Fin 5,
            if k1 ≠ i ∧ k1 ≠ j ∧ k2 ≠ i ∧ k2 ≠ j ∧ k3 ≠ i ∧ k3 ≠ j ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3 then
              (1 : Int)
            else 0
        else 0) * target := by
      simp only [Finset.sum_mul, ite_mul, zero_mul, one_mul]
    rw [hpull, hcnt]
  omega

/-- Main `H3_dir` Tutte–Berge inequality summed over `U5 n`. -/
theorem sum_U5_dir3_tb_nonneg {n t : Nat} (c : BalancedColoring n 6 t)
    (hn : n = 6 * t + 1) (hn5 : 5 ≤ n) (hno : ¬ HasRainbow c graphK23) :
    0 ≤ ∑ u ∈ U5 n, (571490 - 5000 * dir3CutSum10 (extractPat5 c u)) +
        10 * 557149 * (n : Int) * (n - 1) * (((n - 1 : Int) ^ 3) - (n - 2 : Int) * (n - 3) * (n - 4)) := by
  have hU5_card : ((U5 n).card : Int) = (n : Int) * (n - 1) * (n - 2) * (n - 3) * (n - 4) :=
    card_U5_eq hn5
  have hpair_sum : 0 ≤ ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then
      (57149 * ((n - 2 : Int) * (n - 3) * (n - 4)) -
        5000 * (∑ tr ∈ distTriples u v,
          dir3Weight ((c.color u tr.1).val * 6 + (c.color v tr.1).val)
                     ((c.color u tr.2.1).val * 6 + (c.color v tr.2.1).val)
                     ((c.color u tr.2.2).val * 6 + (c.color v tr.2.2).val)) +
        557149 * (((n - 1 : Int) ^ 3) - (n - 2 : Int) * (n - 3) * (n - 4)))
      else 0 := by
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
    by_cases huv : u ≠ v
    · rw [if_pos huv]; exact pair_dist_tb_bound c hn hn5 hno huv
    · rw [if_neg huv]
  have hnp_cnt : (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then (1 : Int) else 0) = (n : Int) * (n - 1) := by
    have h1 : ∀ u : Fin n, (∑ v : Fin n, if u ≠ v then (1 : Int) else 0) = (n - 1 : Int) := by
      intro u
      have : (∑ v : Fin n, if u ≠ v then (1 : Int) else 0) = ((Finset.univ.erase u).card : Int) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext v; simp [ne_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      omega
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpair_expand : (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then
        (57149 * ((n - 2 : Int) * (n - 3) * (n - 4)) -
          5000 * (∑ tr ∈ distTriples u v,
            dir3Weight ((c.color u tr.1).val * 6 + (c.color v tr.1).val)
                       ((c.color u tr.2.1).val * 6 + (c.color v tr.2.1).val)
                       ((c.color u tr.2.2).val * 6 + (c.color v tr.2.2).val)) +
          557149 * (((n - 1 : Int) ^ 3) - (n - 2 : Int) * (n - 3) * (n - 4)))
        else 0) =
      57149 * ((n : Int) * (n - 1)) * ((n - 2 : Int) * (n - 3) * (n - 4)) -
      5000 * (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then
          ∑ tr ∈ distTriples u v,
            dir3Weight ((c.color u tr.1).val * 6 + (c.color v tr.1).val)
                       ((c.color u tr.2.1).val * 6 + (c.color v tr.2.1).val)
                       ((c.color u tr.2.2).val * 6 + (c.color v tr.2.2).val)
        else 0) +
      557149 * ((n : Int) * (n - 1)) * (((n - 1 : Int) ^ 3) - (n - 2 : Int) * (n - 3) * (n - 4)) := by
    have hsplit : ∀ (a b d : Int) (u v : Fin n),
        (if u ≠ v then a - b * (∑ tr ∈ distTriples u v,
            dir3Weight ((c.color u tr.1).val * 6 + (c.color v tr.1).val)
                       ((c.color u tr.2.1).val * 6 + (c.color v tr.2.1).val)
                       ((c.color u tr.2.2).val * 6 + (c.color v tr.2.2).val)) + d else 0) =
        (if u ≠ v then (1 : Int) else 0) * a -
        b * (if u ≠ v then ∑ tr ∈ distTriples u v,
            dir3Weight ((c.color u tr.1).val * 6 + (c.color v tr.1).val)
                       ((c.color u tr.2.1).val * 6 + (c.color v tr.2.1).val)
                       ((c.color u tr.2.2).val * 6 + (c.color v tr.2.2).val) else 0) +
        (if u ≠ v then (1 : Int) else 0) * d := by
      intro _ _ _ u v; by_cases h : u ≠ v <;> simp [h]
    simp_rw [hsplit]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hnp_cnt]; ring
  rw [hpair_expand] at hpair_sum
  have h10 := sum_U5_dir3CutSum10_eq c
  have hU5_expand : ∑ u ∈ U5 n, (571490 - 5000 * dir3CutSum10 (extractPat5 c u)) =
      571490 * ((U5 n).card : Int) - 5000 * ∑ u ∈ U5 n, dir3CutSum10 (extractPat5 c u) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm, ← Finset.mul_sum]
  rw [hU5_expand, hU5_card, h10]
  linarith

end Erdos811
