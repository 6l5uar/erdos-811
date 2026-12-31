import Erdos811.ConsumptionSubtractedAbel

/-!
# Universal Clique Theorem: `m₀(K_k) ≤ ⌈(3/4) k³⌉` for ALL `k ≥ 2`, ALL `t ≥ 1`

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

Halves `Erdos811.LinearDegeneracy.hasRainbow_clique_3_2_k3` (`(3/2) k³` with a
large `t₀` hypothesis) down to `(3/4) k³` with **zero `t₀` (ALL `t ≥ 1`)** across
all `k ≥ 2`, and `(71/100) k³` (ALL `t ≥ 1`) for all `k ≥ 100`.
-/

namespace Erdos811.CliqueThreeQuarters

open Finset Erdos811 Erdos811.LinearDegeneracy Erdos811.ConsumptionSubtractedAbel
open scoped BigOperators

/-! ### 1. Exact `K_k` Combinatorial Quantities -/

lemma backDeg_top (k : ℕ) (i : Fin k) :
    backDeg (⊤ : SimpleGraph (Fin k)) i = i.val := by
  unfold backDeg
  have hcard : (Finset.univ.filter fun j : Fin k => j.val < i.val ∧ (⊤ : SimpleGraph (Fin k)).Adj j i).card =
      (Finset.range i.val).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2.1
    · intro j1 _ j2 _ h; exact Fin.ext h
    · intro a ha
      have hai : a < i.val := Finset.mem_range.mp ha
      refine ⟨⟨a, lt_trans hai i.isLt⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, SimpleGraph.top_adj]
      exact ⟨hai, fun heq => by have hval : a = i.val := congrArg Fin.val heq; omega⟩
  simpa using hcard

lemma two_mul_prevEdges_top (k j : ℕ) (hj : j ≤ k) :
    2 * prevEdges (⊤ : SimpleGraph (Fin k)) j = j * (j - 1) := by
  induction j with
  | zero =>
    unfold prevEdges
    simp
  | succ j ih =>
    have hfilt : (Finset.univ.filter fun r : Fin k => r.val < j + 1) =
        insert ⟨j, by omega⟩ (Finset.univ.filter fun r : Fin k => r.val < j) := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨j, by omega⟩ : Fin k) ∉ (Finset.univ.filter fun r : Fin k => r.val < j) := by
      simp
    have hsucc : prevEdges (⊤ : SimpleGraph (Fin k)) (j + 1) =
        prevEdges (⊤ : SimpleGraph (Fin k)) j + j := by
      unfold prevEdges
      rw [hfilt, Finset.sum_insert hnotmem, backDeg_top]
      change j + (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < j), backDeg ⊤ r) =
        (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < j), backDeg ⊤ r) + j
      omega
    rw [hsucc]
    have hprev := ih (by omega)
    cases j with
    | zero => simp [prevEdges] at hprev ⊢
    | succ j' =>
      have halg : (j' + 1) * j' + 2 * (j' + 1) = (j' + 2) * (j' + 1) := by ring
      change 2 * prevEdges (⊤ : SimpleGraph (Fin k)) (j' + 1) = (j' + 1) * j' at hprev
      change 2 * (prevEdges (⊤ : SimpleGraph (Fin k)) (j' + 1) + (j' + 1)) = (j' + 2) * (j' + 1)
      omega

lemma prevEdges_top (k j : ℕ) (hj : j ≤ k) :
    prevEdges (⊤ : SimpleGraph (Fin k)) j = j * (j - 1) / 2 := by
  have h := two_mul_prevEdges_top k j hj
  omega

lemma edgeCard_top (k : ℕ) :
    (⊤ : SimpleGraph (Fin k)).edgeFinset.card = k * (k - 1) / 2 := by
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph (Fin k))
  have hdeg : ∀ i : Fin k, (⊤ : SimpleGraph (Fin k)).degree i = k - 1 := by
    intro i
    simp [SimpleGraph.degree, SimpleGraph.neighborFinset, Finset.card_compl]
  have hsum_deg : ∑ i : Fin k, (⊤ : SimpleGraph (Fin k)).degree i = k * (k - 1) := by
    simp [hdeg, Finset.sum_const, smul_eq_mul]
  rw [hsum_deg] at hhand
  omega

lemma birthWt_top (k : ℕ) (j : Fin k) :
    birthWt (⊤ : SimpleGraph (Fin k)) j = j.val * (k - 1 - j.val) := by
  rw [birthWt_eq_sum_future]
  have hterm : ∀ l ∈ Finset.univ.filter (fun l : Fin k => j.val < l.val ∧ (⊤ : SimpleGraph (Fin k)).Adj j l),
      (Finset.univ.filter fun a : Fin k => a.val < j.val ∧ (⊤ : SimpleGraph (Fin k)).Adj a l).card = j.val := by
    intro l hl
    have hjl : j.val < l.val := (Finset.mem_filter.mp hl).2.1
    refine (Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_).trans (Finset.card_range j.val)
    · intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2.1
    · intro a1 _ a2 _ h; exact Fin.ext h
    · intro a ha
      have haj : a < j.val := Finset.mem_range.mp ha
      refine ⟨⟨a, lt_trans haj j.isLt⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, SimpleGraph.top_adj]
      exact ⟨haj, fun heq => by have hval : a = l.val := congrArg Fin.val heq; omega⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  have hcard : (Finset.univ.filter fun l : Fin k => j.val < l.val ∧ (⊤ : SimpleGraph (Fin k)).Adj j l).card =
      (Finset.Ico (j.val + 1) k).card := by
    refine Finset.card_bij (fun l _ => l.val) ?_ ?_ ?_
    · intro l hl
      have hjl : j.val < l.val := (Finset.mem_filter.mp hl).2.1
      exact Finset.mem_Ico.mpr ⟨by omega, l.isLt⟩
    · intro l1 _ l2 _ h; exact Fin.ext h
    · intro a ha
      rcases Finset.mem_Ico.mp ha with ⟨ha1, ha2⟩
      refine ⟨⟨a, ha2⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, SimpleGraph.top_adj]
      exact ⟨by omega, fun heq => by have hval : j.val = a := congrArg Fin.val heq; omega⟩
  rw [hcard, Nat.card_Ico]
  omega

/-! ### 2. Exact Cumulative Birth-Weight Sum & Zero-Error Abel Summation -/

def gClique (x : ℚ) : ℚ := (3 * x ^ 2 - 2 * x ^ 3) / 6

def Fq (K q : ℕ) : ℚ := gClique ((q : ℚ) / (K : ℚ))

lemma gClique_mono {x y : ℚ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    gClique x ≤ gClique y := by
  unfold gClique
  have hx1 : 0 ≤ 1 - x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hfac : 0 ≤ 2 * x * (1 - x) + 2 * y * (1 - y) + x * (1 - y) + y * (1 - x) := by
    nlinarith
  nlinarith

lemma Fq_sub_eq (K j : ℕ) (hK : 0 < K) :
    Fq K (j + 1) - Fq K j =
      ((3 * (K : ℚ) * (2 * (j : ℚ) + 1) - 2 * (3 * (j : ℚ) ^ 2 + 3 * (j : ℚ) + 1)) /
        (6 * (K : ℚ) ^ 3)) := by
  unfold Fq gClique
  have hKq : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hKq]
  ring

lemma sum_birthWt_range_eq (k r : ℕ) (hr : r ≤ k) :
    ∑ u ∈ Finset.range r, (u : ℚ) * ((k - 1 - u : ℕ) : ℚ) =
      (3 * (k : ℚ) * (r : ℚ) ^ 2 - 2 * (r : ℚ) ^ 3 - (3 * (k : ℚ) - 2) * (r : ℚ)) / 6 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hsub : ((k - 1 - r : ℕ) : ℚ) = (k : ℚ) - 1 - (r : ℚ) := by
      exact_mod_cast (by omega : ((k - 1 - r : ℕ) : ℤ) = (k : ℤ) - 1 - (r : ℤ))
    rw [hsub]
    push_cast
    ring

lemma sum_birthWt_tail_le (k K i q : ℕ) (hK : 0 < K) (hi : i < k)
    (hq : q ≤ K * i / k) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < i ∧ q ≤ K * r.val / k),
      (birthWt (⊤ : SimpleGraph (Fin k)) r : ℚ) ≤
    (k : ℚ) ^ 3 * (Fq K (K * i / k + 1) - Fq K q) := by
  have hk_pos : 0 < k := by omega
  have hkq : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk_pos
  have hKq : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
  let rq : ℕ := (q * k + K - 1) / K
  have hK_mul_rq_ge : q * k ≤ K * rq := by
    have h1 := Nat.div_add_mod (q * k + K - 1) K
    have h2 := Nat.mod_lt (q * k + K - 1) hK
    dsimp [rq]; omega
  have hiff : ∀ u : ℕ, q ≤ K * u / k ↔ rq ≤ u := by
    intro u
    constructor
    · intro h
      have h1 : q * k ≤ K * u := by
        calc q * k ≤ (K * u / k) * k := Nat.mul_le_mul_right k h
          _ ≤ K * u := Nat.div_mul_le_self (K * u) k
      have h2 : q * k + K - 1 ≤ K * u + K - 1 := by omega
      have h3 : q * k + K - 1 < u.succ * K := by
        rw [Nat.succ_mul, Nat.mul_comm u K]; omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hK).mpr h3)
    · intro h
      have h1 : q * k ≤ K * u := le_trans hK_mul_rq_ge (Nat.mul_le_mul_left K h)
      exact (Nat.le_div_iff_mul_le hk_pos).mpr h1
  have hlhs_eq :
      ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < i ∧ q ≤ K * r.val / k),
        (birthWt (⊤ : SimpleGraph (Fin k)) r : ℚ) =
      ∑ u ∈ (Finset.range i).filter (fun u => rq ≤ u), (u : ℚ) * ((k - 1 - u : ℕ) : ℚ) := by
    refine Finset.sum_bij (fun r _ => r.val) ?_ ?_ ?_ ?_
    · intro r hr
      rcases (Finset.mem_filter.mp hr).2 with ⟨hri, hqr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hri, (hiff r.val).mp hqr⟩
    · intro r1 _ r2 _ h; exact Fin.ext h
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hui, hrqu⟩
      have hui' : u < i := Finset.mem_range.mp hui
      refine ⟨⟨u, lt_trans hui' hi⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨mem_univ _, hui', (hiff u).mpr hrqu⟩
    · intro r _
      rw [birthWt_top]
      push_cast; rfl
  rw [hlhs_eq]
  have hj_lt : K * i / k < K :=
    (Nat.div_lt_iff_lt_mul hk_pos).mpr (Nat.mul_lt_mul_of_pos_left hi hK)
  have hq_le_K : (q : ℚ) / (K : ℚ) ≤ ((K * i / k + 1 : ℕ) : ℚ) / (K : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega : q ≤ K * i / k + 1)) (le_of_lt hKq)
  have hj1_le_1 : ((K * i / k + 1 : ℕ) : ℚ) / (K : ℚ) ≤ 1 := by
    rw [div_le_one hKq]; exact_mod_cast (by omega : K * i / k + 1 ≤ K)
  by_cases hri : rq ≤ i
  · have hsplit : ∑ u ∈ (Finset.range i).filter (fun u => rq ≤ u), (u : ℚ) * ((k - 1 - u : ℕ) : ℚ) =
        ∑ u ∈ Finset.range i, (u : ℚ) * ((k - 1 - u : ℕ) : ℚ) -
        ∑ u ∈ Finset.range rq, (u : ℚ) * ((k - 1 - u : ℕ) : ℚ) := by
      have hdisj : Disjoint (Finset.range rq) ((Finset.range i).filter (fun u => rq ≤ u)) := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        have := Finset.mem_range.mp h1
        have := (Finset.mem_filter.mp h2).2
        omega
      have hunion : Finset.range rq ∪ (Finset.range i).filter (fun u => rq ≤ u) = Finset.range i := by
        ext u; simp only [mem_union, mem_range, mem_filter]; omega
      have hsum := Finset.sum_union hdisj (f := fun u : ℕ => (u : ℚ) * ((k - 1 - u : ℕ) : ℚ))
      rw [hunion] at hsum
      linarith
    rw [hsplit, sum_birthWt_range_eq k i (by omega), sum_birthWt_range_eq k rq (by omega)]
    have hdiff_nn : (0 : ℚ) ≤ (3 * (k : ℚ) - 2) * ((i : ℚ) - (rq : ℚ)) := by
      have h3k : (0 : ℚ) ≤ 3 * (k : ℚ) - 2 := by
        have : (1 : ℚ) ≤ k := by exact_mod_cast hk_pos
        linarith
      have hirq : (0 : ℚ) ≤ (i : ℚ) - (rq : ℚ) := by
        have : (rq : ℚ) ≤ i := by exact_mod_cast hri
        linarith
      nlinarith
    have hstep1 :
        (3 * (k : ℚ) * (i : ℚ) ^ 2 - 2 * (i : ℚ) ^ 3 - (3 * (k : ℚ) - 2) * (i : ℚ)) / 6 -
        (3 * (k : ℚ) * (rq : ℚ) ^ 2 - 2 * (rq : ℚ) ^ 3 - (3 * (k : ℚ) - 2) * (rq : ℚ)) / 6 ≤
        (k : ℚ) ^ 3 * (gClique ((i : ℚ) / (k : ℚ)) - gClique ((rq : ℚ) / (k : ℚ))) := by
      unfold gClique
      have hkne : (k : ℚ) ≠ 0 := ne_of_gt hkq
      have : (k : ℚ) ^ 3 * ((3 * ((i : ℚ) / (k : ℚ)) ^ 2 - 2 * ((i : ℚ) / (k : ℚ)) ^ 3) / 6 -
          (3 * ((rq : ℚ) / (k : ℚ)) ^ 2 - 2 * ((rq : ℚ) / (k : ℚ)) ^ 3) / 6) =
          (3 * (k : ℚ) * (i : ℚ) ^ 2 - 2 * (i : ℚ) ^ 3) / 6 -
          (3 * (k : ℚ) * (rq : ℚ) ^ 2 - 2 * (rq : ℚ) ^ 3) / 6 := by
        field_simp [hkne]
      rw [this]; linarith
    have hi_le : (i : ℚ) / (k : ℚ) ≤ ((K * i / k + 1 : ℕ) : ℚ) / (K : ℚ) := by
      rw [div_le_div_iff₀ hkq hKq]
      have hnat : i * K ≤ (K * i / k + 1) * k := by
        have h1 := Nat.div_add_mod (K * i) k
        have h2 := Nat.mod_lt (K * i) hk_pos
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (K * i / k) k, Nat.mul_comm i K]
        omega
      exact_mod_cast hnat
    have hq_le_r : (q : ℚ) / (K : ℚ) ≤ (rq : ℚ) / (k : ℚ) := by
      rw [div_le_div_iff₀ hKq hkq]
      have hnat : q * k ≤ rq * K := by rw [Nat.mul_comm rq K]; exact hK_mul_rq_ge
      exact_mod_cast hnat
    have hg1 : gClique ((i : ℚ) / (k : ℚ)) ≤ Fq K (K * i / k + 1) :=
      gClique_mono (by positivity) hi_le hj1_le_1
    have hg2 : Fq K q ≤ gClique ((rq : ℚ) / (k : ℚ)) :=
      gClique_mono (by positivity) hq_le_r (by rw [div_le_one hkq]; exact_mod_cast (by omega : rq ≤ k))
    have hk3_nn : (0 : ℚ) ≤ (k : ℚ) ^ 3 := by positivity
    nlinarith
  · have hemp : (Finset.range i).filter (fun u => rq ≤ u) = ∅ := by
      ext u; simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    have hg : Fq K q ≤ Fq K (K * i / k + 1) := gClique_mono (by positivity) hq_le_K hj1_le_1
    have hk3_nn : (0 : ℚ) ≤ (k : ℚ) ^ 3 := by positivity
    nlinarith

lemma abel_clique_sum_le (k K i : ℕ) (hK : 0 < K) (hi : i < k)
    (a : ℕ → ℚ) (ha_nn : ∀ q, q < K → 0 ≤ a q)
    (ha_mono : ∀ q, q + 1 < K → a q ≤ a (q + 1)) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < i),
      (birthWt (⊤ : SimpleGraph (Fin k)) r : ℚ) * a (K * r.val / k) ≤
    (k : ℚ) ^ 3 * ∑ q ∈ Finset.range (K * i / k + 1),
      (Fq K (q + 1) - Fq K q) * a q := by
  have hk_pos : 0 < k := by omega
  let J := K * i / k
  have hJ_lt : J < K := (Nat.div_lt_iff_lt_mul hk_pos).mpr (Nat.mul_lt_mul_of_pos_left hi hK)
  have htelescope : ∀ j, a j = a 0 + ∑ q ∈ Finset.range j, (a (q + 1) - a q) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ]; linarith
  have hlhs_eq :
      ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < i),
        (birthWt (⊤ : SimpleGraph (Fin k)) r : ℚ) * a (K * r.val / k) =
      (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < i),
        (birthWt (⊤ : SimpleGraph (Fin k)) r : ℚ)) * a 0 +
      ∑ q ∈ Finset.range J,
        (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < i ∧ q + 1 ≤ K * r.val / k),
          (birthWt (⊤ : SimpleGraph (Fin k)) r : ℚ)) * (a (q + 1) - a q) := by
    calc _ = ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < i),
          ((birthWt (⊤ : SimpleGraph (Fin k)) r : ℚ) * a 0 +
           ∑ q ∈ Finset.range J,
             if q + 1 ≤ K * r.val / k then (birthWt (⊤ : SimpleGraph (Fin k)) r : ℚ) * (a (q + 1) - a q) else 0) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hri : r.val < i := (Finset.mem_filter.mp hr).2
          have hjr : K * r.val / k ≤ J := Nat.div_le_div_right (Nat.mul_le_mul_left K (le_of_lt hri))
          have hsub : (∑ q ∈ Finset.range J,
              if q + 1 ≤ K * r.val / k then (birthWt (⊤ : SimpleGraph (Fin k)) r : ℚ) * (a (q + 1) - a q) else 0) =
              (birthWt (⊤ : SimpleGraph (Fin k)) r : ℚ) *
              ∑ q ∈ Finset.range (K * r.val / k), (a (q + 1) - a q) := by
            rw [Finset.mul_sum, ← Finset.sum_filter]
            congr 1; ext q; simp only [mem_filter, mem_range]; omega
          rw [hsub, ← mul_add, ← htelescope]
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_filter, ← Finset.sum_mul]
          congr 1; congr 1; ext r; simp only [mem_filter, mem_univ, true_and]
  have hrhs_eq :
      ∑ q ∈ Finset.range (J + 1), (Fq K (q + 1) - Fq K q) * a q =
      (Fq K (J + 1) - Fq K 0) * a 0 +
      ∑ q ∈ Finset.range J, (Fq K (J + 1) - Fq K (q + 1)) * (a (q + 1) - a q) := by
    have hsum_F : ∀ q, q ≤ J →
        ∑ t ∈ Finset.range (q + 1), (Fq K (t + 1) - Fq K t) = Fq K (q + 1) - Fq K 0 := by
      intro q _
      induction q with
      | zero => simp
      | succ q ih => rw [Finset.sum_range_succ, ih (by omega)]; ring
    have htail_F : ∀ q, q < J →
        ∑ t ∈ (Finset.range (J + 1)).filter (fun t => q + 1 ≤ t), (Fq K (t + 1) - Fq K t) =
        Fq K (J + 1) - Fq K (q + 1) := by
      intro q hq
      have hdisj : Disjoint (Finset.range (q + 1)) ((Finset.range (J + 1)).filter (fun t => q + 1 ≤ t)) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        have := Finset.mem_range.mp h1; have := (Finset.mem_filter.mp h2).2; omega
      have hunion : Finset.range (q + 1) ∪ (Finset.range (J + 1)).filter (fun t => q + 1 ≤ t) =
          Finset.range (J + 1) := by
        ext t; simp only [mem_union, mem_range, mem_filter]; omega
      have h := Finset.sum_union hdisj (f := fun t => Fq K (t + 1) - Fq K t)
      rw [hunion, hsum_F J le_rfl, hsum_F q (by omega)] at h
      linarith
    calc _ = ∑ t ∈ Finset.range (J + 1),
          ((Fq K (t + 1) - Fq K t) * a 0 +
           ∑ q ∈ Finset.range J,
             if q + 1 ≤ t then (Fq K (t + 1) - Fq K t) * (a (q + 1) - a q) else 0) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have htJ : t ≤ J := by have := Finset.mem_range.mp ht; omega
          have hsub : (∑ q ∈ Finset.range J,
              if q + 1 ≤ t then (Fq K (t + 1) - Fq K t) * (a (q + 1) - a q) else 0) =
              (Fq K (t + 1) - Fq K t) * ∑ q ∈ Finset.range t, (a (q + 1) - a q) := by
            rw [Finset.mul_sum, ← Finset.sum_filter]
            congr 1; ext q; simp only [mem_filter, mem_range]; omega
          rw [hsub, ← mul_add, ← htelescope]
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_F J le_rfl, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [← Finset.sum_filter, ← Finset.sum_mul, htail_F q (Finset.mem_range.mp hq)]
  rw [hlhs_eq, hrhs_eq, mul_add, Finset.mul_sum]
  refine add_le_add ?_ ?_
  · have hb0 := sum_birthWt_tail_le k K i 0 hK hi (Nat.zero_le _)
    have hfilt0 : (Finset.univ.filter fun r : Fin k => r.val < i ∧ 0 ≤ K * r.val / k) =
        (Finset.univ.filter fun r : Fin k => r.val < i) := by
      ext r; simp
    rw [hfilt0] at hb0
    have ha0 := ha_nn 0 hK
    nlinarith
  · refine Finset.sum_le_sum fun q hq => ?_
    have hqJ : q < J := Finset.mem_range.mp hq
    have hbq := sum_birthWt_tail_le k K i (q + 1) hK hi (by omega)
    have hda : 0 ≤ a (q + 1) - a q := sub_nonneg.mpr (ha_mono q (by omega))
    nlinarith

/-! ### 3. Pure-`ℕ` Structural Bin Checker for `K_k` (ZERO `native_decide`) -/

def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

private lemma le_mul_cdiv (a b : ℕ) (hb : 0 < b) : a ≤ b * cdiv a b := by
  unfold cdiv
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  omega

def cliqueSD (K D cNum cDen kMin j : ℕ) : ℕ :=
  D - cdiv (D * (j + 1) ^ 3 * cDen) (2 * cNum * K ^ 3) - cdiv (D * cDen) (cNum * kMin * kMin)

def cliqueDF (K j : ℕ) : ℕ :=
  3 * K * (2 * j + 1) - 2 * (3 * j * j + 3 * j + 1)

def cliqueBxNum (K j : ℕ) : ℕ :=
  if 2 * j ≤ K ∧ K ≤ 2 * (j + 1) then K * K
  else 4 * max (j * (K - j)) ((j + 1) * (K - (j + 1)))

def cliquePDLoop (K D cNum cDen kMin : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, pD => pD
  | fuel + 1, j, pD =>
    let sD := cliqueSD K D cNum cDen kMin j
    let dF := cliqueDF K j
    let pD' := pD + cdiv (dF * cDen * D * D) (6 * K ^ 3 * cNum * sD)
    cliquePDLoop K D cNum cDen kMin fuel (j + 1) pD'

def cliqueBinLoop (K D cNum cDen kMin : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, j, pD =>
    let subD := cdiv (D * (j + 1) ^ 3 * cDen) (2 * cNum * K ^ 3)
    let epsD := cdiv (D * cDen) (cNum * kMin * kMin)
    if subD + epsD < D then
      let sD := D - subD - epsD
      let dF := cliqueDF K j
      let pD' := pD + cdiv (dF * cDen * D * D) (6 * K ^ 3 * cNum * sD)
      if pD' < sD && cliqueBxNum K j * cDen * D * D ≤ 4 * K * K * cNum * kMin * sD * (sD - pD') then
        cliqueBinLoop K D cNum cDen kMin fuel (j + 1) pD'
      else false
    else false

def cliqueBinCheck (K D cNum cDen kMin : ℕ) : Bool :=
  cliqueBinLoop K D cNum cDen kMin K 0 0

private lemma cliqueSD_anti (K D cNum cDen kMin q1 q2 : ℕ) (h : q1 ≤ q2) :
    cliqueSD K D cNum cDen kMin q2 ≤ cliqueSD K D cNum cDen kMin q1 := by
  unfold cliqueSD cdiv
  have hpow : (q1 + 1) ^ 3 ≤ (q2 + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hnum : D * (q1 + 1) ^ 3 * cDen ≤ D * (q2 + 1) ^ 3 * cDen :=
    Nat.mul_le_mul_right cDen (Nat.mul_le_mul_left D hpow)
  have hdiv : (D * (q1 + 1) ^ 3 * cDen + 2 * cNum * K ^ 3 - 1) / (2 * cNum * K ^ 3) ≤
      (D * (q2 + 1) ^ 3 * cDen + 2 * cNum * K ^ 3 - 1) / (2 * cNum * K ^ 3) :=
    Nat.div_le_div_right (by omega)
  omega

private lemma cliqueDF_cast (K j : ℕ) (hj : j < K) :
    (cliqueDF K j : ℚ) = 3 * (K : ℚ) * (2 * (j : ℚ) + 1) - 2 * (3 * (j : ℚ) ^ 2 + 3 * (j : ℚ) + 1) := by
  unfold cliqueDF
  have hle : 2 * (3 * j * j + 3 * j + 1) ≤ 3 * K * (2 * j + 1) := by nlinarith
  rw [Nat.cast_sub hle]
  push_cast; ring

private lemma cliqueBinLoop_props (K D cNum cDen kMin fuel j pD : ℕ)
    (hloop : cliqueBinLoop K D cNum cDen kMin fuel j pD = true) :
    ∀ offset < fuel,
      let q := j + offset
      let sD := cliqueSD K D cNum cDen kMin q
      let pD' := cliquePDLoop K D cNum cDen kMin (offset + 1) j pD
      0 < sD ∧ pD' < sD ∧
      cliqueBxNum K q * cDen * D * D ≤ 4 * K * K * cNum * kMin * sD * (sD - pD') := by
  induction fuel generalizing j pD with
  | zero => intro offset ho; omega
  | succ fuel ih =>
    unfold cliqueBinLoop at hloop
    dsimp only at hloop
    split_ifs at hloop with hsub hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hpD, hconv⟩
      intro offset ho
      cases offset with
      | zero =>
        simp only [Nat.add_zero, cliquePDLoop, cliqueSD]
        exact ⟨by omega, hpD, hconv⟩
      | succ off' =>
        have hstep := ih (j + 1) _ hloop off' (by omega)
        have hidx : j + 1 + off' = j + (off' + 1) := by omega
        have hp_eq : cliquePDLoop K D cNum cDen kMin (off' + 1 + 1) j pD =
            cliquePDLoop K D cNum cDen kMin (off' + 1) (j + 1)
              (pD + cdiv (cliqueDF K j * cDen * D * D) (6 * K ^ 3 * cNum * cliqueSD K D cNum cDen kMin j)) := by
          simp [cliquePDLoop, cliqueSD]
        rw [← hidx, hp_eq]
        exact hstep

private lemma cliquePDLoop_bound (K D cNum cDen kMin : ℕ)
    (hK : 0 < K) (hD : 0 < D) (hcN : 0 < cNum)
    (hpos : ∀ q < K, 0 < cliqueSD K D cNum cDen kMin q) :
    ∀ t ≤ K,
      (cDen : ℚ) / (cNum : ℚ) * ∑ q ∈ Finset.range t,
        (Fq K (q + 1) - Fq K q) * ((D : ℚ) / (cliqueSD K D cNum cDen kMin q : ℚ)) ≤
      (cliquePDLoop K D cNum cDen kMin t 0 0 : ℚ) / (D : ℚ) := by
  have hgen : ∀ (steps j pD : ℕ), j + steps ≤ K →
      (pD : ℚ) / (D : ℚ) + (cDen : ℚ) / (cNum : ℚ) *
        ∑ off ∈ Finset.range steps,
          (Fq K (j + off + 1) - Fq K (j + off)) *
          ((D : ℚ) / (cliqueSD K D cNum cDen kMin (j + off) : ℚ)) ≤
      (cliquePDLoop K D cNum cDen kMin steps j pD : ℚ) / (D : ℚ) := by
    intro steps
    induction steps with
    | zero => intro j pD _; simp [cliquePDLoop]
    | succ steps ih =>
      intro j pD hle
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hterm_le : (cDen : ℚ) / (cNum : ℚ) *
          ((Fq K (j + 1) - Fq K j) * ((D : ℚ) / (cliqueSD K D cNum cDen kMin j : ℚ))) ≤
          (cdiv (cliqueDF K j * cDen * D * D)
            (6 * K ^ 3 * cNum * cliqueSD K D cNum cDen kMin j) : ℚ) / (D : ℚ) := by
        rw [Fq_sub_eq K j hK, ← cliqueDF_cast K j (by omega)]
        set sD := cliqueSD K D cNum cDen kMin j
        have hsD_pos : 0 < sD := hpos j (by omega)
        have hdenom_pos : 0 < 6 * K ^ 3 * cNum * sD := by positivity
        have hceil := le_mul_cdiv (cliqueDF K j * cDen * D * D) (6 * K ^ 3 * cNum * sD) hdenom_pos
        have hceil_q : (cliqueDF K j * cDen * D * D : ℚ) ≤
            (6 * K ^ 3 * cNum * sD : ℚ) *
            (cdiv (cliqueDF K j * cDen * D * D) (6 * K ^ 3 * cNum * sD) : ℚ) := by
          exact_mod_cast hceil
        have hDq : (0 : ℚ) < D := by exact_mod_cast hD
        have hKq : (0 : ℚ) < K := by exact_mod_cast hK
        have hcNq : (0 : ℚ) < cNum := by exact_mod_cast hcN
        have hsDq : (0 : ℚ) < sD := by exact_mod_cast hsD_pos
        rw [show (cDen : ℚ) / (cNum : ℚ) *
            ((cliqueDF K j : ℚ) / (6 * (K : ℚ) ^ 3) * ((D : ℚ) / (sD : ℚ))) =
            (cliqueDF K j * cDen * D * D : ℚ) / ((6 * (K : ℚ) ^ 3 * (cNum : ℚ) * (sD : ℚ)) * (D : ℚ)) by
              field_simp [ne_of_gt hcNq, ne_of_gt hKq, ne_of_gt hsDq, ne_of_gt hDq]]
        rw [div_le_div_iff₀ (by positivity) hDq]
        nlinarith
      have hrest_eq : ∑ off ∈ Finset.range steps,
          (Fq K (j + (off + 1) + 1) - Fq K (j + (off + 1))) *
          ((D : ℚ) / (cliqueSD K D cNum cDen kMin (j + (off + 1)) : ℚ)) =
          ∑ off ∈ Finset.range steps,
          (Fq K (j + 1 + off + 1) - Fq K (j + 1 + off)) *
          ((D : ℚ) / (cliqueSD K D cNum cDen kMin (j + 1 + off) : ℚ)) := by
        refine Finset.sum_congr rfl fun off _ => ?_
        have hidx : j + (off + 1) = j + 1 + off := by omega
        rw [hidx]
      have hih := ih (j + 1)
        (pD + cdiv (cliqueDF K j * cDen * D * D) (6 * K ^ 3 * cNum * cliqueSD K D cNum cDen kMin j))
        (by omega)
      rw [hrest_eq]
      simp only [cliquePDLoop]
      have hsplit : ((pD + cdiv (cliqueDF K j * cDen * D * D)
          (6 * K ^ 3 * cNum * cliqueSD K D cNum cDen kMin j) : ℕ) : ℚ) / (D : ℚ) =
          (pD : ℚ) / (D : ℚ) + (cdiv (cliqueDF K j * cDen * D * D)
          (6 * K ^ 3 * cNum * cliqueSD K D cNum cDen kMin j) : ℚ) / (D : ℚ) := by
        push_cast; ring
      rw [hsplit] at hih
      linarith
  intro t ht
  have h := hgen t 0 0 (by omega)
  simpa using h

private lemma quad_le_cliqueBxNum (K k i : ℕ) (hK : 0 < K) (hi : i < k) :
    4 * (K : ℚ) ^ 2 * (i : ℚ) * ((k - 1 - i : ℕ) : ℚ) ≤ (k : ℚ) ^ 2 * (cliqueBxNum K (K * i / k) : ℚ) := by
  have hk_pos : 0 < k := by omega
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk_pos
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  set j := K * i / k with hj_def
  have hj_lt : j < K := (Nat.div_lt_iff_lt_mul hk_pos).mpr (Nat.mul_lt_mul_of_pos_left hi hK)
  have hsub : ((k - 1 - i : ℕ) : ℚ) ≤ (k : ℚ) - (i : ℚ) := by
    have : (k - 1 - i : ℕ) ≤ k - i := by omega
    calc ((k - 1 - i : ℕ) : ℚ) ≤ ((k - i : ℕ) : ℚ) := by exact_mod_cast this
      _ = (k : ℚ) - (i : ℚ) := Nat.cast_sub (by omega)
  have hstep1 : (i : ℚ) * ((k - 1 - i : ℕ) : ℚ) ≤ (i : ℚ) * ((k : ℚ) - (i : ℚ)) :=
    mul_le_mul_of_nonneg_left hsub (by positivity)
  have hlo : (j : ℚ) * (k : ℚ) ≤ (K : ℚ) * (i : ℚ) := by
    have hnat : j * k ≤ K * i := by rw [hj_def]; exact Nat.div_mul_le_self (K * i) k
    exact_mod_cast hnat
  have hhi : (K : ℚ) * (i : ℚ) ≤ ((j + 1 : ℕ) : ℚ) * (k : ℚ) := by
    have hnat : K * i ≤ (j + 1) * k := by
      have h1 := Nat.div_add_mod (K * i) k
      have h2 := Nat.mod_lt (K * i) hk_pos
      rw [← hj_def] at h1
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j k]
      omega
    exact_mod_cast hnat
  unfold cliqueBxNum
  split_ifs with hmid
  · push_cast
    have hsq : 0 ≤ (2 * (i : ℚ) - (k : ℚ)) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg (K : ℚ)]
  · have hcases : K < 2 * j ∨ 2 * (j + 1) < K := by omega
    have hmax1 : (j : ℚ) * ((K - j : ℕ) : ℚ) ≤ (max (j * (K - j)) ((j + 1) * (K - (j + 1))) : ℕ) := by
      exact_mod_cast Nat.le_max_left (j * (K - j)) ((j + 1) * (K - (j + 1)))
    have hmax2 : ((j + 1 : ℕ) : ℚ) * ((K - (j + 1) : ℕ) : ℚ) ≤ (max (j * (K - j)) ((j + 1) * (K - (j + 1))) : ℕ) := by
      exact_mod_cast Nat.le_max_right (j * (K - j)) ((j + 1) * (K - (j + 1)))
    have hKj : ((K - j : ℕ) : ℚ) = (K : ℚ) - (j : ℚ) := Nat.cast_sub (by omega)
    have hKj1 : ((K - (j + 1) : ℕ) : ℚ) = (K : ℚ) - ((j + 1 : ℕ) : ℚ) := Nat.cast_sub (by omega)
    rw [hKj] at hmax1; rw [hKj1] at hmax2
    have hcast_eq : ((4 * max (j * (K - j)) ((j + 1) * (K - (j + 1))) : ℕ) : ℚ) =
        4 * ((max (j * (K - j)) ((j + 1) * (K - (j + 1))) : ℕ) : ℚ) := by
      rw [Nat.cast_mul]; norm_num
    have hprod_eq : ((K : ℚ) * (i : ℚ)) * ((K : ℚ) * (k : ℚ) - (K : ℚ) * (i : ℚ)) =
        (K : ℚ) ^ 2 * ((i : ℚ) * ((k : ℚ) - (i : ℚ))) := by ring
    rcases hcases with hgt | hlt
    · have hgtq : (K : ℚ) < 2 * (j : ℚ) := by exact_mod_cast hgt
      have hdiff : ((j : ℚ) * (k : ℚ)) * ((K : ℚ) * (k : ℚ) - (j : ℚ) * (k : ℚ)) -
          ((K : ℚ) * (i : ℚ)) * ((K : ℚ) * (k : ℚ) - (K : ℚ) * (i : ℚ)) =
          ((K : ℚ) * (i : ℚ) - (j : ℚ) * (k : ℚ)) * ((K : ℚ) * (i : ℚ) + (j : ℚ) * (k : ℚ) - (K : ℚ) * (k : ℚ)) := by
        ring
      have hf1 : 0 ≤ (K : ℚ) * (i : ℚ) - (j : ℚ) * (k : ℚ) := by linarith
      have hf2 : 0 ≤ (K : ℚ) * (i : ℚ) + (j : ℚ) * (k : ℚ) - (K : ℚ) * (k : ℚ) := by nlinarith
      have hquad : ((K : ℚ) * (i : ℚ)) * ((K : ℚ) * (k : ℚ) - (K : ℚ) * (i : ℚ)) ≤
          ((j : ℚ) * (k : ℚ)) * ((K : ℚ) * (k : ℚ) - (j : ℚ) * (k : ℚ)) := by
        have := mul_nonneg hf1 hf2; linarith
      have hrhs_eq : ((j : ℚ) * (k : ℚ)) * ((K : ℚ) * (k : ℚ) - (j : ℚ) * (k : ℚ)) =
          (k : ℚ) ^ 2 * ((j : ℚ) * ((K : ℚ) - (j : ℚ))) := by ring
      calc 4 * (K : ℚ) ^ 2 * (i : ℚ) * ((k - 1 - i : ℕ) : ℚ)
          ≤ 4 * (K : ℚ) ^ 2 * ((i : ℚ) * ((k : ℚ) - (i : ℚ))) := by nlinarith
        _ = 4 * (((K : ℚ) * (i : ℚ)) * ((K : ℚ) * (k : ℚ) - (K : ℚ) * (i : ℚ))) := by rw [hprod_eq]; ring
        _ ≤ 4 * ((k : ℚ) ^ 2 * ((j : ℚ) * ((K : ℚ) - (j : ℚ)))) := by rw [← hrhs_eq]; linarith
        _ ≤ (k : ℚ) ^ 2 * ((4 * max (j * (K - j)) ((j + 1) * (K - (j + 1))) : ℕ) : ℚ) := by
            have h4 := mul_le_mul_of_nonneg_left hmax1 (by positivity : (0 : ℚ) ≤ 4 * (k : ℚ) ^ 2)
            rw [hcast_eq]; linarith
    · have hltq : 2 * ((j + 1 : ℕ) : ℚ) < (K : ℚ) := by exact_mod_cast hlt
      have hdiff : (((j + 1 : ℕ) : ℚ) * (k : ℚ)) * ((K : ℚ) * (k : ℚ) - ((j + 1 : ℕ) : ℚ) * (k : ℚ)) -
          ((K : ℚ) * (i : ℚ)) * ((K : ℚ) * (k : ℚ) - (K : ℚ) * (i : ℚ)) =
          (((j + 1 : ℕ) : ℚ) * (k : ℚ) - (K : ℚ) * (i : ℚ)) *
          ((K : ℚ) * (k : ℚ) - (K : ℚ) * (i : ℚ) - ((j + 1 : ℕ) : ℚ) * (k : ℚ)) := by
        ring
      have hf1 : 0 ≤ ((j + 1 : ℕ) : ℚ) * (k : ℚ) - (K : ℚ) * (i : ℚ) := by linarith
      have hf2 : 0 ≤ (K : ℚ) * (k : ℚ) - (K : ℚ) * (i : ℚ) - ((j + 1 : ℕ) : ℚ) * (k : ℚ) := by nlinarith
      have hquad : ((K : ℚ) * (i : ℚ)) * ((K : ℚ) * (k : ℚ) - (K : ℚ) * (i : ℚ)) ≤
          (((j + 1 : ℕ) : ℚ) * (k : ℚ)) * ((K : ℚ) * (k : ℚ) - ((j + 1 : ℕ) : ℚ) * (k : ℚ)) := by
        have := mul_nonneg hf1 hf2; linarith
      have hrhs_eq : (((j + 1 : ℕ) : ℚ) * (k : ℚ)) * ((K : ℚ) * (k : ℚ) - ((j + 1 : ℕ) : ℚ) * (k : ℚ)) =
          (k : ℚ) ^ 2 * (((j + 1 : ℕ) : ℚ) * ((K : ℚ) - ((j + 1 : ℕ) : ℚ))) := by ring
      calc 4 * (K : ℚ) ^ 2 * (i : ℚ) * ((k - 1 - i : ℕ) : ℚ)
          ≤ 4 * (K : ℚ) ^ 2 * ((i : ℚ) * ((k : ℚ) - (i : ℚ))) := by nlinarith
        _ = 4 * (((K : ℚ) * (i : ℚ)) * ((K : ℚ) * (k : ℚ) - (K : ℚ) * (i : ℚ))) := by rw [hprod_eq]; ring
        _ ≤ 4 * ((k : ℚ) ^ 2 * (((j + 1 : ℕ) : ℚ) * ((K : ℚ) - ((j + 1 : ℕ) : ℚ)))) := by rw [← hrhs_eq]; linarith
        _ ≤ (k : ℚ) ^ 2 * ((4 * max (j * (K - j)) ((j + 1) * (K - (j + 1))) : ℕ) : ℚ) := by
            have h4 := mul_le_mul_of_nonneg_left hmax2 (by positivity : (0 : ℚ) ≤ 4 * (k : ℚ) ^ 2)
            rw [hcast_eq]; linarith

/-! ### 4. Soundness Bridge to `hasRainbow_of_consumption_potential` -/

private lemma clique_S_le_avail {n m t k : ℕ} (hn : n = m * t + 1) (ht : 1 ≤ t) (hk : 2 ≤ k)
    (K D cNum cDen kMin : ℕ) (hK : 0 < K) (hD : 0 < D) (hcN : 0 < cNum) (_hcD : 0 < cDen)
    (hkMin : 1 ≤ kMin) (hk_ge : kMin ≤ k) (hm : cNum * k ^ 3 ≤ cDen * m)
    (i : Fin k) (hsD_pos : 0 < cliqueSD K D cNum cDen kMin (K * i.val / k)) :
    (m : ℚ) * (t : ℚ) * ((cliqueSD K D cNum cDen kMin (K * i.val / k) : ℚ) / (D : ℚ)) ≤
    (n : ℚ) - (i.val : ℚ) -
    (backDeg (⊤ : SimpleGraph (Fin k)) i * prevEdges (⊤ : SimpleGraph (Fin k)) i.val * t : ℚ) := by
  set j := K * i.val / k with hj_def
  set subD := cdiv (D * (j + 1) ^ 3 * cDen) (2 * cNum * K ^ 3)
  set epsD := cdiv (D * cDen) (cNum * kMin * kMin)
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  have hcNq : (0 : ℚ) < cNum := by exact_mod_cast hcN
  have hkq : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have htq : (0 : ℚ) < t := by exact_mod_cast (by omega : 0 < t)
  have hkmq : (0 : ℚ) < kMin := by exact_mod_cast hkMin
  have hkq3 : (cNum : ℚ) * (k : ℚ) ^ 3 ≤ (cDen : ℚ) * (m : ℚ) := by exact_mod_cast hm
  have hmt_nn : (0 : ℚ) ≤ (m : ℚ) * (t : ℚ) := by positivity
  have hi_le : (i.val : ℚ) * (K : ℚ) ≤ ((j + 1 : ℕ) : ℚ) * (k : ℚ) := by
    have hnat : i.val * K ≤ (j + 1) * k := by
      have h1 := Nat.div_add_mod (K * i.val) k
      have h2 := Nat.mod_lt (K * i.val) (by omega : 0 < k)
      rw [← hj_def] at h1
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j k, Nat.mul_comm i.val K]
      omega
    exact_mod_cast hnat
  have hsub_le : (backDeg (⊤ : SimpleGraph (Fin k)) i * prevEdges (⊤ : SimpleGraph (Fin k)) i.val * t : ℚ) ≤
      (m : ℚ) * (t : ℚ) * (subD : ℚ) / (D : ℚ) := by
    have hpe2 := two_mul_prevEdges_top k i.val (le_of_lt i.isLt)
    have hbd := backDeg_top k i
    have hnat2 : 2 * (backDeg (⊤ : SimpleGraph (Fin k)) i * prevEdges (⊤ : SimpleGraph (Fin k)) i.val) ≤ i.val ^ 3 := by
      rw [hbd]
      have h1 : 2 * (i.val * prevEdges (⊤ : SimpleGraph (Fin k)) i.val) =
          i.val * (2 * prevEdges (⊤ : SimpleGraph (Fin k)) i.val) := by ring
      rw [h1, hpe2]
      calc i.val * (i.val * (i.val - 1)) ≤ i.val * (i.val * i.val) :=
            Nat.mul_le_mul_left i.val (Nat.mul_le_mul_left i.val (Nat.sub_le i.val 1))
        _ = i.val ^ 3 := by ring
    have hnat2q : 2 * ((backDeg (⊤ : SimpleGraph (Fin k)) i : ℚ) * (prevEdges (⊤ : SimpleGraph (Fin k)) i.val : ℚ)) ≤
        (i.val : ℚ) ^ 3 := by exact_mod_cast hnat2
    have hpow3 : (i.val : ℚ) ^ 3 * (K : ℚ) ^ 3 ≤ ((j + 1 : ℕ) : ℚ) ^ 3 * (k : ℚ) ^ 3 := by
      have h := pow_le_pow_left₀ (by positivity) hi_le 3
      calc (i.val : ℚ) ^ 3 * (K : ℚ) ^ 3 = ((i.val : ℚ) * (K : ℚ)) ^ 3 := by ring
        _ ≤ (((j + 1 : ℕ) : ℚ) * (k : ℚ)) ^ 3 := h
        _ = ((j + 1 : ℕ) : ℚ) ^ 3 * (k : ℚ) ^ 3 := by ring
    have hceil : D * (j + 1) ^ 3 * cDen ≤ (2 * cNum * K ^ 3) * subD :=
      le_mul_cdiv (D * (j + 1) ^ 3 * cDen) (2 * cNum * K ^ 3) (by positivity)
    have hceil_q : (D : ℚ) * ((j + 1 : ℕ) : ℚ) ^ 3 * (cDen : ℚ) ≤
        (2 * (cNum : ℚ) * (K : ℚ) ^ 3) * (subD : ℚ) := by exact_mod_cast hceil
    have haux1 : ((backDeg (⊤ : SimpleGraph (Fin k)) i : ℚ) * (prevEdges (⊤ : SimpleGraph (Fin k)) i.val : ℚ)) *
        (2 * (cNum : ℚ) * (K : ℚ) ^ 3 * (D : ℚ)) ≤
        (D : ℚ) * ((j + 1 : ℕ) : ℚ) ^ 3 * ((cNum : ℚ) * (k : ℚ) ^ 3) := by
      have h2 := mul_le_mul_of_nonneg_right hnat2q (by positivity : (0 : ℚ) ≤ (cNum : ℚ) * (K : ℚ) ^ 3 * (D : ℚ))
      have h3 := mul_le_mul_of_nonneg_right hpow3 (by positivity : (0 : ℚ) ≤ (cNum : ℚ) * (D : ℚ))
      linarith
    have haux2 : (D : ℚ) * ((j + 1 : ℕ) : ℚ) ^ 3 * ((cNum : ℚ) * (k : ℚ) ^ 3) ≤
        (m : ℚ) * (2 * (cNum : ℚ) * (K : ℚ) ^ 3) * (subD : ℚ) := by
      have h2 := mul_le_mul_of_nonneg_left hkq3 (by positivity : (0 : ℚ) ≤ (D : ℚ) * ((j + 1 : ℕ) : ℚ) ^ 3)
      have h3 := mul_le_mul_of_nonneg_left hceil_q (by positivity : (0 : ℚ) ≤ (m : ℚ))
      linarith
    have hcoef_pos : (0 : ℚ) < 2 * (cNum : ℚ) * (K : ℚ) ^ 3 := by positivity
    have hmain : ((backDeg (⊤ : SimpleGraph (Fin k)) i : ℚ) * (prevEdges (⊤ : SimpleGraph (Fin k)) i.val : ℚ)) * (D : ℚ) ≤
        (m : ℚ) * (subD : ℚ) := by nlinarith
    rw [le_div_iff₀ hDq]
    have ht_mul := mul_le_mul_of_nonneg_right hmain (le_of_lt htq)
    linarith
  have heps_le : (i.val : ℚ) ≤ (m : ℚ) * (t : ℚ) * (epsD : ℚ) / (D : ℚ) := by
    have hceil : D * cDen ≤ (cNum * kMin * kMin) * epsD :=
      le_mul_cdiv (D * cDen) (cNum * kMin * kMin) (by positivity)
    have hceil_q : (D : ℚ) * (cDen : ℚ) ≤ (cNum : ℚ) * (kMin : ℚ) * (kMin : ℚ) * (epsD : ℚ) := by
      exact_mod_cast hceil
    have hkmin_le : (kMin : ℚ) ≤ k := by exact_mod_cast hk_ge
    have hk_m : (cNum : ℚ) * (kMin : ℚ) * (kMin : ℚ) * (k : ℚ) ≤ (cDen : ℚ) * (m : ℚ) := by
      have h1 : (kMin : ℚ) * (kMin : ℚ) ≤ (k : ℚ) * (k : ℚ) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ (cNum : ℚ) * (k : ℚ))
      linarith
    have hi_le_k : (i.val : ℚ) ≤ k := by exact_mod_cast le_of_lt i.isLt
    have hpos_f : (0 : ℚ) < (cNum : ℚ) * (kMin : ℚ) * (kMin : ℚ) := by positivity
    have hmain : (i.val : ℚ) * (D : ℚ) ≤ (m : ℚ) * (epsD : ℚ) := by
      have h1 := mul_le_mul_of_nonneg_right hk_m (le_of_lt hDq)
      have h2 := mul_le_mul_of_nonneg_left hceil_q (by positivity : (0 : ℚ) ≤ (m : ℚ))
      have h3 := mul_le_mul_of_nonneg_left hi_le_k (by positivity : (0 : ℚ) ≤ (cNum : ℚ) * (kMin : ℚ) * (kMin : ℚ) * (D : ℚ))
      nlinarith
    have ht1q : (1 : ℚ) ≤ t := by exact_mod_cast ht
    rw [le_div_iff₀ hDq]
    nlinarith [mul_nonneg (by positivity : (0 : ℚ) ≤ (m : ℚ)) (by positivity : (0 : ℚ) ≤ (epsD : ℚ))]
  have hsd_sub : (cliqueSD K D cNum cDen kMin j : ℚ) ≤ (D : ℚ) - (subD : ℚ) - (epsD : ℚ) := by
    have hsub_lt : subD + epsD < D := by unfold cliqueSD at hsD_pos; omega
    unfold cliqueSD
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hnq : (n : ℚ) = (m : ℚ) * (t : ℚ) + 1 := by exact_mod_cast hn
  rw [hnq]
  have hmul_sd : (m : ℚ) * (t : ℚ) * ((cliqueSD K D cNum cDen kMin j : ℚ) / (D : ℚ)) ≤
      (m : ℚ) * (t : ℚ) - (m : ℚ) * (t : ℚ) * (subD : ℚ) / (D : ℚ) -
      (m : ℚ) * (t : ℚ) * (epsD : ℚ) / (D : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_left hsd_sub hmt_nn
    rw [show (m : ℚ) * (t : ℚ) * ((cliqueSD K D cNum cDen kMin j : ℚ) / (D : ℚ)) =
        (m : ℚ) * (t : ℚ) * (cliqueSD K D cNum cDen kMin j : ℚ) / (D : ℚ) by ring]
    rw [show (m : ℚ) * (t : ℚ) - (m : ℚ) * (t : ℚ) * (subD : ℚ) / (D : ℚ) -
        (m : ℚ) * (t : ℚ) * (epsD : ℚ) / (D : ℚ) =
        (m : ℚ) * (t : ℚ) * ((D : ℚ) - (subD : ℚ) - (epsD : ℚ)) / (D : ℚ) by
          field_simp [ne_of_gt hDq]]
    exact div_le_div_of_nonneg_right h1 (le_of_lt hDq)
  linarith

theorem hasRainbow_clique_of_binCheck {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (hk : 2 ≤ k)
    (K D cNum cDen kMin : ℕ) (hK : 0 < K) (hD : 0 < D) (hcN : 0 < cNum) (_hcD : 0 < cDen)
    (hkMin : 1 ≤ kMin) (hk_ge : kMin ≤ k)
    (hm : cNum * k ^ 3 ≤ cDen * m)
    (hchk : cliqueBinCheck K D cNum cDen kMin = true) :
    HasRainbow c (⊤ : SimpleGraph (Fin k)) := by
  have hprops := cliqueBinLoop_props K D cNum cDen kMin K 0 0 hchk
  have hm_pos : 0 < m := by nlinarith [Nat.one_le_pow 3 k (by omega)]
  have hmt_pos : (0 : ℚ) < (m : ℚ) * (t : ℚ) := by exact_mod_cast (by nlinarith : 0 < m * t)
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  have hcNq : (0 : ℚ) < cNum := by exact_mod_cast hcN
  have hkmq : (0 : ℚ) < kMin := by exact_mod_cast hkMin
  have hkq : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have htq : (0 : ℚ) < t := by exact_mod_cast (by omega : 0 < t)
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm_pos
  have hkq3 : (cNum : ℚ) * (k : ℚ) ^ 3 ≤ (cDen : ℚ) * (m : ℚ) := by exact_mod_cast hm
  have hpos_sd : ∀ q < K, 0 < cliqueSD K D cNum cDen kMin q := fun q hq => by
    have := (hprops q hq).1; simpa using this
  let S : Fin k → ℚ := fun i =>
    (m : ℚ) * (t : ℚ) * ((cliqueSD K D cNum cDen kMin (K * i.val / k) : ℚ) / (D : ℚ))
  let P : Fin k → ℚ := fun i =>
    ((t : ℚ) - 1) * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val),
      (birthWt (⊤ : SimpleGraph (Fin k)) j : ℚ) *
      ((m - prevEdges (⊤ : SimpleGraph (Fin k)) j.val : ℕ) : ℚ) * (t : ℚ) / S j
  have hS_def : ∀ i : Fin k, backDeg (⊤ : SimpleGraph (Fin k)) i ≠ 0 ∨ birthWt (⊤ : SimpleGraph (Fin k)) i ≠ 0 →
      S i ≤ (n : ℚ) - (i.val : ℚ) -
      (backDeg (⊤ : SimpleGraph (Fin k)) i * prevEdges (⊤ : SimpleGraph (Fin k)) i.val * t : ℚ) :=
    fun i _ => clique_S_le_avail hn ht hk K D cNum cDen kMin hK hD hcN _hcD hkMin hk_ge hm i
      (hpos_sd _ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.mul_lt_mul_of_pos_left i.isLt hK)))
  have hkn : k ≤ n := by
    let ilast : Fin k := ⟨k - 1, by omega⟩
    have hj_lt : K * ilast.val / k < K :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.mul_lt_mul_of_pos_left ilast.isLt hK)
    have hlast_pos : (0 : ℚ) < cliqueSD K D cNum cDen kMin (K * ilast.val / k) := by
      exact_mod_cast hpos_sd _ hj_lt
    have havail := clique_S_le_avail hn ht hk K D cNum cDen kMin hK hD hcN _hcD hkMin hk_ge hm ilast
      (hpos_sd _ hj_lt)
    have hSpos : (0 : ℚ) < (m : ℚ) * (t : ℚ) * ((cliqueSD K D cNum cDen kMin (K * ilast.val / k) : ℚ) / (D : ℚ)) := by
      positivity
    have hnn : (0 : ℚ) ≤ (backDeg (⊤ : SimpleGraph (Fin k)) ilast *
        prevEdges (⊤ : SimpleGraph (Fin k)) ilast.val * t : ℚ) := by positivity
    have hlt : (ilast.val : ℚ) < (n : ℚ) := by linarith
    have hlt_n : k - 1 < n := by exact_mod_cast hlt
    omega
  have hP_le : ∀ i : Fin k,
      P i ≤ (m : ℚ) * (t : ℚ) * ((cliquePDLoop K D cNum cDen kMin (K * i.val / k + 1) 0 0 : ℚ) / (D : ℚ)) := by
    intro i
    set j := K * i.val / k
    have hj_lt : j < K := (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.mul_lt_mul_of_pos_left i.isLt hK)
    let a : ℕ → ℚ := fun q => (D : ℚ) / (cliqueSD K D cNum cDen kMin q : ℚ)
    have ha_nn : ∀ q, q < K → 0 ≤ a q := fun q hq => by
      dsimp [a]; have : (0 : ℚ) < cliqueSD K D cNum cDen kMin q := by exact_mod_cast hpos_sd q hq
      positivity
    have ha_mono : ∀ q, q + 1 < K → a q ≤ a (q + 1) := fun q hq => by
      dsimp [a]
      apply div_le_div_of_nonneg_left (le_of_lt hDq)
      · exact_mod_cast hpos_sd (q + 1) hq
      · exact_mod_cast cliqueSD_anti K D cNum cDen kMin q (q + 1) (by omega)
    have hstep1 : P i ≤ (t : ℚ) * ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < i.val),
        (birthWt (⊤ : SimpleGraph (Fin k)) r : ℚ) * a (K * r.val / k) := by
      dsimp [P]
      have hsum_le : ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < i.val),
          (birthWt (⊤ : SimpleGraph (Fin k)) r : ℚ) *
          ((m - prevEdges (⊤ : SimpleGraph (Fin k)) r.val : ℕ) : ℚ) * (t : ℚ) / S r ≤
          ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < i.val),
          (birthWt (⊤ : SimpleGraph (Fin k)) r : ℚ) * a (K * r.val / k) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hqr : K * r.val / k < K := (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.mul_lt_mul_of_pos_left r.isLt hK)
        have hsr_pos : (0 : ℚ) < cliqueSD K D cNum cDen kMin (K * r.val / k) := by
          exact_mod_cast hpos_sd _ hqr
        have hm_le : ((m - prevEdges (⊤ : SimpleGraph (Fin k)) r.val : ℕ) : ℚ) ≤ (m : ℚ) := by
          exact_mod_cast Nat.sub_le m _
        have hSr_eq : S r = (m : ℚ) * (t : ℚ) * ((cliqueSD K D cNum cDen kMin (K * r.val / k) : ℚ) / (D : ℚ)) := rfl
        rw [hSr_eq]
        calc (birthWt (⊤ : SimpleGraph (Fin k)) r : ℚ) *
              ((m - prevEdges (⊤ : SimpleGraph (Fin k)) r.val : ℕ) : ℚ) * (t : ℚ) /
              ((m : ℚ) * (t : ℚ) * ((cliqueSD K D cNum cDen kMin (K * r.val / k) : ℚ) / (D : ℚ)))
            ≤ (birthWt (⊤ : SimpleGraph (Fin k)) r : ℚ) * (m : ℚ) * (t : ℚ) /
              ((m : ℚ) * (t : ℚ) * ((cliqueSD K D cNum cDen kMin (K * r.val / k) : ℚ) / (D : ℚ))) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le (by positivity)) (le_of_lt htq)
          _ = (birthWt (⊤ : SimpleGraph (Fin k)) r : ℚ) * a (K * r.val / k) := by
              dsimp [a]; field_simp [ne_of_gt hmq, ne_of_gt htq, ne_of_gt hsr_pos, ne_of_gt hDq]
      have hsum_nn : 0 ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < i.val),
          (birthWt (⊤ : SimpleGraph (Fin k)) r : ℚ) * a (K * r.val / k) :=
        Finset.sum_nonneg fun r _ => mul_nonneg (by positivity)
          (ha_nn _ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.mul_lt_mul_of_pos_left r.isLt hK)))
      have ht1_nn : (0 : ℚ) ≤ (t : ℚ) - 1 := by exact_mod_cast (by omega : (0 : ℤ) ≤ (t : ℤ) - 1)
      nlinarith
    have habel := abel_clique_sum_le k K i.val hK i.isLt a ha_nn ha_mono
    have hpd := cliquePDLoop_bound K D cNum cDen kMin hK hD hcN hpos_sd (j + 1) (by omega)
    have hsum_F_nn : 0 ≤ ∑ q ∈ Finset.range (j + 1), (Fq K (q + 1) - Fq K q) * a q := by
      refine Finset.sum_nonneg fun q hq => ?_
      have hqJ : q ≤ j := by have := Finset.mem_range.mp hq; omega
      refine mul_nonneg ?_ (ha_nn q (by omega))
      have := gClique_mono (x := (q : ℚ) / (K : ℚ)) (y := ((q + 1 : ℕ) : ℚ) / (K : ℚ))
        (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ q) (le_of_lt hKq))
        (by rw [div_le_one hKq]; exact_mod_cast (by omega : q + 1 ≤ K))
      unfold Fq; linarith
    have hk3_le : (k : ℚ) ^ 3 ≤ (m : ℚ) * ((cDen : ℚ) / (cNum : ℚ)) := by
      rw [mul_div_assoc', le_div_iff₀ hcNq]; linarith
    calc P i
        ≤ (t : ℚ) * ((k : ℚ) ^ 3 * ∑ q ∈ Finset.range (j + 1), (Fq K (q + 1) - Fq K q) * a q) :=
          le_trans hstep1 (mul_le_mul_of_nonneg_left habel (le_of_lt htq))
      _ ≤ (t : ℚ) * ((m : ℚ) * ((cDen : ℚ) / (cNum : ℚ)) *
            ∑ q ∈ Finset.range (j + 1), (Fq K (q + 1) - Fq K q) * a q) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt htq)
          nlinarith
      _ = (m : ℚ) * (t : ℚ) * ((cDen : ℚ) / (cNum : ℚ) *
            ∑ q ∈ Finset.range (j + 1), (Fq K (q + 1) - Fq K q) * a q) := by ring
      _ ≤ (m : ℚ) * (t : ℚ) * ((cliquePDLoop K D cNum cDen kMin (j + 1) 0 0 : ℚ) / (D : ℚ)) :=
          mul_le_mul_of_nonneg_left hpd (le_of_lt hmt_pos)
  refine hasRainbow_of_consumption_potential c hn ht (⊤ : SimpleGraph (Fin k)) hkn S P hS_def
    (fun _ => rfl) ?_ ?_ ?_
  · intro i _
    set j := K * i.val / k
    have hj_lt : j < K := (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.mul_lt_mul_of_pos_left i.isLt hK)
    have hp := (hprops j hj_lt).2.1
    simp only [Nat.zero_add] at hp
    have hpq : (cliquePDLoop K D cNum cDen kMin (j + 1) 0 0 : ℚ) < (cliqueSD K D cNum cDen kMin j : ℚ) := by
      exact_mod_cast hp
    have h1 := hP_le i
    show P i < (m : ℚ) * (t : ℚ) * ((cliqueSD K D cNum cDen kMin j : ℚ) / (D : ℚ))
    have h2 : (m : ℚ) * (t : ℚ) * ((cliquePDLoop K D cNum cDen kMin (j + 1) 0 0 : ℚ) / (D : ℚ)) <
        (m : ℚ) * (t : ℚ) * ((cliqueSD K D cNum cDen kMin j : ℚ) / (D : ℚ)) :=
      mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hpq hDq) hmt_pos
    linarith
  · intro i _
    set j := K * i.val / k
    have hj_lt : j < K := (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.mul_lt_mul_of_pos_left i.isLt hK)
    have : (0 : ℚ) < cliqueSD K D cNum cDen kMin j := by exact_mod_cast hpos_sd j hj_lt
    show 0 < (m : ℚ) * (t : ℚ) * ((cliqueSD K D cNum cDen kMin j : ℚ) / (D : ℚ))
    positivity
  · intro i _
    set j := K * i.val / k
    have hj_lt : j < K := (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.mul_lt_mul_of_pos_left i.isLt hK)
    have hconv_nat := (hprops j hj_lt).2.2
    have hpd_lt := (hprops j hj_lt).2.1
    simp only [Nat.zero_add] at hconv_nat hpd_lt
    have hconv_q : (cliqueBxNum K j : ℚ) * (cDen : ℚ) * (D : ℚ) ^ 2 ≤
        4 * (K : ℚ) ^ 2 * (cNum : ℚ) * (kMin : ℚ) *
        (cliqueSD K D cNum cDen kMin j : ℚ) *
        ((cliqueSD K D cNum cDen kMin j : ℚ) - (cliquePDLoop K D cNum cDen kMin (j + 1) 0 0 : ℚ)) := by
      have hsub : ((cliqueSD K D cNum cDen kMin j - cliquePDLoop K D cNum cDen kMin (j + 1) 0 0 : ℕ) : ℚ) =
          (cliqueSD K D cNum cDen kMin j : ℚ) - (cliquePDLoop K D cNum cDen kMin (j + 1) 0 0 : ℚ) :=
        Nat.cast_sub (le_of_lt hpd_lt)
      have hnq : ((cliqueBxNum K j * cDen * D * D : ℕ) : ℚ) ≤
          ((4 * K * K * cNum * kMin * cliqueSD K D cNum cDen kMin j *
            (cliqueSD K D cNum cDen kMin j - cliquePDLoop K D cNum cDen kMin (j + 1) 0 0) : ℕ) : ℚ) := by
        exact_mod_cast hconv_nat
      push_cast at hnq
      rw [hsub] at hnq
      linarith
    have hbw := quad_le_cliqueBxNum K k i.val hK i.isLt
    have hbw_eq : (birthWt (⊤ : SimpleGraph (Fin k)) i : ℚ) = (i.val : ℚ) * ((k - 1 - i.val : ℕ) : ℚ) := by
      rw [birthWt_top]; push_cast; rfl
    have hkm_k2 : (cNum : ℚ) * (kMin : ℚ) * (k : ℚ) ^ 2 ≤ (cDen : ℚ) * (m : ℚ) := by
      have h1 := mul_le_mul_of_nonneg_right (show (kMin : ℚ) ≤ k by exact_mod_cast hk_ge)
        (by positivity : (0 : ℚ) ≤ (cNum : ℚ) * (k : ℚ) ^ 2)
      linarith
    have hm_le : ((m - prevEdges (⊤ : SimpleGraph (Fin k)) i.val : ℕ) : ℚ) ≤ (m : ℚ) := by
      exact_mod_cast Nat.sub_le m _
    have ht1_nn : (0 : ℚ) ≤ (t : ℚ) - 1 := by exact_mod_cast (by omega : (0 : ℤ) ≤ (t : ℤ) - 1)
    have hPi := hP_le i
    have hsD_pos : (0 : ℚ) < cliqueSD K D cNum cDen kMin j := by exact_mod_cast hpos_sd j hj_lt
    have hSi_eq : S i = (m : ℚ) * (t : ℚ) * ((cliqueSD K D cNum cDen kMin j : ℚ) / (D : ℚ)) := rfl
    have hSi_nn : (0 : ℚ) ≤ S i := by rw [hSi_eq]; positivity
    set sDq : ℚ := (cliqueSD K D cNum cDen kMin j : ℚ)
    set pDq : ℚ := (cliquePDLoop K D cNum cDen kMin (j + 1) 0 0 : ℚ)
    clear_value sDq pDq
    have hstep_lhs : ((m - prevEdges (⊤ : SimpleGraph (Fin k)) i.val : ℕ) : ℚ) * (t : ℚ) * ((t : ℚ) - 1) *
        (birthWt (⊤ : SimpleGraph (Fin k)) i : ℚ) ≤
        (m : ℚ) * (t : ℚ) ^ 2 * ((k : ℚ) ^ 2 * (cliqueBxNum K j : ℚ) / (4 * (K : ℚ) ^ 2)) := by
      have h1 : (birthWt (⊤ : SimpleGraph (Fin k)) i : ℚ) ≤ (k : ℚ) ^ 2 * (cliqueBxNum K j : ℚ) / (4 * (K : ℚ) ^ 2) := by
        rw [hbw_eq, le_div_iff₀ (by positivity)]; linarith
      have h2 : ((m - prevEdges (⊤ : SimpleGraph (Fin k)) i.val : ℕ) : ℚ) * (t : ℚ) * ((t : ℚ) - 1) ≤
          (m : ℚ) * (t : ℚ) ^ 2 := by nlinarith
      exact mul_le_mul h2 h1 (by positivity) (by positivity)
    have hstep_mid : (m : ℚ) * (t : ℚ) ^ 2 * ((k : ℚ) ^ 2 * (cliqueBxNum K j : ℚ) / (4 * (K : ℚ) ^ 2)) ≤
        (m : ℚ) ^ 2 * (t : ℚ) ^ 2 * (sDq / (D : ℚ)) * ((sDq - pDq) / (D : ℚ)) := by
      have hk_frac : (k : ℚ) ^ 2 ≤ (cDen : ℚ) * (m : ℚ) / ((cNum : ℚ) * (kMin : ℚ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hcoef : (cliqueBxNum K j : ℚ) * (cDen : ℚ) / (4 * (K : ℚ) ^ 2 * (cNum : ℚ) * (kMin : ℚ)) ≤
          (sDq / (D : ℚ)) * ((sDq - pDq) / (D : ℚ)) := by
        have heq_r : (sDq / (D : ℚ)) * ((sDq - pDq) / (D : ℚ)) = sDq * (sDq - pDq) / (D : ℚ) ^ 2 := by
          ring
        rw [heq_r, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc (m : ℚ) * (t : ℚ) ^ 2 * ((k : ℚ) ^ 2 * (cliqueBxNum K j : ℚ) / (4 * (K : ℚ) ^ 2))
          ≤ (m : ℚ) * (t : ℚ) ^ 2 * (((cDen : ℚ) * (m : ℚ) / ((cNum : ℚ) * (kMin : ℚ))) *
              (cliqueBxNum K j : ℚ) / (4 * (K : ℚ) ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hk_frac (by positivity)
        _ = (m : ℚ) ^ 2 * (t : ℚ) ^ 2 *
              ((cliqueBxNum K j : ℚ) * (cDen : ℚ) / (4 * (K : ℚ) ^ 2 * (cNum : ℚ) * (kMin : ℚ))) := by
            field_simp [ne_of_gt hKq, ne_of_gt hcNq, ne_of_gt hkmq]
        _ ≤ (m : ℚ) ^ 2 * (t : ℚ) ^ 2 * ((sDq / (D : ℚ)) * ((sDq - pDq) / (D : ℚ))) :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = _ := by ring
    have hstep_rhs :
        (m : ℚ) ^ 2 * (t : ℚ) ^ 2 * (sDq / (D : ℚ)) * ((sDq - pDq) / (D : ℚ)) ≤
        S i * (S i - P i) := by
      have hfactor :
          (m : ℚ) ^ 2 * (t : ℚ) ^ 2 * (sDq / (D : ℚ)) * ((sDq - pDq) / (D : ℚ)) =
          S i * (S i - (m : ℚ) * (t : ℚ) * (pDq / (D : ℚ))) := by
        rw [hSi_eq]; ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left (by linarith) hSi_nn
    linarith

/-! ### 5. Pure-Kernel Certificates & Main Clique Theorems (ALL `t ≥ 1`, ZERO `t₀`) -/

private lemma cert_clique_3_4_ok : cliqueBinCheck 30 100000 3 4 7 = true := by decide
private lemma cert_clique_71_100_ok : cliqueBinCheck 30 100000 71 100 100 = true := by decide

/-- **Universal Clique Theorem (ALL `k ≥ 2`, ALL `t ≥ 1`, ZERO `t₀`):**
Every balanced `m`-coloring of `K_{mt+1}` with `m ≥ ⌈(3/4) k³⌉` contains a rainbow `K_k`. -/
theorem hasRainbow_clique_3_4_k3 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (hk : 2 ≤ k) (hm : 3 * k ^ 3 ≤ 4 * m) :
    HasRainbow c (⊤ : SimpleGraph (Fin k)) := by
  by_cases hk7 : 7 ≤ k
  · exact hasRainbow_clique_of_binCheck c hn ht hk 30 100000 3 4 7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk7 hm cert_clique_3_4_ok
  have hcases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · -- `k = 2`: `m ≥ 6`, `n = m*t + 1 ≥ 7 ≥ 2`; any two distinct vertices give a rainbow `K_2`.
    have hm6 : 6 ≤ m := by omega
    have hn2 : 2 ≤ n := by nlinarith
    refine ⟨⟨fun i : Fin 2 => ⟨i.val, by omega⟩,
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩, ?_⟩
    intro a1 b1 a2 b2 h1 h2 _
    have ha1b1 : a1 ≠ b1 := h1
    have ha2b2 : a2 ≠ b2 := h2
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;> simp_all [Sym2.eq_swap]
  · -- `k = 3`: `e = 3`, `d ≤ 2`, `m ≥ 21 ≥ 9`
    exact hasRainbow_consumption_2deg_3 c hn ht ⊤
      (by rw [edgeCard_top])
      (fun i => by rw [backDeg_top]; omega)
      (by rw [edgeCard_top]; omega)
  · -- `k = 4`: `e = 6`, `d ≤ 3`, `m ≥ 48 ≥ 27`
    exact hasRainbow_consumption_3deg_450 c hn ht ⊤
      (by rw [edgeCard_top]; omega)
      (fun i => by rw [backDeg_top]; omega)
      (by rw [edgeCard_top]; omega)
  · -- `k = 5`: `e = 10`, `d ≤ 4`, `m ≥ 94 ≥ 62.5`
    exact hasRainbow_consumption_4deg_625 c hn ht ⊤
      (by rw [edgeCard_top]; omega)
      (fun i => by rw [backDeg_top]; omega)
      (by rw [edgeCard_top]; omega)
  · -- `k = 6`: `e = 15`, `d ≤ 5`, `m ≥ 162 ≥ 120`
    exact hasRainbow_consumption_planar_8 c hn ht ⊤
      (by rw [edgeCard_top]; omega)
      (fun i => by rw [backDeg_top]; omega)
      (by rw [edgeCard_top]; omega)

/-- **Large Clique Theorem (ALL `k ≥ 100`, ALL `t ≥ 1`, ZERO `t₀`):**
Every balanced `m`-coloring of `K_{mt+1}` with `m ≥ ⌈(71/100) k³⌉` contains a rainbow `K_k`. -/
theorem hasRainbow_clique_71_100_k3 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (hk : 100 ≤ k) (hm : 71 * k ^ 3 ≤ 100 * m) :
    HasRainbow c (⊤ : SimpleGraph (Fin k)) :=
  hasRainbow_clique_of_binCheck c hn ht (by omega) 30 100000 71 100 100
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk hm cert_clique_71_100_ok

/-! ### 6. Direct `FormalConjectures` `TopEdgeLabeling` Bridges -/

theorem fc_hasRainbow_clique_3_4_k3 {n m t k : ℕ}
    (hn : n = m * t + 1) (ht : 1 ≤ t) (hk : 2 ≤ k) (hm : 3 * k ^ 3 ≤ 4 * m)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : (⊤ : SimpleGraph (Fin k)).Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by nlinarith [Nat.one_le_pow 3 k (by omega)]
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal ⊤).mp
    (hasRainbow_clique_3_4_k3 (EndToEnd.balancedColoringOfFC hm_pos hn C hbal) hn ht hk hm)

theorem fc_hasRainbow_clique_71_100_k3 {n m t k : ℕ}
    (hn : n = m * t + 1) (ht : 1 ≤ t) (hk : 100 ≤ k) (hm : 71 * k ^ 3 ≤ 100 * m)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : (⊤ : SimpleGraph (Fin k)).Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by nlinarith [Nat.one_le_pow 3 k (by omega)]
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal ⊤).mp
    (hasRainbow_clique_71_100_k3 (EndToEnd.balancedColoringOfFC hm_pos hn C hbal) hn ht hk hm)

end Erdos811.CliqueThreeQuarters
