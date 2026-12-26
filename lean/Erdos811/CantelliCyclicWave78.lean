import Erdos811.CantelliWave78

/-!
# Wave 7 + Wave 8 (Cyclic, Even-`m` Tripartite, Prism, and Dirac Boundary)

Pure-kernel Lean 4.33.1 formalization (`0 sorry`, `0 native_decide`, `0 admit`, `0 maxHeartbeats`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).

1. **Cyclic Restricted-Domain Engine (`Section 1`)**
   - `cyclicForbSet`, `card_cyclicForbSet_eq` (`2 * e(H) + 1`),
   - `cyclic_restricted_pair_out_le` (exact 6-case odd-`N` pair-out bound).
2. **Even-`m` Tripartite Disproofs (`Section 2`, `r = 3`)**
   - `cyc_tri_ds_step`, `checkCycTriCert`, `cyc_tri_cert_sound`,
   - `not_hasBalancedRainbowProperty_K5_6_8`, `fc_not_hasBalancedRainbowProperty_K5_6_8`,
   - `not_hasBalancedRainbowProperty_K4_7_8`, `fc_not_hasBalancedRainbowProperty_K4_7_8`.
3. **Dirac Boundary & Prism Helpers (`Section 3`)**
   - Local re-derivations on public `TheoryOf811Ext` exports (zero edits to frozen modules).
4. **Prism Disproofs (`Section 4`, `K_a □ K_2`, `m = a^2`)**
   - Cyclic `a = 52` (`r = 6`) → `not_hasBalancedRainbowProperty_prism_ge_52`,
     `not_hasBalancedRainbowProperty_dirac_boundary_ge_104`,
     `fc_not_hasBalancedRainbowProperty_dirac_boundary_ge_104`.
   - Polygon odd `a ∈ {47, 49, 51}` (`r ∈ {5, 5, 7}`) →
     `not_hasBalancedRainbowProperty_prism_47`, `_49`, `_51`.
5. **Non-Prism Dirac Boundary `v ≥ 35` (`Section 5`)**
   - Odd `v ∈ {35, 37}` via `TheoryOf811.not_hasBalancedRainbowProperty_of_dirac_ge_34`.
   - Even `v = 36` (`r = 5`): DS for `m ∈ {324, 325, 326, 327}` + trivial step induction for `m ≥ 328`.
   - `not_hasBalancedRainbowProperty_dirac_boundary_nonprism_ge_35`,
     `fc_not_hasBalancedRainbowProperty_dirac_boundary_nonprism_ge_35`.
-/

namespace Erdos811.CantelliCyclicWave78

open Finset
open scoped BigOperators
open Erdos811 Erdos811.DegeneracyTransition Erdos811.TheoryOf811Ext
open Erdos811.PolygonExtensions Erdos811.PolygonCC Erdos811.PolygonWave6b Erdos811.CantelliWave78

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp

private lemma val_cast_succAbove {a b : ℕ} (h : a = b + 1) (w : Fin a) (i : Fin b) :
    (h.symm ▸ (h ▸ w).succAbove i).val = if i.val < w.val then i.val else i.val + 1 := by
  subst h; simp only [Fin.succAbove]; split_ifs with h1 <;>
    (try simp only [Fin.lt_def, Fin.val_castSucc] at h1) <;>
    (try simp) <;> omega

private lemma castBalancedColoring' {n₁ n₂ m₁ m₂ t₁ t₂ : ℕ}
    (hn : n₁ = n₂) (hm : m₁ = m₂) (ht : t₁ = t₂)
    (c : BalancedColoring n₁ m₁ t₁) :
    ∃ c' : BalancedColoring n₂ m₂ t₂, ∀ {v} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj],
      HasRainbow c' H ↔ HasRainbow c H := by
  subst hn; subst hm; subst ht; exact ⟨c, fun _ => Iff.rfl⟩

private lemma degree_eq_of_fintype {V : Type*} (G : SimpleGraph V) (x : V)
    (inst1 inst2 : Fintype (G.neighborSet x)) :
    @SimpleGraph.degree V G x inst1 = @SimpleGraph.degree V G x inst2 := by
  unfold SimpleGraph.degree
  convert rfl

private lemma le_mul_ceilDiv {a b : ℕ} (hb : 0 < b) : a ≤ b * ceilDiv a b := by
  unfold ceilDiv
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  omega

private lemma two_mul_div_two_mul_pred (k : ℕ) : k * k - k = 2 * (k * (k - 1) / 2) := by
  cases k with
  | zero => simp
  | succ t =>
    have h1 : (t + 1) * (t + 1) - (t + 1) = (t + 1) * t := by rw [Nat.mul_succ]; omega
    rw [h1, Nat.add_sub_cancel]
    have hd : 2 ∣ (t + 1) * t := by
      cases Nat.even_or_odd t with
      | inl he => rcases he with ⟨q, rfl⟩; exact ⟨(q + q + 1) * q, by ring⟩
      | inr ho => rcases ho with ⟨q, rfl⟩; exact ⟨(q + 1) * (2 * q + 1), by ring⟩
    exact (Nat.mul_div_cancel' hd).symm

private lemma ds_lin_cancel {den r Nsub k v0 f0s cI0 X S_out S_in P P_ub : ℕ}
    (hlin : 2 * r * k * f0s ≤ den * Nsub + 2 * r * k * v0)
    (hds : den * X + 2 * r * S_out ≤ den * Nsub * cI0 + P)
    (hpart : S_out + S_in = k * f0s * cI0)
    (hV0 : S_in ≤ k * v0 * cI0)
    (hP : P ≤ P_ub) :
    den * X ≤ (den * Nsub + 2 * r * k * v0 - 2 * r * k * f0s) * cI0 + P_ub := by
  have hV := Nat.mul_le_mul_left (2 * r) hV0
  have hpm : 2 * r * S_out + 2 * r * S_in = 2 * r * k * f0s * cI0 := by
    rw [← mul_add, hpart]; ring
  have hadd : (den * Nsub + 2 * r * k * v0) * cI0 = den * Nsub * cI0 + 2 * r * (k * v0 * cI0) := by ring
  have hsub : (den * Nsub + 2 * r * k * v0 - 2 * r * k * f0s) * cI0 + 2 * r * k * f0s * cI0 =
      (den * Nsub + 2 * r * k * v0) * cI0 := by
    rw [← add_mul, Nat.sub_add_cancel hlin]
  omega

private lemma castFin_symm_cancel {p q : ℕ} (h : p = q) (x : Fin p) : h ▸ h.symm ▸ x = x := by
  subst h; rfl

private lemma val_castFin {p q : ℕ} (h : p = q) (x : Fin p) : (h ▸ x).val = x.val := by
  subst h; rfl

private lemma castFin_right_left {p q : ℕ} (h : p = q) (x : Fin p) : h.symm ▸ (h ▸ x) = x := by
  subst h; rfl

private lemma castFin_left_right {p q : ℕ} (h : p = q) (x : Fin q) : h ▸ (h.symm ▸ x) = x := by
  subst h; rfl

private lemma adj_castGraph {p q : ℕ} (h : q = p) (G : SimpleGraph (Fin q)) (x y : Fin p) :
    (h ▸ G).Adj x y ↔ G.Adj (h.symm ▸ x) (h.symm ▸ y) := by
  subst h; rfl

private lemma card_inter_compl_add_card_inter {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) : (A ∩ (Finset.univ \ B)).card + (A ∩ B).card = A.card := by
  have hd : Disjoint (A ∩ (Finset.univ \ B)) (A ∩ B) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
  have hu : (A ∩ (Finset.univ \ B)) ∪ (A ∩ B) = A := by
    ext x; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
  rw [← Finset.card_union_of_disjoint hd, hu]

private lemma two_mul_mul3 (a b c : ℕ) : 2 * (a * b * c) = 2 * a * (b * c) := by ring

private lemma prism_cyc_card_lt {P bK bR dK dR nK nR : ℕ}
    (hP : 0 < P) (hK : bK * dK ≤ P * nK) (hR : bR * dR ≤ P * nR)
    (hKn : 2 * nK < dK) (hRn : 2 * nR < dR) : bK + bR < P := by
  have h1 : 2 * bK < P := Nat.lt_of_mul_lt_mul_right
    (lt_of_le_of_lt (by calc (2 * bK) * dK = (bK * dK) * 2 := by ring
      _ ≤ (P * nK) * 2 := Nat.mul_le_mul_right 2 hK
      _ = P * (2 * nK) := by ring) (Nat.mul_lt_mul_of_pos_left hKn hP))
  have h2 : 2 * bR < P := Nat.lt_of_mul_lt_mul_right
    (lt_of_le_of_lt (by calc (2 * bR) * dR = (bR * dR) * 2 := by ring
      _ ≤ (P * nR) * 2 := Nat.mul_le_mul_right 2 hR
      _ = P * (2 * nR) := by ring) (Nat.mul_lt_mul_of_pos_left hRn hP))
  omega

private lemma triFree_out {v : ℕ} (H : SimpleGraph (Fin v)) {u₀ v₀ : Fin v}
    (htf : ∀ z, ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) (z : Fin v) :
    ¬ (H.Adj (s(u₀, v₀) : Sym2 (Fin v)).out.1 z ∧ H.Adj (s(u₀, v₀) : Sym2 (Fin v)).out.2 z) := by
  have hq : s((s(u₀, v₀) : Sym2 (Fin v)).out.1, (s(u₀, v₀) : Sym2 (Fin v)).out.2) = s(u₀, v₀) := by
    simpa only [Prod.mk.eta] using Quot.out_eq (s(u₀, v₀) : Sym2 (Fin v))
  rcases Sym2.eq_iff.mp hq with ⟨a', b'⟩ | ⟨a', b'⟩
  · rw [a', b']; exact htf z
  · rw [a', b']; exact fun h => htf z ⟨h.2, h.1⟩

private lemma card_edges_delV {k : ℕ} (H : SimpleGraph (Fin (k + 1))) [DecidableRel H.Adj]
    (p : Fin (k + 1)) :
    let _ : DecidableRel (delV H p).Adj := Classical.decRel _
    (delV H p).edgeFinset.card = H.edgeFinset.card - H.degree p := by
  classical
  intro _
  have hpart : H.edgeFinset.card =
      (H.edgeFinset.filter (fun e => p ∈ e)).card + (H.edgeFinset.filter (fun e => p ∉ e)).card := by
    exact (Finset.card_filter_add_card_filter_not (s := H.edgeFinset) (p := fun e => p ∈ e)).symm
  have hinc : (H.edgeFinset.filter (fun e => p ∈ e)).card = H.degree p := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun e he => Classical.choose (Sym2.mem_iff_exists.mp (mem_filter.mp he).2)) ?_ ?_ ?_
    · intro e he
      have hspec := Classical.choose_spec (Sym2.mem_iff_exists.mp (mem_filter.mp he).2)
      have had := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp he).1
      rw [hspec] at had; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr had
    · intro e1 h1 e2 h2 heq
      rw [Classical.choose_spec (Sym2.mem_iff_exists.mp (mem_filter.mp h1).2),
          Classical.choose_spec (Sym2.mem_iff_exists.mp (mem_filter.mp h2).2), heq]
    · intro w hw
      have had := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      refine ⟨s(p, w), mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr had, Sym2.mem_mk_left p w⟩, ?_⟩
      have hspec := Classical.choose_spec (Sym2.mem_iff_exists.mp (Sym2.mem_mk_left p w))
      rcases Sym2.eq_iff.mp hspec with ⟨_, h⟩ | ⟨_, h2⟩
      · exact h.symm
      · exfalso; exact H.ne_of_adj had h2.symm
  have hdel : (delV H p).edgeFinset.card = (H.edgeFinset.filter (fun e => p ∉ e)).card := by
    refine Finset.card_bij (fun e _ => e.map p.succAbove) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hm : (delV H p).Adj u v := SimpleGraph.mem_edgeFinset.mp he
        exact mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hm, fun hp => by
          simp only [Sym2.map_mk, Sym2.mem_iff] at hp
          rcases hp with h | h <;> exact Fin.succAbove_ne p _ h.symm⟩
    · intro e1 _ e2 _ heq
      exact Sym2.map.injective (Fin.succAbove_right_injective) heq
    · intro e he
      rcases mem_filter.mp he with ⟨heH, hnp⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hpu : u ≠ p := fun h => hnp (h ▸ Sym2.mem_mk_left u v)
        have hpv : v ≠ p := fun h => hnp (h ▸ Sym2.mem_mk_right u v)
        rcases Fin.exists_succAbove_eq hpu with ⟨u', rfl⟩
        rcases Fin.exists_succAbove_eq hpv with ⟨v', rfl⟩
        have had' : (delV H p).Adj u' v' := by change H.Adj _ _; exact SimpleGraph.mem_edgeFinset.mp heH
        exact ⟨s(u', v'), SimpleGraph.mem_edgeFinset.mpr had', rfl⟩
  omega

/-! ### Section 1: Cyclic Restricted-Domain Pair-Out Engine & Fast `descProd` Helpers -/

/-- Balanced divide-and-conquer product `lo * (lo + 1) * ... * (lo + len - 1)` (depth `≤ log2 len`). -/
def prodInterval (lo : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => lo
  | len + 2 =>
    let half := (len + 2) / 2
    prodInterval lo half * prodInterval (lo + half) (len + 2 - half)
termination_by len => len
decreasing_by all_goals omega

lemma prodInterval_eq_prod (lo len : ℕ) :
    prodInterval lo len = ∏ j ∈ Finset.range len, (lo + j) := by
  match len with
  | 0 => simp [prodInterval]
  | 1 => simp [prodInterval]
  | len + 2 =>
    let half := (len + 2) / 2
    have h1 := prodInterval_eq_prod lo half
    have h2 := prodInterval_eq_prod (lo + half) (len + 2 - half)
    unfold prodInterval
    change prodInterval lo half * prodInterval (lo + half) (len + 2 - half) = _
    rw [h1, h2, show len + 2 = half + (len + 2 - half) by omega, Finset.prod_range_add]
    rw [show half + (len + 2 - half) - half = len + 2 - half by omega]
    congr 1; apply Finset.prod_congr rfl; intro j _; ring
termination_by len
decreasing_by all_goals omega

/-- Fast falling factorial `n * (n - 1) * ... * (n - k + 1)` via `prodInterval`. -/
def descProd (n k : ℕ) : ℕ := prodInterval (n + 1 - k) k

lemma descProd_eq_descFactorial {n k : ℕ} (hk : k ≤ n) :
    descProd n k = n.descFactorial k := by
  unfold descProd
  rw [prodInterval_eq_prod, ← desc_prod_eq_desc n k]
  have hrev : ∏ j ∈ Finset.range k, (n - j) = ∏ j ∈ Finset.range k, (n - (k - 1 - j)) := by
    refine Finset.prod_bij (fun j hj => k - 1 - j)
      (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j1 h1 j2 h2 heq => by have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega)
      (fun j hj => ⟨k - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by have := Finset.mem_range.mp hj; omega⟩)
      (fun j hj => by congr 1; have := Finset.mem_range.mp hj; omega)
  rw [hrev]
  apply Finset.prod_congr rfl; intro j hj; have := Finset.mem_range.mp hj; omega

lemma lt_choose_of_descProd_e {A B m r e : ℕ} (he : e ≤ m) (hr : 1 ≤ r)
    (h : A * (descProd m e * r ^ e) < B * descProd (r * m) e) :
    A * m.choose e * r ^ e < B * (r * m).choose e := by
  have herm : e ≤ r * m := he.trans (Nat.le_mul_of_pos_left m hr)
  rw [descProd_eq_descFactorial he, descProd_eq_descFactorial herm,
      Nat.descFactorial_eq_factorial_mul_choose m e,
      Nat.descFactorial_eq_factorial_mul_choose (r * m) e] at h
  have hpos : 0 < e.factorial := Nat.factorial_pos e
  have h' : e.factorial * (A * m.choose e * r ^ e) < e.factorial * (B * (r * m).choose e) := by linarith
  exact Nat.lt_of_mul_lt_mul_left h'

lemma lt_choose_of_descProd_m {A B m r : ℕ} (hr : 1 ≤ r)
    (h : A * r ^ m * descProd m m < B * descProd (r * m) m) :
    A * r ^ m < B * (r * m).choose m := by
  have h' := lt_choose_of_descProd_e (le_refl m) hr (by linarith : A * (descProd m m * r ^ m) < B * descProd (r * m) m)
  rwa [Nat.choose_self, mul_one] at h'

lemma lt_choose_of_descProd_m1 {A B m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (h : A * m * r ^ (m - 1) * descProd (m - 1) (m - 1) < B * descProd (r * m) (m - 1)) :
    A * m * r ^ (m - 1) < B * (r * m).choose (m - 1) := by
  have hch : m.choose (m - 1) = m := by
    rw [← Nat.choose_symm (by omega : m - 1 ≤ m), show m - (m - 1) = 1 by omega, Nat.choose_one_right]
  have hdp_m : descProd m (m - 1) = m * descProd (m - 1) (m - 1) := by
    rw [descProd_eq_descFactorial (by omega), descProd_eq_descFactorial (le_refl _),
        Nat.descFactorial_eq_factorial_mul_choose m (m - 1), hch,
        Nat.descFactorial_eq_factorial_mul_choose (m - 1) (m - 1), Nat.choose_self, mul_one, mul_comm]
  have h' : A * (descProd m (m - 1) * r ^ (m - 1)) < B * descProd (r * m) (m - 1) := by
    rw [hdp_m]; linarith
  have hres := lt_choose_of_descProd_e (by omega : m - 1 ≤ m) hr h'
  rw [hch] at hres
  linarith

private lemma bool_if_false_eq_true' {c x : Bool} (h : (if c = true then false else x) = true) :
    c = false ∧ x = true := by
  cases c <;> simp at h ⊢; exact h

private lemma card_image_sub_const_z {N : ℕ} (S : Finset (ZMod N)) (c : ZMod N) :
    (S.image (fun x => c - x)).card = S.card :=
  Finset.card_image_of_injective S fun _ _ h => by linear_combination -h

private lemma card_image_add_const_z {N : ℕ} (S : Finset (ZMod N)) (c : ZMod N) :
    (S.image (fun x => c + x)).card = S.card :=
  Finset.card_image_of_injective S fun _ _ h => by linear_combination h

private lemma castFin_eq_iff {a b : ℕ} (h : a = b) (x y : Fin a) :
    (h ▸ x) = (h ▸ y) ↔ x = y := by
  subst h; rfl

private lemma castFin_ne' {a b : ℕ} (h : a = b) {x y : Fin a} (hne : x ≠ y) :
    (h ▸ x) ≠ (h ▸ y) :=
  fun e => hne ((castFin_eq_iff h x y).mp e)

private lemma castFin_symm_eq {a b : ℕ} (h : a = b + 1) (x : Fin (b + 1)) (y : Fin a) :
    (h.symm ▸ x) = y ↔ x = (h ▸ y) := by
  subst h; rfl

/-- Signed edge difference set `±(f u - f v)` over all edges `e = {u, v}` of `H`. -/
noncomputable def cyclicDiffSet {k r m : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (f : Fin k → ZMod (2 * r * m + 1)) : Finset (ZMod (2 * r * m + 1)) := by
  classical
  exact (H.edgeFinset.image (fun e => f e.out.1 - f e.out.2)) ∪
    (H.edgeFinset.image (fun e => -(f e.out.1 - f e.out.2)))

/-- Cyclic forbidden set for vertex `i`: `{f i} ∪ {f i + s : s ∈ cyclicDiffSet H f}`. -/
noncomputable def cyclicForbSet {k r m : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (f : Fin k → ZMod (2 * r * m + 1)) (i : Fin k) : Finset (ZMod (2 * r * m + 1)) := by
  classical
  exact insert (f i) ((cyclicDiffSet H f).image (fun s => f i + s))

private lemma edge_out_adj {k : ℕ} {H : SimpleGraph (Fin k)} [DecidableRel H.Adj]
    {e : Sym2 (Fin k)} (he : e ∈ H.edgeFinset) : H.Adj e.out.1 e.out.2 := by
  exact SimpleGraph.mem_edgeFinset.mp (Quot.out_eq e ▸ he)

private lemma zero_not_mem_cyclicDiffSet {k r m : ℕ} {H : SimpleGraph (Fin k)} [DecidableRel H.Adj]
    {f : Fin k → ZMod (2 * r * m + 1)} (hf : isDistDist H f) :
    (0 : ZMod (2 * r * m + 1)) ∉ cyclicDiffSet H f := by
  classical
  intro h0
  unfold cyclicDiffSet at h0
  rcases mem_union.mp h0 with h | h <;> rcases mem_image.mp h with ⟨e, he, heq⟩
  · exact H.ne_of_adj (edge_out_adj he) (hf.1 (sub_eq_zero.mp heq))
  · exact H.ne_of_adj (edge_out_adj he) (hf.1 (sub_eq_zero.mp (neg_eq_zero.mp heq)))

lemma card_cyclicDiffSet_eq {k r m : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    {f : Fin k → ZMod (2 * r * m + 1)} (hf : isDistDist H f) :
    (cyclicDiffSet H f).card = 2 * H.edgeFinset.card := by
  classical
  have hodd : (2 * r * m + 1) % 2 = 1 := by rw [mul_assoc]; omega
  have hdisj : Disjoint
      (H.edgeFinset.image (fun e => f e.out.1 - f e.out.2))
      (H.edgeFinset.image (fun e => -(f e.out.1 - f e.out.2))) := by
    refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
    rcases mem_image.mp h1 with ⟨e₁, he₁, rfl⟩
    rcases mem_image.mp h2 with ⟨e₂, he₂, heq⟩
    have had : absDist r m (f e₁.out.1) (f e₁.out.2) = absDist r m (f e₂.out.1) (f e₂.out.2) :=
      (absDist_eq_iff _ _ _ _).mpr (Or.inr heq.symm)
    have hse : s(e₁.out.1, e₁.out.2) = s(e₂.out.1, e₂.out.2) :=
      hf.2 _ _ _ _ (edge_out_adj he₁) (edge_out_adj he₂) had
    have he12 : e₁ = e₂ := by rw [← Quot.out_eq e₁, ← Quot.out_eq e₂]; exact hse
    subst he12
    have h2z : (2 : ZMod (2 * r * m + 1)) * (f e₁.out.1 - f e₁.out.2) =
        (2 : ZMod (2 * r * m + 1)) * 0 := by linear_combination -heq
    exact H.ne_of_adj (edge_out_adj he₁) (hf.1 (sub_eq_zero.mp (two_mul_cancel_odd' hodd h2z)))
  have hinj1 : Set.InjOn (fun e : Sym2 (Fin k) => f e.out.1 - f e.out.2) H.edgeFinset := by
    intro e₁ he₁ e₂ he₂ heq
    have had := (absDist_eq_iff _ _ _ _).mpr (Or.inl heq)
    have hse := hf.2 _ _ _ _ (edge_out_adj he₁) (edge_out_adj he₂) had
    rw [← Quot.out_eq e₁, ← Quot.out_eq e₂]; exact hse
  have hinj2 : Set.InjOn (fun e : Sym2 (Fin k) => -(f e.out.1 - f e.out.2)) H.edgeFinset := by
    intro e₁ he₁ e₂ he₂ heq
    exact hinj1 he₁ he₂ (neg_injective heq)
  unfold cyclicDiffSet
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
      Finset.card_image_of_injOn hinj2]
  ring

lemma card_cyclicForbSet_eq {k r m : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    {f : Fin k → ZMod (2 * r * m + 1)} (hf : isDistDist H f) (i : Fin k) :
    (cyclicForbSet H f i).card = 2 * H.edgeFinset.card + 1 := by
  classical
  have hnm : f i ∉ (cyclicDiffSet H f).image (fun s => f i + s) := by
    intro hmem
    rcases mem_image.mp hmem with ⟨s, hs, heq⟩
    have hs0 : s = 0 := by linear_combination heq
    exact zero_not_mem_cyclicDiffSet hf (hs0 ▸ hs)
  unfold cyclicForbSet
  rw [Finset.card_insert_of_notMem hnm, card_image_add_const_z, card_cyclicDiffSet_eq H hf]

lemma mem_cyclicForbSet_of_absDist {k r m : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (f : Fin k → ZMod (2 * r * m + 1)) (i : Fin k) (x : ZMod (2 * r * m + 1))
    (h : ∃ u v : Fin k, H.Adj u v ∧ absDist r m x (f i) = absDist r m (f u) (f v)) :
    x ∈ cyclicForbSet H f i := by
  classical
  rcases h with ⟨u, v, huv, had⟩
  have he : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
  have houts := Sym2.eq_iff.mp (Quot.out_eq s(u, v))
  have hs_mem : f u - f v ∈ cyclicDiffSet H f := by
    unfold cyclicDiffSet
    rcases houts with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_union_left _ (mem_image.mpr ⟨s(u, v), he, by
        have h1' : (Quot.out s(u, v)).1 = u := h1
        have h2' : (Quot.out s(u, v)).2 = v := h2
        rw [h1', h2']⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨s(u, v), he, by
        have h1' : (Quot.out s(u, v)).1 = v := h1
        have h2' : (Quot.out s(u, v)).2 = u := h2
        rw [h1', h2']; ring⟩)
  have hns_mem : -(f u - f v) ∈ cyclicDiffSet H f := by
    unfold cyclicDiffSet
    rcases houts with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_union_right _ (mem_image.mpr ⟨s(u, v), he, by
        have h1' : (Quot.out s(u, v)).1 = u := h1
        have h2' : (Quot.out s(u, v)).2 = v := h2
        rw [h1', h2']⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨s(u, v), he, by
        have h1' : (Quot.out s(u, v)).1 = v := h1
        have h2' : (Quot.out s(u, v)).2 = u := h2
        rw [h1', h2']; ring⟩)
  unfold cyclicForbSet
  rcases (absDist_eq_iff x (f i) (f u) (f v)).mp had with h1 | h2
  · exact mem_insert_of_mem (mem_image.mpr ⟨f u - f v, hs_mem, by linear_combination -h1⟩)
  · exact mem_insert_of_mem (mem_image.mpr ⟨-(f u - f v), hns_mem, by linear_combination -h2⟩)

private lemma mem_cyclicForbSet_delV_iff {k r m : ℕ} (H : SimpleGraph (Fin (k + 1))) [DecidableRel H.Adj]
    (f : Fin (k + 1) → ZMod (2 * r * m + 1)) (p : Fin (k + 1)) (s : ZMod (2 * r * m + 1)) :
    let _ : DecidableRel (delV H p).Adj := Classical.decRel _
    s ∈ cyclicDiffSet H f →
      s ∈ cyclicDiffSet (delV H p) (f ∘ p.succAbove) ∨
      ∃ w : Fin (k + 1), H.Adj p w ∧ (s = f p - f w ∨ s = -(f p - f w)) := by
  classical
  intro _ hs
  unfold cyclicDiffSet at hs
  have hcase : ∀ (e : Sym2 (Fin (k + 1))) (he : e ∈ H.edgeFinset) (sgn : Bool),
      (if sgn then f e.out.1 - f e.out.2 else -(f e.out.1 - f e.out.2)) ∈ cyclicDiffSet (delV H p) (f ∘ p.succAbove) ∨
      ∃ w : Fin (k + 1), H.Adj p w ∧
        ((if sgn then f e.out.1 - f e.out.2 else -(f e.out.1 - f e.out.2)) = f p - f w ∨
         (if sgn then f e.out.1 - f e.out.2 else -(f e.out.1 - f e.out.2)) = -(f p - f w)) := by
    intro e he sgn
    have hadj := edge_out_adj he
    by_cases h1 : e.out.1 = p
    · right; refine ⟨e.out.2, h1 ▸ hadj, ?_⟩
      cases sgn <;> simp [h1]
    · by_cases h2 : e.out.2 = p
      · right; refine ⟨e.out.1, h2 ▸ hadj.symm, ?_⟩
        cases sgn <;> simp [h2]
      · left
        rcases Fin.exists_succAbove_eq h1 with ⟨u', hu'⟩
        rcases Fin.exists_succAbove_eq h2 with ⟨v', hv'⟩
        have hadj' : (delV H p).Adj u' v' := by change H.Adj _ _; rwa [hu', hv']
        have he' : s(u', v') ∈ (delV H p).edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj'
        have houts := Sym2.eq_iff.mp (Quot.out_eq s(u', v'))
        unfold cyclicDiffSet
        cases sgn <;> rcases houts with ⟨a, b⟩ | ⟨a, b⟩
        · have a' : (Quot.out s(u', v')).1 = u' := a; have b' : (Quot.out s(u', v')).2 = v' := b
          exact mem_union_right _ (mem_image.mpr ⟨s(u', v'), he', by dsimp [Function.comp]; rw [a', b', hu', hv']⟩)
        · have a' : (Quot.out s(u', v')).1 = v' := a; have b' : (Quot.out s(u', v')).2 = u' := b
          exact mem_union_left _ (mem_image.mpr ⟨s(u', v'), he', by dsimp [Function.comp]; rw [a', b', hu', hv']; ring⟩)
        · have a' : (Quot.out s(u', v')).1 = u' := a; have b' : (Quot.out s(u', v')).2 = v' := b
          exact mem_union_left _ (mem_image.mpr ⟨s(u', v'), he', by dsimp [Function.comp]; rw [a', b', hu', hv']⟩)
        · have a' : (Quot.out s(u', v')).1 = v' := a; have b' : (Quot.out s(u', v')).2 = u' := b
          exact mem_union_right _ (mem_image.mpr ⟨s(u', v'), he', by dsimp [Function.comp]; rw [a', b', hu', hv']; ring⟩)
  rcases mem_union.mp hs with h | h <;> rcases mem_image.mp h with ⟨e, he, rfl⟩
  · simpa using hcase e he true
  · simpa using hcase e he false

private lemma card_mul2_eq_one_odd {N : ℕ} [NeZero N] (hodd : N % 2 = 1) (c : ZMod N) :
    (Finset.univ.filter (fun z : ZMod N => (2 : ZMod N) * z = c)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun z₁ h₁ z₂ h₂ => ?_
  have e₁ := (mem_filter.mp h₁).2
  have e₂ := (mem_filter.mp h₂).2
  exact two_mul_cancel_odd' hodd (e₁.trans e₂.symm)

private lemma card_add_const_filter_le {N : ℕ} (_c : ZMod N) (S : Finset (ZMod N)) :
    S.card ≤ S.card := le_refl _

/-- **Exact 6-case Odd-`N` Cyclic Restricted-Domain Pair-Out Bound**:
For `H` on `Fin (k + 1)`, `v₀ ≠ p`, `p ≠ q`, deleting `p` yields `H₀ = delV H p`,
`f₀ = |E(H)|`, `d_p = deg_H(p)`, `fsr = 2*(f₀ - d_p) + 1`, and
`∑_{f ∈ Idist0 H v₀} |((S(p) ∩ S(q)) \ im(f))| ≤
  (fsr*(fsr-1) + d_p*N + 2*d_p*fsr + (1 + gcd(3,N))*d_p^2) * |Idist0 H₀ v₀'|`. -/
lemma cyclic_restricted_pair_out_le {k r m : ℕ} (_hm : 1 ≤ m) (_hr : 1 ≤ r)
    (H : SimpleGraph (Fin (k + 1))) [DecidableRel H.Adj]
    (v₀ p q : Fin (k + 1)) (hp0 : p ≠ v₀) (hpq : p ≠ q) :
    let N := 2 * r * m + 1
    let f0 := H.edgeFinset.card
    let d_p := H.degree p
    let fsr := 2 * (f0 - d_p) + 1
    let pc := fsr * (fsr - 1) + d_p * N + 2 * d_p * fsr + (1 + Nat.gcd 3 N) * d_p * d_p
    let v₀' := Classical.choose (Fin.exists_succAbove_eq hp0.symm)
    let _ : DecidableRel (delV H p).Adj := Classical.decRel _
    ∑ f ∈ Idist0 (r := r) (m := m) H v₀,
      ((cyclicForbSet H f p ∩ cyclicForbSet H f q) \ Finset.univ.image f).card ≤
    pc * (Idist0 (r := r) (m := m) (delV H p) v₀').card := by
  classical
  intro N f0 d_p fsr pc v₀' _
  have : NeZero N := ⟨by omega⟩
  have hodd : N % 2 = 1 := by dsimp [N]; rw [mul_assoc]; omega
  have hv0' : p.succAbove v₀' = v₀ := Classical.choose_spec (Fin.exists_succAbove_eq hp0.symm)
  rcases Fin.exists_succAbove_eq hpq.symm with ⟨q', hq'⟩
  let H₀ := delV H p
  let I := Idist0 (r := r) (m := m) H v₀
  let I₀ := Idist0 (r := r) (m := m) H₀ v₀'
  have hE0 : H₀.edgeFinset.card = f0 - d_p := card_edges_delV H p
  let S_of (g : Fin k → ZMod N) := cyclicDiffSet H₀ g
  let Np := H.neighborFinset p
  have hNp_sub : ∀ w ∈ Np, ∃ w' : Fin k, p.succAbove w' = w := fun w hw =>
    Fin.exists_succAbove_eq (H.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)).symm
  let Np' : Finset (Fin k) := Finset.univ.filter (fun w' => H.Adj p (p.succAbove w'))
  have hNp'_card : Np'.card = d_p := by
    refine (Finset.card_bij (fun w' _ => p.succAbove w')
      (fun w' hw' => (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hw').2)
      (fun _ _ _ _ h => Fin.succAbove_right_injective h)
      (fun w hw => ?_)).trans (SimpleGraph.card_neighborFinset_eq_degree H p)
    rcases hNp_sub w hw with ⟨w', hw'⟩
    exact ⟨w', mem_filter.mpr ⟨mem_univ _, hw'.symm ▸ (SimpleGraph.mem_neighborFinset _ _ _).mp hw⟩, hw'⟩
  -- For fixed `g ∈ I₀`, collect all valid `(z, x)` (where `z = f p`) in 6 disjoint-bounded sets
  let badZ_ErEr (g : Fin k → ZMod N) : Finset (ZMod N × ZMod N) :=
    ((S_of g).offDiag).image (fun p => (g q' + p.2 - p.1, g q' + p.2))
  let badZ_ErEp1 (g : Fin k → ZMod N) : Finset (ZMod N × ZMod N) :=
    (Np'.filter (fun w' => g q' - g w' ∈ S_of g)).biUnion (fun w' =>
      (Finset.univ : Finset (ZMod N)).image (fun z => (z, z + (g q' - g w'))))
  let badZ_ErEp2 (g : Fin k → ZMod N) : Finset (ZMod N × ZMod N) :=
    (Np' ×ˢ S_of g).biUnion (fun ws =>
      (Finset.univ.filter (fun z : ZMod N => (2 : ZMod N) * z = g q' + g ws.1 - ws.2)).image
        (fun z => (z, z + ws.2)))
  let badZ_EpEr (g : Fin k → ZMod N) : Finset (ZMod N × ZMod N) :=
    (Np' ×ˢ S_of g).biUnion (fun ws =>
      (Finset.univ.filter (fun z : ZMod N => (2 : ZMod N) * z = g q' + g ws.1 + ws.2)).image
        (fun z => (z, (2 : ZMod N) * z - g ws.1)))
  let badZ_EpEp1 (g : Fin k → ZMod N) : Finset (ZMod N × ZMod N) :=
    (Np' ×ˢ Np').image (fun ww =>
      let z := g q' + g ww.1 - g ww.2; (z, (2 : ZMod N) * z - g ww.1))
  let badZ_EpEp2 (g : Fin k → ZMod N) : Finset (ZMod N × ZMod N) :=
    (Np' ×ˢ Np').biUnion (fun ww =>
      (Finset.univ.filter (fun z : ZMod N => (3 : ZMod N) * z = g q' + g ww.1 + g ww.2)).image
        (fun z => (z, (2 : ZMod N) * z - g ww.1)))
  let AllPairs (g : Fin k → ZMod N) :=
    badZ_ErEr g ∪ badZ_ErEp1 g ∪ badZ_ErEp2 g ∪ badZ_EpEr g ∪ badZ_EpEp1 g ∪ badZ_EpEp2 g
  have hcard_All : ∀ g ∈ I₀, (AllPairs g).card ≤ pc := by
    intro g hg
    have hg_d := (mem_filter.mp hg).2.2
    have hSg : (S_of g).card = 2 * (f0 - d_p) := by rw [card_cyclicDiffSet_eq H₀ hg_d, hE0]
    have h1 : (badZ_ErEr g).card ≤ fsr * (fsr - 1) :=
      Finset.card_image_le.trans (by
        rw [Finset.offDiag_card, hSg]; dsimp only [fsr]
        have hle : 2 * (f0 - d_p) ≤ 2 * (f0 - d_p) + 1 := Nat.le_succ _
        calc 2 * (f0 - d_p) * (2 * (f0 - d_p)) - 2 * (f0 - d_p)
            = 2 * (f0 - d_p) * (2 * (f0 - d_p) - 1) := by
              rw [← Nat.mul_sub_one]
          _ ≤ (2 * (f0 - d_p) + 1) * (2 * (f0 - d_p)) := Nat.mul_le_mul hle (by omega))
    have h2 : (badZ_ErEp1 g).card ≤ d_p * N := by
      refine Finset.card_biUnion_le.trans ?_
      have hsub : (Np'.filter (fun w' => g q' - g w' ∈ S_of g)).card ≤ d_p :=
        (Finset.card_filter_le _ _).trans_eq hNp'_card
      calc _ ≤ ∑ _w' ∈ Np'.filter (fun w' => g q' - g w' ∈ S_of g), N :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans_eq (by rw [Finset.card_univ, ZMod.card])
        _ = (Np'.filter (fun w' => g q' - g w' ∈ S_of g)).card * N := by simp
        _ ≤ d_p * N := Nat.mul_le_mul_right _ hsub
    have h3 : (badZ_ErEp2 g).card ≤ d_p * fsr := by
      refine Finset.card_biUnion_le.trans ?_
      calc _ ≤ ∑ _ws ∈ Np' ×ˢ S_of g, 1 :=
              Finset.sum_le_sum fun ws _ => Finset.card_image_le.trans (card_mul2_eq_one_odd hodd _)
        _ = d_p * (2 * (f0 - d_p)) := by simp [Finset.card_product, hNp'_card, hSg]
        _ ≤ d_p * fsr := Nat.mul_le_mul_left _ (Nat.le_succ _)
    have h4 : (badZ_EpEr g).card ≤ d_p * fsr := by
      refine Finset.card_biUnion_le.trans ?_
      calc _ ≤ ∑ _ws ∈ Np' ×ˢ S_of g, 1 :=
              Finset.sum_le_sum fun ws _ => Finset.card_image_le.trans (card_mul2_eq_one_odd hodd _)
        _ = d_p * (2 * (f0 - d_p)) := by simp [Finset.card_product, hNp'_card, hSg]
        _ ≤ d_p * fsr := Nat.mul_le_mul_left _ (Nat.le_succ _)
    have h5 : (badZ_EpEp1 g).card ≤ d_p * d_p :=
      Finset.card_image_le.trans_eq (by simp [Finset.card_product, hNp'_card])
    have h6 : (badZ_EpEp2 g).card ≤ Nat.gcd 3 N * d_p * d_p := by
      refine Finset.card_biUnion_le.trans ?_
      calc _ ≤ ∑ _ww ∈ Np' ×ˢ Np', Nat.gcd 3 N :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (card_mul3_eq_le_gcd _)
        _ = (d_p * d_p) * Nat.gcd 3 N := by simp [Finset.card_product, hNp'_card]
        _ = Nat.gcd 3 N * d_p * d_p := by ring
    dsimp only [AllPairs, pc]
    linarith [Finset.card_union_le (badZ_ErEr g ∪ badZ_ErEp1 g ∪ badZ_ErEp2 g ∪ badZ_EpEr g ∪ badZ_EpEp1 g) (badZ_EpEp2 g),
              Finset.card_union_le (badZ_ErEr g ∪ badZ_ErEp1 g ∪ badZ_ErEp2 g ∪ badZ_EpEr g) (badZ_EpEp1 g),
              Finset.card_union_le (badZ_ErEr g ∪ badZ_ErEp1 g ∪ badZ_ErEp2 g) (badZ_EpEr g),
              Finset.card_union_le (badZ_ErEr g ∪ badZ_ErEp1 g) (badZ_ErEp2 g),
              Finset.card_union_le (badZ_ErEr g) (badZ_ErEp1 g)]
  -- Injective map `(f, x) ↦ (f ∘ p.succAbove, (f p, x))` into `I₀.biUnion AllPairs`
  let LHS := I.biUnion (fun f =>
    ((cyclicForbSet H f p ∩ cyclicForbSet H f q) \ Finset.univ.image f).image (fun x => (f, x)))
  let RHS := I₀.biUnion (fun g => (AllPairs g).image (fun zx => (g, zx)))
  have hLHS_card : LHS.card = ∑ f ∈ I,
      ((cyclicForbSet H f p ∩ cyclicForbSet H f q) \ Finset.univ.image f).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun f _ =>
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro f₁ _ f₂ _ hne; exact Finset.disjoint_left.mpr fun ⟨_, _⟩ ha hb => by
        rcases mem_image.mp ha with ⟨_, _, ea⟩; rcases mem_image.mp hb with ⟨_, _, eb⟩
        exact hne ((Prod.mk.inj ea).1.trans (Prod.mk.inj eb).1.symm)
  have hRHS_card : RHS.card ≤ pc * I₀.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ _g ∈ I₀, pc := Finset.sum_le_sum fun g hg => Finset.card_image_le.trans (hcard_All g hg)
      _ = pc * I₀.card := by simp [mul_comm]
  rw [← hLHS_card]; refine le_trans ?_ hRHS_card
  refine Finset.card_le_card_of_injOn (fun fx => (fx.1 ∘ p.succAbove, (fx.1 p, fx.2))) ?_ ?_
  · rintro ⟨f, x⟩ hfx
    rcases mem_biUnion.mp hfx with ⟨f', hf', himg⟩
    rcases mem_image.mp himg with ⟨x', hx', heq⟩
    rcases Prod.mk.inj heq with ⟨hf_eq, hx_eq⟩
    subst f'; subst x'
    rcases (mem_filter.mp hf').2 with ⟨hf0, hfd⟩
    have hg_in : (f ∘ p.succAbove) ∈ I₀ :=
      mem_filter.mpr ⟨mem_univ _, by change f (p.succAbove v₀') = 0; rw [hv0', hf0],
        hfd.1.comp Fin.succAbove_right_injective,
        fun u₁ v₁ u₂ v₂ h1 h2 hdist => by
          have hs := hfd.2 _ _ _ _ h1 h2 hdist
          rcases Sym2.eq_iff.mp hs with ⟨a, b⟩ | ⟨a, b⟩
          · rw [Fin.succAbove_right_injective a, Fin.succAbove_right_injective b]
          · rw [Fin.succAbove_right_injective a, Fin.succAbove_right_injective b, Sym2.eq_swap]⟩
    rcases mem_sdiff.mp hx' with ⟨hinter, hnim⟩
    rcases mem_inter.mp hinter with ⟨hxp, hxq⟩
    have hne_p : x ≠ f p := fun h => hnim (mem_image.mpr ⟨p, mem_univ _, h.symm⟩)
    have hne_q : x ≠ f q := fun h => hnim (mem_image.mpr ⟨q, mem_univ _, h.symm⟩)
    rcases mem_image.mp (by unfold cyclicForbSet at hxp; exact (mem_insert.mp hxp).resolve_left hne_p)
      with ⟨s₁, hs₁, hs₁_eq⟩
    rcases mem_image.mp (by unfold cyclicForbSet at hxq; exact (mem_insert.mp hxq).resolve_left hne_q)
      with ⟨s₂, hs₂, hs₂_eq⟩
    have hc₁ := mem_cyclicForbSet_delV_iff H f p s₁ hs₁
    have hc₂ := mem_cyclicForbSet_delV_iff H f p s₂ hs₂
    have hmem_all : (f p, x) ∈ AllPairs (f ∘ p.succAbove) := by
      have hgq : (f ∘ p.succAbove) q' = f q := by change f (p.succAbove q') = f q; rw [hq']
      rcases hc₁ with h1r | ⟨w₁, hw₁, hw₁s⟩
      · rcases hc₂ with h2r | ⟨w₂, hw₂, hw₂s⟩
        · have hne12 : s₁ ≠ s₂ := fun h => hpq (hfd.1 (by linear_combination hs₁_eq - hs₂_eq - h))
          exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_image.mpr ⟨(s₁, s₂), mem_offDiag.mpr ⟨h1r, h2r, hne12⟩,
              Prod.ext (by linear_combination hs₂_eq - hs₁_eq + hgq) (by linear_combination hs₂_eq + hgq)⟩)))))
        · rcases Fin.exists_succAbove_eq (H.ne_of_adj hw₂).symm with ⟨w₂', hw₂'⟩
          have hw₂N : w₂' ∈ Np' := mem_filter.mpr ⟨mem_univ _, hw₂'.symm ▸ hw₂⟩
          have hgw₂ : (f ∘ p.succAbove) w₂' = f w₂ := by change f (p.succAbove w₂') = f w₂; rw [hw₂']
          rcases hw₂s with hpos | hneg
          · have hs1_eq : s₁ = f q - f w₂ := by linear_combination hs₁_eq - hs₂_eq + hpos
            have hs1_in : (f ∘ p.succAbove) q' - (f ∘ p.succAbove) w₂' ∈ S_of (f ∘ p.succAbove) := by
              rw [hgq, hgw₂, ← hs1_eq]; exact h1r
            exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
              (mem_biUnion.mpr ⟨w₂', mem_filter.mpr ⟨hw₂N, hs1_in⟩,
                mem_image.mpr ⟨f p, mem_univ _, Prod.ext rfl (by rw [hgq, hgw₂, ← hs1_eq]; exact hs₁_eq)⟩⟩)))))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
              (mem_biUnion.mpr ⟨(w₂', s₁), mem_product.mpr ⟨hw₂N, h1r⟩,
                mem_image.mpr ⟨f p, mem_filter.mpr ⟨mem_univ _, by rw [hgq, hgw₂]; linear_combination hs₁_eq - hs₂_eq + hneg⟩,
                  Prod.ext rfl hs₁_eq⟩⟩))))
      · rcases Fin.exists_succAbove_eq (H.ne_of_adj hw₁).symm with ⟨w₁', hw₁'⟩
        have hw₁N : w₁' ∈ Np' := mem_filter.mpr ⟨mem_univ _, hw₁'.symm ▸ hw₁⟩
        have hgw₁ : (f ∘ p.succAbove) w₁' = f w₁ := by change f (p.succAbove w₁') = f w₁; rw [hw₁']
        rcases hw₁s with hpos1 | hneg1
        · have hx_eq : x = (2 : ZMod N) * f p - f w₁ := by linear_combination -hs₁_eq + hpos1
          rcases hc₂ with h2r | ⟨w₂, hw₂, hw₂s⟩
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _
              (mem_biUnion.mpr ⟨(w₁', s₂), mem_product.mpr ⟨hw₁N, h2r⟩,
                mem_image.mpr ⟨f p, mem_filter.mpr ⟨mem_univ _, by rw [hgq, hgw₁]; linear_combination -(hs₂_eq + hx_eq)⟩,
                  Prod.ext rfl (by rw [hgw₁]; exact hx_eq.symm)⟩⟩)))
          · rcases Fin.exists_succAbove_eq (H.ne_of_adj hw₂).symm with ⟨w₂', hw₂'⟩
            have hw₂N : w₂' ∈ Np' := mem_filter.mpr ⟨mem_univ _, hw₂'.symm ▸ hw₂⟩
            have hgw₂ : (f ∘ p.succAbove) w₂' = f w₂ := by change f (p.succAbove w₂') = f w₂; rw [hw₂']
            rcases hw₂s with hpos2 | hneg2
            · exact mem_union_left _ (mem_union_right _
                (mem_image.mpr ⟨(w₁', w₂'), mem_product.mpr ⟨hw₁N, hw₂N⟩,
                  Prod.ext (by rw [hgq, hgw₁, hgw₂]; linear_combination hs₂_eq + hx_eq - hpos2)
                    (by dsimp only; rw [hgq, hgw₁, hgw₂]
                        have hz : f p = f q + f w₁ - f w₂ := by linear_combination -(hs₂_eq + hx_eq - hpos2)
                        rw [← hz]; exact hx_eq.symm)⟩))
            · exact mem_union_right _
                (mem_biUnion.mpr ⟨(w₁', w₂'), mem_product.mpr ⟨hw₁N, hw₂N⟩,
                  mem_image.mpr ⟨f p, mem_filter.mpr ⟨mem_univ _, by rw [hgq, hgw₁, hgw₂]; linear_combination -(hs₂_eq - hneg2 + hx_eq)⟩,
                    Prod.ext rfl (by rw [hgw₁]; exact hx_eq.symm)⟩⟩)
        · exfalso
          exact hnim (mem_image.mpr ⟨w₁, mem_univ _, by linear_combination hs₁_eq - hneg1⟩)
    exact Finset.mem_coe.mpr (mem_biUnion.mpr ⟨f ∘ p.succAbove, hg_in, mem_image.mpr ⟨(f p, x), hmem_all, rfl⟩⟩)
  · rintro ⟨f₁, x₁⟩ _ ⟨f₂, x₂⟩ _ heq
    rcases Prod.mk.inj heq with ⟨hg, hzx⟩
    rcases Prod.mk.inj hzx with ⟨hz, hx⟩
    refine Prod.ext (funext fun u => ?_) hx
    by_cases hu : u = p
    · subst hu; exact hz
    · rcases Fin.exists_succAbove_eq hu with ⟨i, rfl⟩
      exact congrFun hg i

/-! ### Section 2: Cyclic Tripartite Restricted-Domain DS & Even-`m` Disproofs -/

private lemma cyc_tri_card_le_sum_avoid {r m a b c sa sb sc : ℕ}
    (ha : 1 ≤ a) (pt : Fin 3)
    (hpart_ok : match pt with | 0 => 2 ≤ a | 1 => 1 ≤ b | 2 => 1 ≤ c)
    (hsa_eq : sa = if pt = 0 then a - 1 else a)
    (hsb_eq : sb = if pt = 1 then b - 1 else b)
    (hsc_eq : sc = if pt = 2 then c - 1 else c)
    (hsa_pos : 1 ≤ sa) :
    (Idist0 (r := r) (m := m) (graphTripartite a b c) ⟨0, by omega⟩).card ≤
      ∑ f₀ ∈ Idist0 (r := r) (m := m) (graphTripartite sa sb sc) ⟨0, by omega⟩,
        ((Finset.univ \ Finset.univ.image f₀).filter
          (fun x => ∀ i ∈ Finset.univ.filter (fun i : Fin (sa + sb + sc) => triPart sa sb sc i ≠ pt),
            x ∉ cyclicForbSet (graphTripartite sa sb sc) f₀ i)).card := by
  classical
  subst hsa_eq; subst hsb_eq; subst hsc_eq
  set v0 := (if pt = 0 then a - 1 else a) + (if pt = 1 then b - 1 else b) + (if pt = 2 then c - 1 else c)
  set H₀ := graphTripartite (if pt = 0 then a - 1 else a) (if pt = 1 then b - 1 else b) (if pt = 2 then c - 1 else c)
  set N : Finset (Fin v0) := Finset.univ.filter (fun i => triPart _ _ _ i ≠ pt)
  set I0 := Idist0 (r := r) (m := m) H₀ ⟨0, by omega⟩
  have hlen : a + b + c = v0 + 1 := by rcases fin3_cases pt with rfl | rfl | rfl <;> dsimp [v0] at hpart_ok ⊢ <;> omega
  let w : Fin (a + b + c) := match pt with
    | 0 => ⟨a - 1, by omega⟩ | 1 => ⟨a + (b - 1), by omega⟩ | 2 => ⟨a + b + (c - 1), by omega⟩
  have hwp : triPart a b c w = pt := by
    rcases fin3_cases pt with rfl | rfl | rfl <;> (dsimp [triPart, w] at hpart_ok ⊢; split_ifs <;> omega)
  let H := graphTripartite a b c
  have hpart_succ : ∀ i : Fin v0, triPart a b c (hlen.symm ▸ (hlen ▸ w).succAbove i) = triPart (if pt = 0 then a - 1 else a) (if pt = 1 then b - 1 else b) (if pt = 2 then c - 1 else c) i := by
    intro i; unfold triPart; rw [val_cast_succAbove hlen w i]
    rcases fin3_cases pt with rfl | rfl | rfl <;> (dsimp [w] at hpart_ok ⊢; split_ifs <;> omega)
  have hv0_eq : hlen.symm ▸ (hlen ▸ w).succAbove ⟨0, by omega⟩ = (⟨0, by omega⟩ : Fin (a + b + c)) := by
    apply Fin.ext; rw [val_cast_succAbove hlen w ⟨0, by omega⟩]
    have hwpos : 0 < w.val := by rcases fin3_cases pt with rfl | rfl | rfl <;> dsimp [w] at hpart_ok ⊢ <;> omega
    simp [hwpos]
  let Ext := I0.biUnion (fun f₀ =>
    ((Finset.univ \ Finset.univ.image f₀).filter
      (fun x => ∀ i ∈ N, x ∉ cyclicForbSet H₀ f₀ i)).image (fun x => (f₀, x)))
  have hExt : Ext.card = ∑ f₀ ∈ I0, ((Finset.univ \ Finset.univ.image f₀).filter
      (fun x => ∀ i ∈ N, x ∉ cyclicForbSet H₀ f₀ i)).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro f₁ _ f₂ _ hne; exact Finset.disjoint_left.mpr fun ⟨_, _⟩ ha1 hb1 => by
        rcases mem_image.mp ha1 with ⟨_, _, ea⟩; rcases mem_image.mp hb1 with ⟨_, _, eb⟩
        exact hne ((Prod.mk.inj ea).1.trans (Prod.mk.inj eb).1.symm)
  rw [← hExt]
  let toPair (f : Fin (a + b + c) → ZMod (2 * r * m + 1)) : (Fin v0 → ZMod (2 * r * m + 1)) × ZMod (2 * r * m + 1) :=
    (fun i => f (hlen.symm ▸ (hlen ▸ w).succAbove i), f w)
  refine Finset.card_le_card_of_injOn toPair ?_ ?_
  · intro f hf
    rcases (mem_filter.mp hf).2 with ⟨hf0, hfd⟩
    have hinj_s : Function.Injective (fun i : Fin v0 => hlen.symm ▸ (hlen ▸ w).succAbove i) := fun i j hij =>
      Fin.succAbove_right_injective ((castFin_eq_iff hlen.symm _ _).mp hij)
    have hf0_in : (fun i => f (hlen.symm ▸ (hlen ▸ w).succAbove i)) ∈ I0 :=
      mem_filter.mpr ⟨mem_univ _, by change f (hlen.symm ▸ (hlen ▸ w).succAbove ⟨0, by omega⟩) = 0; rw [hv0_eq, hf0],
        hfd.1.comp hinj_s, fun u₁ v₁ u₂ v₂ h1 h2 hdist => by
          have h1' : H.Adj (hlen.symm ▸ (hlen ▸ w).succAbove u₁) (hlen.symm ▸ (hlen ▸ w).succAbove v₁) := by
            change triPart a b c _ ≠ triPart a b c _; rwa [hpart_succ u₁, hpart_succ v₁]
          have h2' : H.Adj (hlen.symm ▸ (hlen ▸ w).succAbove u₂) (hlen.symm ▸ (hlen ▸ w).succAbove v₂) := by
            change triPart a b c _ ≠ triPart a b c _; rwa [hpart_succ u₂, hpart_succ v₂]
          rcases Sym2.eq_iff.mp (hfd.2 _ _ _ _ h1' h2' hdist) with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · rw [hinj_s e1, hinj_s e2]
          · rw [hinj_s e1, hinj_s e2, Sym2.eq_swap]⟩
    refine Finset.mem_coe.mpr (mem_biUnion.mpr ⟨_, hf0_in, mem_image.mpr ⟨f w,
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩, fun i hi hforb => ?_⟩, rfl⟩⟩)
    · rcases mem_image.mp hmem with ⟨i, _, hi⟩
      exact Fin.succAbove_ne (hlen ▸ w) i ((castFin_symm_eq hlen _ _).mp (hfd.1 hi))
    · have hadj_wi : H.Adj w (hlen.symm ▸ (hlen ▸ w).succAbove i) := by
        change triPart a b c w ≠ triPart a b c _; rw [hwp, hpart_succ i]; exact (mem_filter.mp hi).2.symm
      have hne_i : f w ≠ f (hlen.symm ▸ (hlen ▸ w).succAbove i) := fun h =>
        Fin.succAbove_ne (hlen ▸ w) i ((castFin_symm_eq hlen _ _).mp (hfd.1 h.symm))
      unfold cyclicForbSet at hforb
      rcases mem_image.mp ((mem_insert.mp hforb).resolve_left hne_i) with ⟨s, hs, hsub⟩
      have hdist_eq : ∃ e ∈ H₀.edgeFinset,
          absDist r m (f w) (f (hlen.symm ▸ (hlen ▸ w).succAbove i)) =
          absDist r m (f (hlen.symm ▸ (hlen ▸ w).succAbove e.out.1))
            (f (hlen.symm ▸ (hlen ▸ w).succAbove e.out.2)) := by
        unfold cyclicDiffSet at hs
        rcases mem_union.mp hs with h | h <;> rcases mem_image.mp h with ⟨e, he, rfl⟩
        · exact ⟨e, he, (absDist_eq_iff _ _ _ _).mpr (Or.inl (by linear_combination -hsub))⟩
        · exact ⟨e, he, (absDist_eq_iff _ _ _ _).mpr (Or.inr (by linear_combination -hsub))⟩
      rcases hdist_eq with ⟨e, he, had⟩
      have hadj_e : H.Adj (hlen.symm ▸ (hlen ▸ w).succAbove e.out.1)
          (hlen.symm ▸ (hlen ▸ w).succAbove e.out.2) := by
        have := edge_out_adj he; change triPart a b c _ ≠ triPart a b c _; rwa [hpart_succ, hpart_succ]
      have hs_eq := hfd.2 _ _ _ _ hadj_e hadj_wi had.symm
      rcases Sym2.eq_iff.mp hs_eq with ⟨e1, _⟩ | ⟨_, e2⟩
      · exact Fin.succAbove_ne (hlen ▸ w) e.out.1 ((castFin_symm_eq hlen _ _).mp e1)
      · exact Fin.succAbove_ne (hlen ▸ w) e.out.2 ((castFin_symm_eq hlen _ _).mp e2)
  · intro f₁ _ f₂ _ heq; rcases Prod.mk.inj heq with ⟨hg, hw⟩
    funext u; by_cases hu : u = w
    · subst hu; exact hw
    · rcases Fin.exists_succAbove_eq (castFin_ne' hlen hu) with ⟨i, hi⟩
      have hgi : f₁ (hlen.symm ▸ (hlen ▸ w).succAbove i) = f₂ (hlen.symm ▸ (hlen ▸ w).succAbove i) := congrFun hg i
      have hcast_eq : ∀ (n m : ℕ) (he : n = m) (x : Fin n), he.symm ▸ (he ▸ x) = x := fun _ _ he _ => by subst he; rfl
      have heu : hlen.symm ▸ (hlen ▸ w).succAbove i = u := by rw [hi]; exact hcast_eq _ _ hlen u
      rw [heu] at hgi; exact hgi

private lemma cyc_tri_card_N {sa sb sc : ℕ} (pt : Fin 3) :
    (Finset.univ.filter (fun i : Fin (sa + sb + sc) => triPart sa sb sc i ≠ pt)).card =
      match pt with | 0 => sb + sc | 1 => sa + sc | 2 => sa + sb := by
  let N := Finset.univ.filter (fun i : Fin (sa + sb + sc) => triPart sa sb sc i ≠ pt)
  have hpart_all : ∀ (q : Fin 3), (N.filter (fun i => triPart sa sb sc i = q)).card =
      if q = pt then 0 else match q with | 0 => sa | 1 => sb | 2 => sc := fun q => by
    by_cases hqp : q = pt
    · rw [if_pos hqp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hq; exact (mem_filter.mp hi).2 (hq.trans hqp)
    · rw [if_neg hqp]
      have heq : N.filter (fun i => triPart sa sb sc i = q) =
          Finset.univ.filter (fun i => triPart sa sb sc i = q) := by
        ext i; simp only [N, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]; intro h; rw [h]; exact hqp
      rw [heq, card_triPart_eq']; rfl
  have hNeq : N = (N.filter (fun i => triPart sa sb sc i = 0)) ∪
      (N.filter (fun i => triPart sa sb sc i = 1)) ∪
      (N.filter (fun i => triPart sa sb sc i = 2)) := by
    ext i; simp only [mem_union, mem_filter]
    constructor
    · intro hi; rcases fin3_cases (triPart sa sb sc i) with h | h | h
      · exact Or.inl (Or.inl ⟨hi, h⟩)
      · exact Or.inl (Or.inr ⟨hi, h⟩)
      · exact Or.inr ⟨hi, h⟩
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
  have dAB : Disjoint (N.filter (fun i => triPart sa sb sc i = 0)) (N.filter (fun i => triPart sa sb sc i = 1)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => absurd ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2) (by decide)
  have dABC : Disjoint ((N.filter (fun i => triPart sa sb sc i = 0)) ∪ (N.filter (fun i => triPart sa sb sc i = 1)))
      (N.filter (fun i => triPart sa sb sc i = 2)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by
      rcases mem_union.mp h1 with h1' | h1' <;>
        exact absurd ((mem_filter.mp h1').2.symm.trans (mem_filter.mp h2).2) (by decide)
  change N.card = _
  rw [hNeq, Finset.card_union_of_disjoint dABC, Finset.card_union_of_disjoint dAB,
      hpart_all 0, hpart_all 1, hpart_all 2]
  rcases fin3_cases pt with rfl | rfl | rfl <;> simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, add_zero, zero_add]

private def cyc_pair_cost (N f0 d_p : ℕ) : ℕ :=
  let fsr := 2 * (f0 - d_p) + 1
  fsr * (fsr - 1) + d_p * N + 2 * d_p * fsr + (1 + Nat.gcd 3 N) * d_p * d_p

/-- Helper: pair-out sum for cyclic tripartite neighbor set `N` (uses `min` of endpoints). -/
private lemma cyc_tri_pair_total_le {r m sa sb sc ubA ubB ubC : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hsa_pos : 1 ≤ sa) (pt : Fin 3)
    (hsubA : pt ≠ 0 → ∀ (ha2 : 2 ≤ sa), (Idist0 (r := r) (m := m) (graphTripartite (sa - 1) sb sc) ⟨0, by omega⟩).card ≤ ubA)
    (hsubB : pt ≠ 1 → ∀ (_hb1 : 1 ≤ sb), (Idist0 (r := r) (m := m) (graphTripartite sa (sb - 1) sc) ⟨0, by omega⟩).card ≤ ubB)
    (hsubC : pt ≠ 2 → ∀ (_hc1 : 1 ≤ sc), (Idist0 (r := r) (m := m) (graphTripartite sa sb (sc - 1)) ⟨0, by omega⟩).card ≤ ubC) :
    let Nmod := 2 * r * m + 1
    let v0 := sa + sb + sc
    let f0 := sa * sb + sb * sc + sc * sa
    let dA := sb + sc; let dB := sa + sc; let dC := sa + sb
    let pA := cyc_pair_cost Nmod f0 dA * ubA
    let pB := cyc_pair_cost Nmod f0 dB * ubB
    let pC := cyc_pair_cost Nmod f0 dC * ubC
    let H₀ := graphTripartite sa sb sc
    let N : Finset (Fin v0) := Finset.univ.filter (fun i => triPart sa sb sc i ≠ pt)
    let I0 := Idist0 (r := r) (m := m) H₀ ⟨0, by omega⟩
    let pair_out := match pt with
      | 0 => sb.choose 2 * pB + sc.choose 2 * pC + sb * sc * min pB pC
      | 1 => (sa - 1) * pA + sc * pC + (sa - 1).choose 2 * pA + sc.choose 2 * pC + (sa - 1) * sc * min pA pC
      | 2 => (sa - 1) * pA + sb * pB + (sa - 1).choose 2 * pA + sb.choose 2 * pB + (sa - 1) * sb * min pA pB
    ∑ f ∈ I0, ∑ p ∈ N.offDiag,
      ((cyclicForbSet H₀ f p.1 ∩ cyclicForbSet H₀ f p.2) \ Finset.univ.image f).card ≤ 2 * pair_out := by
  classical
  intro Nmod v0 f0 dA dB dC pA pB pC H₀ N I0 pair_out
  let v0_idx : Fin v0 := ⟨0, by omega⟩
  have hv0_eq : v0 = (v0 - 1) + 1 := by omega
  have hE0 : H₀.edgeFinset.card = f0 := card_edges_tripartite' sa sb sc
  have hdel_le : ∀ (p : Fin v0) (hp0 : p ≠ v0_idx), triPart sa sb sc p ≠ pt →
      (Idist0 (r := r) (m := m) (delV (hv0_eq ▸ H₀) (hv0_eq ▸ p))
        (Classical.choose (Fin.exists_succAbove_eq (castFin_ne' hv0_eq hp0).symm))).card ≤
      match triPart sa sb sc p with | 0 => ubA | 1 => ubB | 2 => ubC := by
    intro p hp0 hpt
    have hlt0 : 0 < p.val := Nat.pos_of_ne_zero fun h => hp0 (Fin.ext h)
    let v0' := Classical.choose (Fin.exists_succAbove_eq (castFin_ne' hv0_eq hp0).symm)
    have hv0' : (hv0_eq ▸ p).succAbove v0' = (hv0_eq ▸ v0_idx) :=
      Classical.choose_spec (Fin.exists_succAbove_eq (castFin_ne' hv0_eq hp0).symm)
    have hv0'_val : v0'.val = 0 := by
      have hcast_v : ∀ (n k : ℕ) (hn : n = k) (x : Fin n), (hn ▸ x).val = x.val := fun _ _ hn _ => by subst hn; rfl
      have h1 : (hv0_eq.symm ▸ (hv0_eq ▸ p).succAbove v0').val = (hv0_eq.symm ▸ hv0_eq ▸ v0_idx).val :=
        congrArg (fun x => (hv0_eq.symm ▸ x).val) hv0'
      rw [val_cast_succAbove hv0_eq p v0', hcast_v _ _ hv0_eq.symm _, hcast_v _ _ hv0_eq v0_idx] at h1
      dsimp [v0_idx] at h1; split_ifs at h1; omega
    have hsub_iso : ∀ (sa' sb' sc' : ℕ) (hsa' : 1 ≤ sa')
        (ha' : sa' = if triPart sa sb sc p = 0 then sa - 1 else sa)
        (hb' : sb' = if triPart sa sb sc p = 1 then sb - 1 else sb)
        (hc' : sc' = if triPart sa sb sc p = 2 then sc - 1 else sc)
        (hlen' : sa + sb + sc = (sa' + sb' + sc') + 1),
        (Idist0 (r := r) (m := m) (delV (hv0_eq ▸ H₀) (hv0_eq ▸ p)) v0').card =
          (Idist0 (r := r) (m := m) (graphTripartite sa' sb' sc') ⟨0, by omega⟩).card := by
      intro sa' sb' sc' hsa' ha' hb' hc' hlen'
      let e := delVTriIso p (triPart sa sb sc p) rfl sa' sb' sc' ha' hb' hc' hlen'
      have h1 : (Idist0 (r := r) (m := m) (delV (hlen' ▸ H₀) (hlen' ▸ p)) ⟨0, by omega⟩).card =
          (Idist0 (r := r) (m := m) (graphTripartite sa' sb' sc') ⟨0, by omega⟩).card := by
        refine Finset.card_bij (fun f _ => f ∘ e.symm) ?_ ?_ ?_
        · intro f hf; rcases (mem_filter.mp hf).2 with ⟨hf0, hfd⟩
          have he0 : e.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
          exact mem_filter.mpr ⟨mem_univ _, by change f (e.symm ⟨0, _⟩) = 0; rw [he0, hf0],
            hfd.1.comp e.symm.injective, fun u₁ v₁ u₂ v₂ h1 h2 hdist => by
              have h1' : (delV (hlen' ▸ H₀) (hlen' ▸ p)).Adj (e.symm u₁) (e.symm v₁) :=
                e.map_rel_iff'.mp (by
                  show (graphTripartite sa' sb' sc').Adj (e (e.symm u₁)) (e (e.symm v₁))
                  rw [e.apply_symm_apply, e.apply_symm_apply]; exact h1)
              have h2' : (delV (hlen' ▸ H₀) (hlen' ▸ p)).Adj (e.symm u₂) (e.symm v₂) :=
                e.map_rel_iff'.mp (by
                  show (graphTripartite sa' sb' sc').Adj (e (e.symm u₂)) (e (e.symm v₂))
                  rw [e.apply_symm_apply, e.apply_symm_apply]; exact h2)
              rcases Sym2.eq_iff.mp (hfd.2 _ _ _ _ h1' h2' hdist) with ⟨a, b⟩ | ⟨a, b⟩
              · rw [e.symm.injective a, e.symm.injective b]
              · rw [e.symm.injective a, e.symm.injective b, Sym2.eq_swap]⟩
        · intro f₁ _ f₂ _ h; funext u; simpa using congrFun h (e u)
        · intro g hg; rcases (mem_filter.mp hg).2 with ⟨hg0, hgd⟩
          have he0 : e ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
          refine ⟨g ∘ e, mem_filter.mpr ⟨mem_univ _, by change g (e ⟨0, _⟩) = 0; rw [he0, hg0],
            hgd.1.comp e.injective, fun u₁ v₁ u₂ v₂ h1 h2 hdist => by
              have h1' := e.map_rel_iff'.mpr h1
              have h2' := e.map_rel_iff'.mpr h2
              rcases Sym2.eq_iff.mp (hgd.2 _ _ _ _ h1' h2' hdist) with ⟨a, b⟩ | ⟨a, b⟩
              · rw [e.injective a, e.injective b]
              · rw [e.injective a, e.injective b, Sym2.eq_swap]⟩, by funext u; simp⟩
      have hcast : ∀ (k1 k2 : ℕ) (hk : k1 = k2) (h1 : v0 = k1 + 1) (h2 : v0 = k2 + 1) (x : Fin k1),
          x.val = 0 → (Idist0 (r := r) (m := m) (delV (h1 ▸ H₀) (h1 ▸ p)) x).card =
          (Idist0 (r := r) (m := m) (delV (h2 ▸ H₀) (h2 ▸ p)) ⟨0, by omega⟩).card := by
        intro k1 k2 hk h1 h2 x hx; subst hk; congr 2; exact Fin.ext hx
      exact (hcast _ _ (by omega) hv0_eq hlen' v0' hv0'_val).trans h1
    rcases fin3_cases (triPart sa sb sc p) with hp | hp | hp
    · rw [hp]; have hsa2 : 2 ≤ sa := by
        have := p.isLt; dsimp [triPart] at hp; split_ifs at hp
        · omega
        · exfalso; exact absurd hp (by decide)
        · exfalso; exact absurd hp (by decide)
      rw [hsub_iso (sa - 1) sb sc (by omega) (by simp [hp]) (by simp [hp]) (by simp [hp]) (by omega)]
      exact hsubA (Ne.symm (hp ▸ hpt)) hsa2
    · rw [hp]; have hsb1 : 1 ≤ sb := by
        have := p.isLt; dsimp [triPart] at hp; split_ifs at hp
        · exfalso; exact absurd hp (by decide)
        · omega
        · exfalso; exact absurd hp (by decide)
      rw [hsub_iso sa (sb - 1) sc hsa_pos (by simp [hp]) (by simp [hp]) (by simp [hp]) (by omega)]
      exact hsubB (Ne.symm (hp ▸ hpt)) hsb1
    · rw [hp]; have hsc1 : 1 ≤ sc := by
        have := p.isLt; dsimp [triPart] at hp; split_ifs at hp
        · exfalso; exact absurd hp (by decide)
        · exfalso; exact absurd hp (by decide)
        · omega
      rw [hsub_iso sa sb (sc - 1) hsa_pos (by simp [hp]) (by simp [hp]) (by simp [hp]) (by omega)]
      exact hsubC (Ne.symm (hp ▸ hpt)) hsc1
  have hsingle : ∀ (p q : Fin v0), p ∈ N → p ≠ v0_idx → p ≠ q →
      ∑ f ∈ I0, ((cyclicForbSet H₀ f p ∩ cyclicForbSet H₀ f q) \ Finset.univ.image f).card ≤
        match triPart sa sb sc p with | 0 => pA | 1 => pB | 2 => pC := by
    intro p q hp hp0 hpq
    have hcp : ∀ (n k : ℕ) (hn : n = k + 1) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (v0x px qx : Fin n) (hpx0 : px ≠ v0x) (hpxq : px ≠ qx),
        ∑ f ∈ Idist0 (r := r) (m := m) G v0x,
          ((cyclicForbSet G f px ∩ cyclicForbSet G f qx) \ Finset.univ.image f).card ≤
        cyc_pair_cost Nmod G.edgeFinset.card (G.degree px) *
          (Idist0 (r := r) (m := m) (delV (hn ▸ G) (hn ▸ px))
            (Classical.choose (Fin.exists_succAbove_eq (castFin_ne' hn hpx0).symm))).card := by
      intro n k hn G _ v0x px qx hpx0 hpxq; subst hn
      exact cyclic_restricted_pair_out_le hm hr G v0x px qx hpx0 hpxq
    have h1 := (hcp v0 (v0 - 1) hv0_eq H₀ v0_idx p q hp0 hpq).trans
      (Nat.mul_le_mul_left _ (hdel_le p hp0 (mem_filter.mp hp).2))
    rw [hE0, degree_tripartite' p] at h1
    rcases fin3_cases (triPart sa sb sc p) with hh | hh | hh <;> (rw [hh] at h1 ⊢; exact h1)
  have hpair_eval : ∑ p ∈ N.offDiag,
      (let pv (x : Fin v0) := match triPart sa sb sc x with | 0 => pA | 1 => pB | 2 => pC
       if p.1 = v0_idx then pv p.2 else if p.2 = v0_idx then pv p.1 else min (pv p.1) (pv p.2)) =
      2 * pair_out := by
    let pv (x : Fin v0) := match triPart sa sb sc x with | 0 => pA | 1 => pB | 2 => pC
    let g (i j : Fin v0) := if i = v0_idx then pv j else if j = v0_idx then pv i else min (pv i) (pv j)
    let NA := N.filter (fun i => triPart sa sb sc i = 0)
    let NB := N.filter (fun i => triPart sa sb sc i = 1)
    let NC := N.filter (fun i => triPart sa sb sc i = 2)
    have h0_tp : triPart sa sb sc v0_idx = 0 := by dsimp [triPart, v0_idx]; rw [if_pos (by omega)]
    have hcard_q : ∀ (q : Fin 3), (N.filter (fun i => triPart sa sb sc i = q)).card =
        if q = pt then 0 else match q with | 0 => sa | 1 => sb | 2 => sc := fun q => by
      by_cases hqp : q = pt
      · rw [if_pos hqp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi hq; exact (mem_filter.mp hi).2 (hq.trans hqp)
      · rw [if_neg hqp]
        have heq : N.filter (fun i => triPart sa sb sc i = q) = Finset.univ.filter (fun i => triPart sa sb sc i = q) := by
          ext i; simp only [N, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]; intro h; rw [h]; exact hqp
        rw [heq, card_triPart_eq']; rfl
    have hsum_part : ∀ (fn : Fin v0 → ℕ), ∑ x ∈ N, fn x = (∑ x ∈ NA, fn x) + (∑ x ∈ NB, fn x) + (∑ x ∈ NC, fn x) := fun fn => by
      have hNeq : N = NA ∪ NB ∪ NC := by
        ext i; simp only [NA, NB, NC, mem_union, mem_filter]; constructor
        · intro hi; rcases fin3_cases (triPart sa sb sc i) with h | h | h
          · exact Or.inl (Or.inl ⟨hi, h⟩)
          · exact Or.inl (Or.inr ⟨hi, h⟩)
          · exact Or.inr ⟨hi, h⟩
        · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
      have dAB : Disjoint NA NB := Finset.disjoint_left.mpr fun _ h1 h2 =>
        absurd ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2) (by decide)
      have dABC : Disjoint (NA ∪ NB) NC := Finset.disjoint_left.mpr fun _ h1 h2 => by
        rcases mem_union.mp h1 with h1' | h1' <;>
          exact absurd ((mem_filter.mp h1').2.symm.trans (mem_filter.mp h2).2) (by decide)
      rw [hNeq, Finset.sum_union dABC, Finset.sum_union dAB]
    have hsplit : ∑ p ∈ N.offDiag, g p.1 p.2 = ∑ i ∈ N, ∑ j ∈ N.erase i, g i j := by
      have heq : N.offDiag = N.biUnion (fun i => (N.erase i).image (fun j => (i, j))) := by
        ext ⟨i, j⟩; simp [mem_offDiag, mem_biUnion, mem_erase, and_comm, and_left_comm, ne_comm]
      rw [heq, Finset.sum_biUnion]
      · exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)
      · intro i₁ _ i₂ _ hne; exact Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 => by
          rcases mem_image.mp h1 with ⟨_, _, e1⟩; rcases mem_image.mp h2 with ⟨_, _, e2⟩
          exact hne ((Prod.mk.inj e1).1.trans (Prod.mk.inj e2).1.symm)
    have hpair_sym : ∑ i ∈ N, ∑ j ∈ N.erase i, g i j = 2 * pair_out := by
      have hne_B : ∀ j ∈ NB, j ≠ v0_idx := fun j hj h => by
        have h2 := (mem_filter.mp hj).2; rw [h, h0_tp] at h2; exact absurd h2 (by decide)
      have hne_C : ∀ j ∈ NC, j ≠ v0_idx := fun j hj h => by
        have h2 := (mem_filter.mp hj).2; rw [h, h0_tp] at h2; exact absurd h2 (by decide)
      have hch2 : ∀ x : ℕ, x * (x - 1) = 2 * x.choose 2 := fun x => by
        have hd : 2 ∣ x * (x - 1) := by
          cases Nat.even_or_odd x with
          | inl he => rcases he with ⟨t, rfl⟩; exact ⟨t * (t + t - 1), by ring⟩
          | inr ho => rcases ho with ⟨t, rfl⟩; exact ⟨(2 * t + 1) * t, by rw [show 2 * t + 1 - 1 = 2 * t by omega]; ring⟩
        rw [Nat.choose_two_right, Nat.mul_div_cancel' hd]
      have hz : ∀ (S : Finset (Fin v0)), S.card = 0 → ∀ f : Fin v0 → ℕ, ∑ x ∈ S, f x = 0 :=
        fun S h f => by rw [Finset.card_eq_zero.mp h, Finset.sum_empty]
      have hms : ∀ (x y : ℕ), x * (x - 1) * y + x * y = x * (x * y) := fun x y => by
        cases x with | zero => simp | succ t => simp only [Nat.add_sub_cancel]; ring
      have hsc_add : ∀ (S : Finset (Fin v0)) (x rhs : ℕ),
          (∀ i ∈ S, (∑ j ∈ N.erase i, g i j) + x = rhs) →
          (∑ i ∈ S, ∑ j ∈ N.erase i, g i j) + S.card * x = S.card * rhs := fun S x rhs h => by
        calc _ = ∑ i ∈ S, ((∑ j ∈ N.erase i, g i j) + x) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
          _ = ∑ _i ∈ S, rhs := Finset.sum_congr rfl h
          _ = S.card * rhs := by rw [Finset.sum_const, smul_eq_mul]
      have hsum_j_0 : v0_idx ∈ N → ∑ j ∈ N.erase v0_idx, g v0_idx j =
          (if pt = 0 then 0 else (sa - 1) * pA) + (if pt = 1 then 0 else sb * pB) + (if pt = 2 then 0 else sc * pC) := by
        intro hv0N
        have hpt0 : pt ≠ 0 := fun h => (mem_filter.mp hv0N).2 (h0_tp.trans h.symm)
        have hadd := Finset.add_sum_erase N pv hv0N
        have htot : ∑ j ∈ N, pv j = sa * pA + (if pt = 1 then 0 else sb * pB) + (if pt = 2 then 0 else sc * pC) := by
          rw [hsum_part]
          have sA : ∑ j ∈ NA, pv j = sa * pA := by
            rw [Finset.sum_congr rfl (g := fun _ => pA) (fun j hj => by simp [pv, (mem_filter.mp hj).2]), Finset.sum_const, smul_eq_mul,
                show NA.card = sa from by rw [hcard_q 0, if_neg (Ne.symm hpt0)]]
          have sB : ∑ j ∈ NB, pv j = if pt = 1 then 0 else sb * pB := by
            rw [Finset.sum_congr rfl (g := fun _ => pB) (fun j hj => by simp [pv, (mem_filter.mp hj).2]), Finset.sum_const, smul_eq_mul,
                show NB.card = if pt = 1 then 0 else sb from by rw [hcard_q 1]; by_cases h : pt = 1 <;> simp [h, eq_comm]]
            split_ifs <;> simp
          have sC : ∑ j ∈ NC, pv j = if pt = 2 then 0 else sc * pC := by
            rw [Finset.sum_congr rfl (g := fun _ => pC) (fun j hj => by simp [pv, (mem_filter.mp hj).2]), Finset.sum_const, smul_eq_mul,
                show NC.card = if pt = 2 then 0 else sc from by rw [hcard_q 2]; by_cases h : pt = 2 <;> simp [h, eq_comm]]
            split_ifs <;> simp
          rw [sA, sB, sC]
        have hcg : ∑ j ∈ N.erase v0_idx, g v0_idx j = ∑ j ∈ N.erase v0_idx, pv j :=
          Finset.sum_congr rfl fun j _ => by simp [g]
        have hpv0 : pv v0_idx = pA := by simp [pv, h0_tp]
        have hsap : sa * pA = (sa - 1) * pA + pA := by
          conv_lhs => rw [show sa = (sa - 1) + 1 by omega]; rw [add_mul, one_mul]
        rw [hcg, if_neg hpt0]; rw [hpv0, htot, hsap] at hadd; omega
      have hsum_j_non0 : ∀ (i : Fin v0), i ∈ N → i ≠ v0_idx →
          (∑ j ∈ N.erase i, g i j) + pv i =
            (if pt = 0 then 0 else pv i + (sa - 1) * min (pv i) pA) +
            (if pt = 1 then 0 else sb * min (pv i) pB) +
            (if pt = 2 then 0 else sc * min (pv i) pC) := by
        intro i hi hi0
        let fi (j : Fin v0) := if j = v0_idx then pv i else min (pv i) (pv j)
        have hcg : ∑ j ∈ N.erase i, g i j = ∑ j ∈ N.erase i, fi j :=
          Finset.sum_congr rfl fun j _ => by simp [g, fi, hi0]
        have hadd := Finset.add_sum_erase N fi hi
        have hfii : fi i = pv i := by simp [fi, hi0]
        rw [hcg, ← hfii, add_comm, hadd, hsum_part]
        have sA : ∑ j ∈ NA, fi j = if pt = 0 then 0 else pv i + (sa - 1) * min (pv i) pA := by
          by_cases hpt0 : pt = 0
          · rw [if_pos hpt0]; exact hz NA (by rw [hcard_q 0, if_pos hpt0.symm]) fi
          · rw [if_neg hpt0]
            have hm0 : v0_idx ∈ NA := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [h0_tp]; exact Ne.symm hpt0⟩, h0_tp⟩
            have h1 : ∑ j ∈ NA.erase v0_idx, fi j = ∑ _j ∈ NA.erase v0_idx, min (pv i) pA :=
              Finset.sum_congr rfl fun j hj => by simp [fi, (mem_erase.mp hj).1, pv, (mem_filter.mp (mem_erase.mp hj).2).2]
            rw [← Finset.add_sum_erase NA fi hm0, show fi v0_idx = pv i by simp [fi], h1,
                Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hm0,
                show NA.card = sa from by rw [hcard_q 0, if_neg (Ne.symm hpt0)]]
        have sB : ∑ j ∈ NB, fi j = if pt = 1 then 0 else sb * min (pv i) pB := by
          have h1 : ∑ j ∈ NB, fi j = ∑ _j ∈ NB, min (pv i) pB :=
            Finset.sum_congr rfl fun j hj => by simp [fi, hne_B j hj, pv, (mem_filter.mp hj).2]
          rw [h1, Finset.sum_const, smul_eq_mul,
              show NB.card = if pt = 1 then 0 else sb from by rw [hcard_q 1]; by_cases h : pt = 1 <;> simp [h, eq_comm]]
          split_ifs <;> simp
        have sC : ∑ j ∈ NC, fi j = if pt = 2 then 0 else sc * min (pv i) pC := by
          have h1 : ∑ j ∈ NC, fi j = ∑ _j ∈ NC, min (pv i) pC :=
            Finset.sum_congr rfl fun j hj => by simp [fi, hne_C j hj, pv, (mem_filter.mp hj).2]
          rw [h1, Finset.sum_const, smul_eq_mul,
              show NC.card = if pt = 2 then 0 else sc from by rw [hcard_q 2]; by_cases h : pt = 2 <;> simp [h, eq_comm]]
          split_ifs <;> simp
        rw [sA, sB, sC, hfii]
      have hsa_add : (sa - 1) * pA + (sa - 1) * ((sa - 1) * pA) =
          2 * (sa - 1) * pA + ((sa - 1) * (sa - 1 - 1)) * pA := by
        cases h : sa - 1 with | zero => simp | succ t => simp only [Nat.add_sub_cancel]; ring
      rw [hsum_part]
      rcases fin3_cases pt with rfl | rfl | rfl
      · have hA0 : ∑ i ∈ NA, ∑ j ∈ N.erase i, g i j = 0 := hz NA (by rw [hcard_q 0]; simp) _
        have hB_s := hsc_add NB pB (sb * pB + sc * min pB pC) fun i hi => by
          have hs := hsum_j_non0 i (mem_filter.mp hi).1 (hne_B i hi)
          rw [show pv i = pB by simp [pv, (mem_filter.mp hi).2]] at hs
          simpa [min_self] using hs
        rw [show NB.card = sb from by rw [hcard_q 1]; simp] at hB_s
        have hC_s := hsc_add NC pC (sb * min pB pC + sc * pC) fun i hi => by
          have hs := hsum_j_non0 i (mem_filter.mp hi).1 (hne_C i hi)
          rw [show pv i = pC by simp [pv, (mem_filter.mp hi).2]] at hs
          simpa [min_self, min_comm pC pB] using hs
        rw [show NC.card = sc from by rw [hcard_q 2]; simp] at hC_s
        have hB : ∑ i ∈ NB, ∑ j ∈ N.erase i, g i j = (sb * (sb - 1)) * pB + sb * sc * min pB pC :=
          Nat.add_right_cancel (hB_s.trans (by have := hms sb pB; linarith))
        have hC : ∑ i ∈ NC, ∑ j ∈ N.erase i, g i j = (sc * (sc - 1)) * pC + sb * sc * min pB pC :=
          Nat.add_right_cancel (hC_s.trans (by have := hms sc pC; linarith))
        rw [hA0, hB, hC, hch2 sb, hch2 sc]; ring
      · have hB0 : ∑ i ∈ NB, ∑ j ∈ N.erase i, g i j = 0 := hz NB (by rw [hcard_q 1]; simp) _
        have hm0 : v0_idx ∈ NA := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [h0_tp]; decide⟩, h0_tp⟩
        have hA_s := hsc_add (NA.erase v0_idx) pA (pA + (sa - 1) * pA + sc * min pA pC) fun i hi => by
          have hs := hsum_j_non0 i (mem_filter.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
          rw [show pv i = pA by simp [pv, (mem_filter.mp (mem_erase.mp hi).2).2]] at hs
          simpa [min_self] using hs
        rw [Finset.card_erase_of_mem hm0, show NA.card = sa from by rw [hcard_q 0]; simp] at hA_s
        have hA : ∑ i ∈ NA, ∑ j ∈ N.erase i, g i j =
            ((sa - 1) * pA + sc * pC) + (sa - 1) * ((sa - 1) * pA + sc * min pA pC) := by
          have hA_eq : ∑ i ∈ NA.erase v0_idx, ∑ j ∈ N.erase i, g i j = (sa - 1) * ((sa - 1) * pA + sc * min pA pC) :=
            Nat.add_right_cancel (hA_s.trans (by ring : (sa - 1) * (pA + (sa - 1) * pA + sc * min pA pC) =
              (sa - 1) * ((sa - 1) * pA + sc * min pA pC) + (sa - 1) * pA))
          rw [← Finset.add_sum_erase NA _ hm0, hsum_j_0 (mem_filter.mp hm0).1, hA_eq]
          simp only [show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, add_zero]
        have hC_s := hsc_add NC pC (pC + (sa - 1) * min pA pC + sc * pC) fun i hi => by
          have hs := hsum_j_non0 i (mem_filter.mp hi).1 (hne_C i hi)
          rw [show pv i = pC by simp [pv, (mem_filter.mp hi).2]] at hs
          simpa [min_self, min_comm pC pA] using hs
        rw [show NC.card = sc from by rw [hcard_q 2]; simp] at hC_s
        have hC : ∑ i ∈ NC, ∑ j ∈ N.erase i, g i j = sc * pC + (sa - 1) * sc * min pA pC + (sc * (sc - 1)) * pC :=
          Nat.add_right_cancel (hC_s.trans (by have := hms sc pC; linarith))
        rw [hB0, hA, hC]; dsimp only [pair_out]
        calc ((sa - 1) * pA + sc * pC) + (sa - 1) * ((sa - 1) * pA + sc * min pA pC) + 0 +
              (sc * pC + (sa - 1) * sc * min pA pC + (sc * (sc - 1)) * pC)
            = ((sa - 1) * pA + (sa - 1) * ((sa - 1) * pA)) + 2 * sc * pC +
              (sc * (sc - 1)) * pC + 2 * (sa - 1) * sc * min pA pC := by ring
          _ = _ := by rw [hsa_add, hch2 (sa - 1), hch2 sc]; ring
      · have hC0 : ∑ i ∈ NC, ∑ j ∈ N.erase i, g i j = 0 := hz NC (by rw [hcard_q 2]; simp) _
        have hm0 : v0_idx ∈ NA := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [h0_tp]; decide⟩, h0_tp⟩
        have hA_s := hsc_add (NA.erase v0_idx) pA (pA + (sa - 1) * pA + sb * min pA pB) fun i hi => by
          have hs := hsum_j_non0 i (mem_filter.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
          rw [show pv i = pA by simp [pv, (mem_filter.mp (mem_erase.mp hi).2).2]] at hs
          simpa [min_self] using hs
        rw [Finset.card_erase_of_mem hm0, show NA.card = sa from by rw [hcard_q 0]; simp] at hA_s
        have hA : ∑ i ∈ NA, ∑ j ∈ N.erase i, g i j =
            ((sa - 1) * pA + sb * pB) + (sa - 1) * ((sa - 1) * pA + sb * min pA pB) := by
          have hA_eq : ∑ i ∈ NA.erase v0_idx, ∑ j ∈ N.erase i, g i j = (sa - 1) * ((sa - 1) * pA + sb * min pA pB) :=
            Nat.add_right_cancel (hA_s.trans (by ring : (sa - 1) * (pA + (sa - 1) * pA + sb * min pA pB) =
              (sa - 1) * ((sa - 1) * pA + sb * min pA pB) + (sa - 1) * pA))
          rw [← Finset.add_sum_erase NA _ hm0, hsum_j_0 (mem_filter.mp hm0).1, hA_eq]
          simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, add_zero]
        have hB_s := hsc_add NB pB (pB + (sa - 1) * min pA pB + sb * pB) fun i hi => by
          have hs := hsum_j_non0 i (mem_filter.mp hi).1 (hne_B i hi)
          rw [show pv i = pB by simp [pv, (mem_filter.mp hi).2]] at hs
          simpa [min_self, min_comm pB pA] using hs
        rw [show NB.card = sb from by rw [hcard_q 1]; simp] at hB_s
        have hB : ∑ i ∈ NB, ∑ j ∈ N.erase i, g i j = sb * pB + (sa - 1) * sb * min pA pB + (sb * (sb - 1)) * pB :=
          Nat.add_right_cancel (hB_s.trans (by have := hms sb pB; linarith))
        rw [hC0, hA, hB]; dsimp only [pair_out]
        calc ((sa - 1) * pA + sb * pB) + (sa - 1) * ((sa - 1) * pA + sb * min pA pB) +
              (sb * pB + (sa - 1) * sb * min pA pB + (sb * (sb - 1)) * pB) + 0
            = ((sa - 1) * pA + (sa - 1) * ((sa - 1) * pA)) + 2 * sb * pB +
              (sb * (sb - 1)) * pB + 2 * (sa - 1) * sb * min pA pB := by ring
          _ = _ := by rw [hsa_add, hch2 (sa - 1), hch2 sb]; ring
    exact hsplit.trans hpair_sym
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun p hp => ?_).trans (le_of_eq hpair_eval)
  rcases mem_offDiag.mp hp with ⟨hi, hj, hij⟩
  dsimp only
  by_cases hi0 : p.1 = v0_idx
  · rw [if_pos hi0]; simpa only [Finset.inter_comm] using hsingle p.2 p.1 hj (hi0 ▸ hij.symm) hij.symm
  · rw [if_neg hi0]; by_cases hj0 : p.2 = v0_idx
    · rw [if_pos hj0]; exact hsingle p.1 p.2 hi hi0 hij
    · rw [if_neg hj0]; exact le_min (hsingle p.1 p.2 hi hi0 hij)
        (by simpa only [Finset.inter_comm] using hsingle p.2 p.1 hj hj0 hij.symm)

/-- Single recursive step of the Cyclic tripartite Restricted-Domain DS bound. -/
lemma cyc_tri_ds_step {r_col m_col a b c sa sb sc ub ub0 ubA ubB ubC : ℕ}
    (hm : 1 ≤ m_col) (hr : 1 ≤ r_col) (ha : 1 ≤ a) (pt : Fin 3) (r : ℕ)
    (hpart_ok : match pt with | 0 => 2 ≤ a | 1 => 1 ≤ b | 2 => 1 ≤ c)
    (hsa_eq : sa = if pt = 0 then a - 1 else a)
    (hsb_eq : sb = if pt = 1 then b - 1 else b)
    (hsc_eq : sc = if pt = 2 then c - 1 else c)
    (hsa_pos : 1 ≤ sa)
    (hsub0 : (Idist0 (r := r_col) (m := m_col) (graphTripartite sa sb sc) ⟨0, by omega⟩).card ≤ ub0)
    (hsubA : r ≠ 0 → pt ≠ 0 → ∀ (ha2 : 2 ≤ sa), (Idist0 (r := r_col) (m := m_col) (graphTripartite (sa - 1) sb sc) ⟨0, by omega⟩).card ≤ ubA)
    (hsubB : r ≠ 0 → pt ≠ 1 → ∀ (_hb1 : 1 ≤ sb), (Idist0 (r := r_col) (m := m_col) (graphTripartite sa (sb - 1) sc) ⟨0, by omega⟩).card ≤ ubB)
    (hsubC : r ≠ 0 → pt ≠ 2 → ∀ (_hc1 : 1 ≤ sc), (Idist0 (r := r_col) (m := m_col) (graphTripartite sa sb (sc - 1)) ⟨0, by omega⟩).card ≤ ubC)
    (hcheck :
      let Nmod := 2 * r_col * m_col + 1
      let v0 := sa + sb + sc
      let f0 := sa * sb + sb * sc + sc * sa
      let f0_s := 2 * f0 + 1
      let k := match pt with | 0 => sb + sc | 1 => sa + sc | 2 => sa + sb
      let pA := cyc_pair_cost Nmod f0 (sb + sc) * ubA
      let pB := cyc_pair_cost Nmod f0 (sa + sc) * ubB
      let pC := cyc_pair_cost Nmod f0 (sa + sb) * ubC
      let pair_out := match pt with
        | 0 => sb.choose 2 * pB + sc.choose 2 * pC + sb * sc * min pB pC
        | 1 => (sa - 1) * pA + sc * pC + (sa - 1).choose 2 * pA + sc.choose 2 * pC + (sa - 1) * sc * min pA pC
        | 2 => (sa - 1) * pA + sb * pB + (sa - 1).choose 2 * pA + sb.choose 2 * pB + (sa - 1) * sb * min pA pB
      if r = 0 then (if k = 0 then Nmod - v0 else Nmod - f0_s) * ub0 ≤ ub
      else
        let den := r * (r + 1)
        let lhs := den * (Nmod - v0) + 2 * r * k * v0
        let rhs := 2 * r * k * f0_s
        rhs ≤ lhs ∧ (lhs - rhs) * ub0 + 2 * pair_out ≤ den * ub) :
    (Idist0 (r := r_col) (m := m_col) (graphTripartite a b c) ⟨0, by omega⟩).card ≤ ub := by
  classical
  let Nmod := 2 * r_col * m_col + 1
  have : NeZero Nmod := ⟨by omega⟩
  let v0 := sa + sb + sc
  let f0 := sa * sb + sb * sc + sc * sa
  let f0_s := 2 * f0 + 1
  let H₀ := graphTripartite sa sb sc
  have hE0 : H₀.edgeFinset.card = f0 := card_edges_tripartite' sa sb sc
  let N : Finset (Fin v0) := Finset.univ.filter (fun i => triPart sa sb sc i ≠ pt)
  let I0 := Idist0 (r := r_col) (m := m_col) H₀ ⟨0, by omega⟩
  have hmap_card := cyc_tri_card_le_sum_avoid (r := r_col) (m := m_col) ha pt hpart_ok hsa_eq hsb_eq hsc_eq hsa_pos
  have hcard_N := cyc_tri_card_N (sa := sa) (sb := sb) (sc := sc) pt
  by_cases hr0 : r = 0
  · subst hr0; dsimp only at hcheck; rw [if_pos rfl] at hcheck
    refine hmap_card.trans (le_trans ?_ hcheck)
    by_cases hkn : (match pt with | 0 => sb + sc | 1 => sa + sc | 2 => sa + sb) = 0
    · rw [if_pos hkn]
      calc ∑ f₀ ∈ I0, ((Finset.univ \ Finset.univ.image f₀).filter _).card
          ≤ ∑ f₀ ∈ I0, (Finset.univ \ Finset.univ.image f₀).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)
        _ = ∑ _f₀ ∈ I0, (Nmod - v0) := Finset.sum_congr rfl fun f₀ hf₀ => by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
                  Finset.card_image_of_injective _ (mem_filter.mp hf₀).2.2.1, Finset.card_univ, Fintype.card_fin]
        _ = (Nmod - v0) * I0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ hsub0
    · rw [if_neg hkn]
      rcases Finset.card_pos.mp (by rw [hcard_N]; omega : 0 < N.card) with ⟨i0, hi0⟩
      calc ∑ f₀ ∈ I0, ((Finset.univ \ Finset.univ.image f₀).filter
              (fun x => ∀ i ∈ N, x ∉ cyclicForbSet H₀ f₀ i)).card
          ≤ ∑ f₀ ∈ I0, (Finset.univ \ cyclicForbSet H₀ f₀ i0).card :=
              Finset.sum_le_sum fun f₀ _ => Finset.card_le_card fun x hx =>
                mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hx).2 i0 hi0⟩
        _ = ∑ _f₀ ∈ I0, (Nmod - f0_s) := Finset.sum_congr rfl fun f₀ hf₀ => by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
                  card_cyclicForbSet_eq H₀ (mem_filter.mp hf₀).2.2 i0, hE0]
        _ = (Nmod - f0_s) * I0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ hsub0
  · dsimp only at hcheck; rw [if_neg hr0] at hcheck
    rcases hcheck with ⟨hlin_ok, hds_ok⟩
    let k := match pt with | 0 => sb + sc | 1 => sa + sc | 2 => sa + sb
    have hpair_total := cyc_tri_pair_total_le (ubA := ubA) (ubB := ubB) (ubC := ubC) hm hr hsa_pos pt
      (hsubA hr0) (hsubB hr0) (hsubC hr0)
    have hV0_total : ∑ f ∈ I0, ∑ i ∈ N, (cyclicForbSet H₀ f i ∩ Finset.univ.image f).card ≤ k * v0 * I0.card + 0 := by
      rw [add_zero]
      calc _ ≤ ∑ _f ∈ I0, ∑ _i ∈ N, v0 := Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun i _ =>
              (Finset.card_le_card Finset.inter_subset_right).trans
                (Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin]))
        _ = k * v0 * I0.card := by rw [Finset.sum_const, smul_eq_mul, Finset.sum_const, smul_eq_mul, hcard_N]; dsimp only [k]; ring
    have hden_pos : 0 < r * (r + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hr0) (Nat.succ_pos r)
    have hds_comb := sum_card_avoid_restricted_ds I0 (fun f => Finset.univ.image f) N (cyclicForbSet H₀)
      r (Nmod - v0) N.card f0_s
      (fun f hf => by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
            Finset.card_image_of_injective _ (mem_filter.mp hf).2.2.1, Finset.card_univ, Fintype.card_fin])
      rfl
      (fun f hf i _ => by rw [card_cyclicForbSet_eq H₀ (mem_filter.mp hf).2.2 i, hE0])
    rw [show N.card = k from hcard_N] at hds_comb
    have hsum_le : r * (r + 1) * (∑ f₀ ∈ I0, ((Finset.univ \ Finset.univ.image f₀).filter
          (fun x => ∀ i ∈ N, x ∉ cyclicForbSet H₀ f₀ i)).card) ≤ r * (r + 1) * ub := by
      dsimp only at hpair_total
      let pair_out := match pt with
        | 0 => sb.choose 2 * (cyc_pair_cost Nmod f0 (sa + sc) * ubB) +
            sc.choose 2 * (cyc_pair_cost Nmod f0 (sa + sb) * ubC) +
            sb * sc * min (cyc_pair_cost Nmod f0 (sa + sc) * ubB) (cyc_pair_cost Nmod f0 (sa + sb) * ubC)
        | 1 => (sa - 1) * (cyc_pair_cost Nmod f0 (sb + sc) * ubA) +
            sc * (cyc_pair_cost Nmod f0 (sa + sb) * ubC) +
            (sa - 1).choose 2 * (cyc_pair_cost Nmod f0 (sb + sc) * ubA) +
            sc.choose 2 * (cyc_pair_cost Nmod f0 (sa + sb) * ubC) +
            (sa - 1) * sc * min (cyc_pair_cost Nmod f0 (sb + sc) * ubA) (cyc_pair_cost Nmod f0 (sa + sb) * ubC)
        | 2 => (sa - 1) * (cyc_pair_cost Nmod f0 (sb + sc) * ubA) +
            sb * (cyc_pair_cost Nmod f0 (sa + sc) * ubB) +
            (sa - 1).choose 2 * (cyc_pair_cost Nmod f0 (sb + sc) * ubA) +
            sb.choose 2 * (cyc_pair_cost Nmod f0 (sa + sc) * ubB) +
            (sa - 1) * sb * min (cyc_pair_cost Nmod f0 (sb + sc) * ubA) (cyc_pair_cost Nmod f0 (sa + sc) * ubB)
      set X := ∑ f₀ ∈ I0, ((Finset.univ \ Finset.univ.image f₀).filter
          (fun x => ∀ i ∈ N, x ∉ cyclicForbSet H₀ f₀ i)).card
      set S_in := ∑ f ∈ I0, ∑ i ∈ N, (cyclicForbSet H₀ f i ∩ Finset.univ.image f).card
      set P := ∑ f ∈ I0, ∑ p ∈ N.offDiag, ((cyclicForbSet H₀ f p.1 ∩ cyclicForbSet H₀ f p.2) \ Finset.univ.image f).card
      have hds_comb' : r * (r + 1) * X + 2 * r * (k * f0_s * I0.card) ≤
          r * (r + 1) * (Nmod - v0) * I0.card + 2 * r * S_in + P := by
        refine le_trans (le_of_eq ?_) hds_comb
        congr 2
        refine Finset.sum_congr rfl fun _ _ => congrArg Finset.card ?_
        ext x; simp only [mem_filter]
      have hlin_ok' : 2 * r * k * f0_s ≤ r * (r + 1) * (Nmod - v0) + 2 * r * k * v0 := by
        simpa [Nmod, v0, f0, f0_s, k, mul_assoc] using hlin_ok
      have hds_ok' : (r * (r + 1) * (Nmod - v0) + 2 * r * k * v0 - 2 * r * k * f0_s) * ub0 + 2 * pair_out ≤
          r * (r + 1) * ub := by
        simpa [Nmod, v0, f0, f0_s, k, pair_out, mul_assoc] using hds_ok
      have hpair_total' : P ≤ 2 * pair_out := hpair_total
      have hpart_forb : (∑ f ∈ I0, ∑ i ∈ N, (cyclicForbSet H₀ f i ∩ (Finset.univ \ Finset.univ.image f)).card) + S_in =
          k * f0_s * I0.card := by
        rw [← Finset.sum_add_distrib]
        calc _ = ∑ f ∈ I0, ∑ i ∈ N, ((cyclicForbSet H₀ f i ∩ (Finset.univ \ Finset.univ.image f)).card +
                (cyclicForbSet H₀ f i ∩ Finset.univ.image f).card) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib.symm
          _ = ∑ _f ∈ I0, ∑ _i ∈ N, f0_s := Finset.sum_congr rfl fun f hf =>
                Finset.sum_congr rfl fun i _ => by
                  rw [card_inter_compl_add_card_inter, card_cyclicForbSet_eq H₀ (mem_filter.mp hf).2.2 i, hE0]
          _ = k * f0_s * I0.card := by
                rw [Finset.sum_const, smul_eq_mul, Finset.sum_const, smul_eq_mul, show N.card = k from hcard_N]; ring
      have hds_out : r * (r + 1) * X + 2 * r * (∑ f ∈ I0, ∑ i ∈ N, (cyclicForbSet H₀ f i ∩ (Finset.univ \ Finset.univ.image f)).card) ≤
          r * (r + 1) * (Nmod - v0) * I0.card + P := by
        have hm' : 2 * r * (k * f0_s * I0.card) =
            2 * r * (∑ f ∈ I0, ∑ i ∈ N, (cyclicForbSet H₀ f i ∩ (Finset.univ \ Finset.univ.image f)).card) + 2 * r * S_in := by
          rw [← hpart_forb, mul_add]
        omega
      exact (ds_lin_cancel hlin_ok' hds_out hpart_forb (by simpa only [add_zero] using hV0_total) hpair_total').trans
        ((Nat.add_le_add_right (Nat.mul_le_mul_left _ hsub0) _).trans hds_ok')
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_left _ hmap_card).trans hsum_le) hden_pos

/-- Pure-`ℕ` boolean verifier for a single Cyclic tripartite DS certificate row. -/
def checkCycTriRow (Nmod : ℕ) (rows : List (ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ))
    (t : ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ) : Bool :=
  let (a, b, c, ub, pt, r) := t
  if a == 1 && b == 0 && c == 0 then decide (1 ≤ ub)
  else
    let partOk := match pt with | 0 => decide (2 ≤ a) | 1 => decide (1 ≤ b) | 2 => decide (1 ≤ c)
    let sa := if pt = 0 then a - 1 else a
    let sb := if pt = 1 then b - 1 else b
    let sc := if pt = 2 then c - 1 else c
    let v0 := sa + sb + sc
    let f0 := sa * sb + sb * sc + sc * sa
    let f0_s := 2 * f0 + 1
    let k := match pt with | 0 => sb + sc | 1 => sa + sc | 2 => sa + sb
    match lookupTriRow rows sa sb sc with
    | none => false
    | some ub0 =>
      if !partOk || !decide (1 ≤ a) then false
      else if r = 0 then
        decide ((if k = 0 then Nmod - v0 else Nmod - f0_s) * ub0 ≤ ub)
      else
        let ubA? := if pt ≠ 0 && 2 ≤ sa then lookupTriRow rows (sa - 1) sb sc else some 0
        let ubB? := if pt ≠ 1 && 1 ≤ sb then lookupTriRow rows sa (sb - 1) sc else some 0
        let ubC? := if pt ≠ 2 && 1 ≤ sc then lookupTriRow rows sa sb (sc - 1) else some 0
        match ubA?, ubB?, ubC? with
        | some ubA, some ubB, some ubC =>
          let fsrA := 2 * (f0 - (sb + sc)) + 1
          let fsrB := 2 * (f0 - (sa + sc)) + 1
          let fsrC := 2 * (f0 - (sa + sb)) + 1
          let g3 := Nat.gcd 3 Nmod
          let pcA := fsrA * (fsrA - 1) + (sb + sc) * Nmod + 2 * (sb + sc) * fsrA + (1 + g3) * (sb + sc) * (sb + sc)
          let pcB := fsrB * (fsrB - 1) + (sa + sc) * Nmod + 2 * (sa + sc) * fsrB + (1 + g3) * (sa + sc) * (sa + sc)
          let pcC := fsrC * (fsrC - 1) + (sa + sb) * Nmod + 2 * (sa + sb) * fsrC + (1 + g3) * (sa + sb) * (sa + sb)
          let pA := pcA * ubA; let pB := pcB * ubB; let pC := pcC * ubC
          let pair_out := match pt with
            | 0 => sb.choose 2 * pB + sc.choose 2 * pC + sb * sc * min pB pC
            | 1 => (sa - 1) * pA + sc * pC + (sa - 1).choose 2 * pA + sc.choose 2 * pC + (sa - 1) * sc * min pA pC
            | 2 => (sa - 1) * pA + sb * pB + (sa - 1).choose 2 * pA + sb.choose 2 * pB + (sa - 1) * sb * min pA pB
          let den := r * (r + 1)
          let lhs := den * (Nmod - v0) + 2 * r * k * v0
          let rhs := 2 * r * k * f0_s
          decide (rhs ≤ lhs ∧ (lhs - rhs) * ub0 + 2 * pair_out ≤ den * ub)
        | _, _, _ => false

def checkCycTriCert (Nmod : ℕ) (rows : List (ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ)) : Bool :=
  rows.all (fun t => checkCycTriRow Nmod rows t)

private lemma mem_of_lookupTriRow' {rows : List (ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ)} {a b c ub : ℕ}
    (h : lookupTriRow rows a b c = some ub) : ∃ pt r, (a, b, c, ub, pt, r) ∈ rows := by
  unfold lookupTriRow at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨a', b', c', ub', pt, r⟩, hfind, hmap⟩
  have hmem := List.mem_of_find?_eq_some hfind
  have hp := List.find?_some hfind
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  dsimp only at hmap; subst hmap
  rcases hp with ⟨⟨ha, hb⟩, hc⟩
  exact ⟨pt, r, ha ▸ hb ▸ hc ▸ hmem⟩

private lemma card_Idist0_base {r m : ℕ} :
    (Idist0 (r := r) (m := m) (graphTripartite 1 0 0) ⟨0, by decide⟩).card ≤ 1 := by
  classical
  have hsub : Idist0 (r := r) (m := m) (graphTripartite 1 0 0) ⟨0, by decide⟩ ⊆ {fun _ => 0} := by
    intro f hf; rw [mem_singleton]; funext u
    have hu : u = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp u.isLt)
    rw [hu]; exact (mem_filter.mp hf).2.1
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

theorem cyc_tri_cert_sound {r_col m_col : ℕ} (hm : 1 ≤ m_col) (hr : 1 ≤ r_col)
    (rows : List (ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ))
    (hcert : checkCycTriCert (2 * r_col * m_col + 1) rows = true) :
    ∀ n a b c ub pt r, a + b + c = n → ∀ (ha : 1 ≤ a),
      (a, b, c, ub, pt, r) ∈ rows →
      (Idist0 (r := r_col) (m := m_col) (graphTripartite a b c) ⟨0, by omega⟩).card ≤ ub := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b c ub pt r hsum ha hmem
    have hrow := List.all_eq_true.mp hcert (a, b, c, ub, pt, r) hmem
    unfold checkCycTriRow at hrow; dsimp only at hrow
    by_cases hbase : (a == 1 && b == 0 && c == 0) = true
    · rw [if_pos hbase, decide_eq_true_eq] at hrow
      simp only [Bool.and_eq_true, beq_iff_eq] at hbase
      rcases hbase with ⟨⟨rfl, rfl⟩, rfl⟩
      exact card_Idist0_base.trans hrow
    · rw [if_neg hbase] at hrow
      let sa := if pt = 0 then a - 1 else a
      let sb := if pt = 1 then b - 1 else b
      let sc := if pt = 2 then c - 1 else c
      cases hlu0 : lookupTriRow rows sa sb sc with
      | none => rw [hlu0] at hrow; simp at hrow
      | some ub0 =>
        rw [hlu0] at hrow; dsimp only at hrow
        rcases bool_if_false_eq_true' hrow with ⟨hok, hrow⟩
        have hpart_ok : match (generalizing := false) pt with | 0 => 2 ≤ a | 1 => 1 ≤ b | 2 => 1 ≤ c := by
          rcases fin3_cases pt with rfl | rfl | rfl <;>
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hok ⊢ <;>
            exact hok.1
        have hsa_pos : 1 ≤ sa := by rcases fin3_cases pt with rfl | rfl | rfl <;> (dsimp only [sa]; simp at hpart_ok ⊢; omega)
        have hsub_lt : sa + sb + sc < n := by rcases fin3_cases pt with rfl | rfl | rfl <;> (dsimp only [sa, sb, sc]; simp at hpart_ok ⊢; omega)
        rcases mem_of_lookupTriRow' hlu0 with ⟨pt0, r0, hmem0⟩
        have hub0 := ih (sa + sb + sc) hsub_lt sa sb sc ub0 pt0 r0 rfl hsa_pos hmem0
        by_cases hr0 : r = 0
        · subst hr0; simp only [↓reduceIte, decide_eq_true_eq] at hrow
          refine cyc_tri_ds_step (sa := sa) (sb := sb) (sc := sc) (ubA := 0) (ubB := 0) (ubC := 0)
            hm hr ha pt 0 hpart_ok rfl rfl rfl hsa_pos hub0
            (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h) ?_
          simpa only [↓reduceIte] using hrow
        · rw [if_neg hr0] at hrow
          have hA_some : ∃ u, (if pt ≠ 0 && 2 ≤ sa then lookupTriRow rows (sa - 1) sb sc else some 0) = some u := by
            cases h : (if pt ≠ 0 && 2 ≤ sa then lookupTriRow rows (sa - 1) sb sc else some 0) with
            | none => rw [h] at hrow; simp at hrow
            | some u => exact ⟨u, rfl⟩
          rcases hA_some with ⟨uA, hA⟩; rw [hA] at hrow
          have hB_some : ∃ u, (if pt ≠ 1 && 1 ≤ sb then lookupTriRow rows sa (sb - 1) sc else some 0) = some u := by
            cases h : (if pt ≠ 1 && 1 ≤ sb then lookupTriRow rows sa (sb - 1) sc else some 0) with
            | none => rw [h] at hrow; simp at hrow
            | some u => exact ⟨u, rfl⟩
          rcases hB_some with ⟨uB, hB⟩; rw [hB] at hrow
          have hC_some : ∃ u, (if pt ≠ 2 && 1 ≤ sc then lookupTriRow rows sa sb (sc - 1) else some 0) = some u := by
            cases h : (if pt ≠ 2 && 1 ≤ sc then lookupTriRow rows sa sb (sc - 1) else some 0) with
            | none => rw [h] at hrow; simp at hrow
            | some u => exact ⟨u, rfl⟩
          rcases hC_some with ⟨uC, hC⟩; rw [hC] at hrow
          rw [decide_eq_true_eq] at hrow
          refine cyc_tri_ds_step (sa := sa) (sb := sb) (sc := sc) (ubA := uA) (ubB := uB) (ubC := uC)
            hm hr ha pt r hpart_ok rfl rfl rfl hsa_pos hub0 ?_ ?_ ?_ ?_
          · intro _ hpt0 hsa2
            rw [if_pos (by simp [hpt0, hsa2])] at hA
            rcases mem_of_lookupTriRow' hA with ⟨ptA, rA, hmemA⟩
            exact ih (sa - 1 + sb + sc) (by omega) (sa - 1) sb sc uA ptA rA rfl (by omega) hmemA
          · intro _ hpt1 hsb1
            rw [if_pos (by simp [hpt1, hsb1])] at hB
            rcases mem_of_lookupTriRow' hB with ⟨ptB, rB, hmemB⟩
            exact ih (sa + (sb - 1) + sc) (by omega) sa (sb - 1) sc uB ptB rB rfl hsa_pos hmemB
          · intro _ hpt2 hsc1
            rw [if_pos (by simp [hpt2, hsc1])] at hC
            rcases mem_of_lookupTriRow' hC with ⟨ptC, rC, hmemC⟩
            exact ih (sa + sb + (sc - 1)) (by omega) sa sb (sc - 1) uC ptC rC rfl hsa_pos hmemC
          · dsimp only at hrow ⊢; rw [if_neg hr0]; exact hrow

private def castBalancedOrder' {n₁ n₂ m t : ℕ} (h : n₁ = n₂)
    (c : BalancedColoring n₁ m t) : BalancedColoring n₂ m t := h ▸ c

private lemma hasRainbow_castBalancedOrder' {v n₁ n₂ m t : ℕ} (h : n₁ = n₂)
    (c : BalancedColoring n₁ m t) (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] :
    HasRainbow (castBalancedOrder' h c) H ↔ HasRainbow c H := by
  subst h; rfl

theorem not_hasBalancedRainbowProperty_Kabc_of_cycTriCert {a b c r ub : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hr : 1 ≤ r)
    (m : ℕ) (hm_eq : m = a * b + b * c + c * a)
    (rows : List (ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ)) (pt : Fin 3) (rs : ℕ)
    (hcert : checkCycTriCert (2 * r * m + 1) rows = true)
    (hmem : (a, b, c, ub, pt, rs) ∈ rows)
    (hnum : ub * choose3mDen m * r ^ m <
      2 * (a.factorial * b.factorial * c.factorial) * choose3mNum m)
    (hr3 : r = 3) :
    ¬ HasBalancedRainbowProperty (graphTripartite a b c) := by
  subst hr3; subst hm_eq
  let m := a * b + b * c + c * a
  have hm : 1 ≤ m := by dsimp [m]; nlinarith
  have hE : (graphTripartite a b c).edgeFinset.card = m := card_edges_tripartite' a b c
  have hId := cyc_tri_cert_sound hm hr rows hcert (a + b + c) a b c ub pt rs rfl (by omega) hmem
  let AutSet : Finset (Equiv.Perm (Fin (a + b + c))) :=
    Finset.univ.filter (fun σ => ∀ u, triPart a b c (σ u) = triPart a b c u)
  have hAut : ∀ σ ∈ AutSet, ∀ u v, (graphTripartite a b c).Adj (σ u) (σ v) ↔ (graphTripartite a b c).Adj u v := by
    intro σ hσ u v; change triPart a b c (σ u) ≠ triPart a b c (σ v) ↔ triPart a b c u ≠ triPart a b c v
    rw [(mem_filter.mp hσ).2 u, (mem_filter.mp hσ).2 v]
  have hAut_card : a.factorial * b.factorial * c.factorial ≤ AutSet.card := by
    have hA_c : (Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = 0)).card = a := card_triPart_eq' 0
    have hB_c : (Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = 1)).card = b := card_triPart_eq' 1
    have hC_c : (Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = 2)).card = c := card_triPart_eq' 2
    let PA := Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = 0)
    let PB := Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = 1)
    let PC := Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = 2)
    let mkσ (p : (PA ≃ PA) × (PB ≃ PB) × (PC ≃ PC)) : Equiv.Perm (Fin (a + b + c)) :=
      { toFun := fun u =>
          if h0 : triPart a b c u = 0 then (p.1 ⟨u, mem_filter.mpr ⟨mem_univ _, h0⟩⟩).val
          else if h1 : triPart a b c u = 1 then (p.2.1 ⟨u, mem_filter.mpr ⟨mem_univ _, h1⟩⟩).val
          else (p.2.2 ⟨u, mem_filter.mpr ⟨mem_univ _, by rcases fin3_cases (triPart a b c u) with h | h | h <;> first | contradiction | exact h⟩⟩).val
        invFun := fun u =>
          if h0 : triPart a b c u = 0 then (p.1.symm ⟨u, mem_filter.mpr ⟨mem_univ _, h0⟩⟩).val
          else if h1 : triPart a b c u = 1 then (p.2.1.symm ⟨u, mem_filter.mpr ⟨mem_univ _, h1⟩⟩).val
          else (p.2.2.symm ⟨u, mem_filter.mpr ⟨mem_univ _, by rcases fin3_cases (triPart a b c u) with h | h | h <;> first | contradiction | exact h⟩⟩).val
        left_inv := fun u => by
          rcases fin3_cases (triPart a b c u) with h | h | h
          · simp [h, (mem_filter.mp (p.1 ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩⟩).property).2]
          · simp [h, (mem_filter.mp (p.2.1 ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩⟩).property).2]
          · simp [h, (mem_filter.mp (p.2.2 ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩⟩).property).2]
        right_inv := fun u => by
          rcases fin3_cases (triPart a b c u) with h | h | h
          · simp [h, (mem_filter.mp (p.1.symm ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩⟩).property).2]
          · simp [h, (mem_filter.mp (p.2.1.symm ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩⟩).property).2]
          · simp [h, (mem_filter.mp (p.2.2.symm ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩⟩).property).2] }
    have hcard : Fintype.card ((PA ≃ PA) × (PB ≃ PB) × (PC ≃ PC)) = a.factorial * b.factorial * c.factorial := by
      rw [Fintype.card_prod, Fintype.card_prod,
          show Fintype.card (PA ≃ PA) = Fintype.card (Equiv.Perm PA) from rfl,
          show Fintype.card (PB ≃ PB) = Fintype.card (Equiv.Perm PB) from rfl,
          show Fintype.card (PC ≃ PC) = Fintype.card (Equiv.Perm PC) from rfl,
          Fintype.card_perm, Fintype.card_perm, Fintype.card_perm,
          Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, hA_c, hB_c, hC_c]
      ring
    rw [← hcard, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn mkσ ?_ ?_
    · intro p _; refine Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun u => ?_⟩)
      rcases fin3_cases (triPart a b c u) with h | h | h
      · simp [mkσ, h, (mem_filter.mp (p.1 ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩⟩).property).2]
      · simp [mkσ, h, (mem_filter.mp (p.2.1 ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩⟩).property).2]
      · simp [mkσ, h, (mem_filter.mp (p.2.2 ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩⟩).property).2]
    · intro p₁ _ p₂ _ heq
      have hf : ∀ u, mkσ p₁ u = mkσ p₂ u := fun u => congrArg (fun σ => σ u) heq
      refine Prod.ext (Equiv.ext fun x => Subtype.ext ?_) (Prod.ext (Equiv.ext fun x => Subtype.ext ?_) (Equiv.ext fun x => Subtype.ext ?_))
      · have := hf x.val; have hx := (mem_filter.mp x.property).2; simpa [mkσ, hx] using this
      · have := hf x.val; have hx := (mem_filter.mp x.property).2; simpa [mkσ, hx] using this
      · have := hf x.val; have hx := (mem_filter.mp x.property).2; simpa [mkσ, hx] using this
  have hΔ : ∃ v : Fin (a + b + c), 2 ≤ ((graphTripartite a b c).neighborFinset v).card :=
    ⟨⟨0, by omega⟩, by
      change 2 ≤ (graphTripartite a b c).degree ⟨0, by omega⟩
      rw [degree_tripartite' ⟨0, by omega⟩, show triPart a b c ⟨0, by omega⟩ = 0 by dsimp [triPart]; rw [if_pos (by omega)]]
      change 2 ≤ b + c; omega⟩
  have hbound : (Idist0 (r := 3) (m := m) (graphTripartite a b c) ⟨0, by omega⟩).card * m.choose m * 3 ^ m <
      2 * AutSet.card * (3 * m).choose m := by
    rw [Nat.choose_self, mul_one]
    have hl : (Idist0 (r := 3) (m := m) (graphTripartite a b c) ⟨0, by omega⟩).card * 3 ^ m ≤ ub * 3 ^ m :=
      Nat.mul_le_mul_right _ hId
    have hr' : 2 * (a.factorial * b.factorial * c.factorial) * (3 * m).choose m ≤ 2 * AutSet.card * (3 * m).choose m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hAut_card)
    have hlt := lt_choose3m_of_exact' (by rw [show ub * 3 ^ m * choose3mDen m = ub * choose3mDen m * 3 ^ m by ring]; exact hnum)
    exact lt_of_le_of_lt hl (lt_of_lt_of_le hlt hr')
  rcases exists_rainbow_free_cyclic_sub_of_bound hm (by decide : 1 ≤ 3) hm (le_refl m)
      (graphTripartite a b c) ⟨0, by omega⟩ hE hΔ AutSet hAut hbound with ⟨c0, hc0⟩
  have hn_eq : 2 * 3 * m + 1 = (graphTripartite a b c).edgeFinset.card * 6 + 1 := by rw [hE]; ring
  rcases castBalancedColoring' hn_eq hE.symm (by decide : 2 * 3 = 6) c0 with ⟨c0', hc0'⟩
  exact not_hasBalancedRainbowProperty_of_base (graphTripartite a b c)
    (isTwoPercolating_graphTripartite ha hb hc) (by rw [hE]; exact hm) (by decide : 1 ≤ 6)
    c0' (fun hr => hc0 ((hc0' (graphTripartite a b c)).mp hr))

def cycTriCert_5_6_8 : List (ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ) := [
  (1,0,0,1,0,0),
  (1,0,1,708,2,0),
  (1,1,0,708,1,0),
  (1,0,2,499848,2,0),
  (1,1,1,499848,1,0),
  (1,2,0,499848,1,0),
  (1,1,2,349916256,2,1),
  (1,2,1,349916256,1,1),
  (2,0,2,351405180,0,1),
  (2,2,0,351405180,0,1),
  (1,1,3,242889299256,2,1),
  (1,2,2,241586036928,1,1),
  (1,3,1,242889299256,1,1),
  (2,0,3,244959377268,2,1),
  (2,1,2,242284824432,0,1),
  (2,2,1,242284824432,0,1),
  (2,3,0,244959377268,1,1),
  (1,2,3,163815939558432,2,1),
  (1,3,2,163815939558432,1,1),
  (2,1,3,164775283155072,2,1),
  (2,2,2,163353374005824,0,1),
  (2,3,1,164775283155072,1,1),
  (3,0,3,168189543180600,0,1),
  (1,3,3,107674452981734112,1,1),
  (2,1,4,110111619282481848,2,1),
  (2,2,3,107180337554960832,2,1),
  (2,3,2,107180337554960832,1,1),
  (2,4,1,110111619282481848,1,1),
  (3,0,4,113426131747480116,2,1),
  (3,1,3,109315313251234668,0,1),
  (1,3,4,68747861184624278208,2,1),
  (2,2,4,68367382531700182848,2,1),
  (2,3,3,67740181473468046464,1,1),
  (2,4,2,68367382531700182848,1,1),
  (3,1,4,70474259212882100136,2,1),
  (3,2,3,68100185868410001024,0,1),
  (3,3,2,68100185868410001024,0,1),
  (1,4,4,41892840574445818073088,1,1),
  (2,3,4,41258494308736550194560,2,1),
  (3,2,4,41611000198048842223728,0,2),
  (3,3,3,40671568113421873587264,0,2),
  (3,4,2,41611000198048842223728,0,2),
  (4,1,4,43859901986457011383728,0,1),
  (1,4,5,24704865858186318326175360,2,1),
  (2,4,4,23748350324913595412082240,1,2),
  (3,3,4,23245392706356486977236224,2,2),
  (3,4,3,23245392706356486977236224,1,2),
  (4,2,4,24097124542055354380767672,0,2),
  (1,5,5,13774868600556256772748543360,1,2),
  (2,4,5,13060827374838454234227963840,2,2),
  (3,4,4,12438680355111386103433402752,1,2),
  (4,2,5,13360626307154536238128160520,2,2),
  (4,3,4,12493163787148627916628269520,0,2),
  (4,4,3,12493163787148627916628269520,0,2),
  (2,5,5,6738824858376685091156147466240,1,2),
  (3,4,5,6384214226279346223994849536256,2,2),
  (4,3,5,6448950477560116892229743422368,2,2),
  (4,4,4,6299333770960278895619312536320,0,2),
  (2,5,6,3372523138670003647178472803105600,2,2),
  (3,5,5,3114369944125292350814773098075360,1,3),
  (4,4,5,3038883049433016648139572692331264,2,3),
  (4,5,4,3038883049433016648139572692331264,1,3),
  (5,3,5,3170153382729647422095561083152680,0,3),
  (3,5,6,1458720784398173394497651378418205440,2,3),
  (4,5,5,1393945310734280335817997691111786112,1,3),
  (5,4,5,1402705429668292691726464541137265568,0,3),
  (3,6,6,657412679387900416014687380841305687424,1,4),
  (4,5,6,620501773653405654387252518840224950554,2,4),
  (5,4,6,627610252261298430705234063827451185991,2,4),
  (5,5,5,606786302585432227435449437275589225728,0,4),
  (4,6,6,266712029716083251616129105774164927404652,1,5),
  (5,5,6,259085226175909047590565566199457054804779,2,5),
  (4,6,7,111761982773735125540711072314886363103148490,2,5),
  (5,5,7,108201017347488678733653009821436912310002178,2,5),
  (5,6,6,106859459017522513639174940695062270402325155,1,6),
  (5,6,7,43237752112242231891698972462388977797845924114,2,6),
  (5,6,8,17269677566588190129128523499519116491146072454555,2,7)
]

def cycTriCert_4_7_8 : List (ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ) := [
  (1,0,0,1,0,0),
  (1,0,1,696,2,0),
  (1,1,0,696,1,0),
  (1,0,2,483024,2,0),
  (1,1,1,483024,1,0),
  (1,2,0,483024,1,0),
  (1,1,2,332342784,2,1),
  (1,2,1,332342784,1,1),
  (2,0,2,333781416,0,1),
  (2,2,0,333781416,0,1),
  (1,1,3,226703599152,2,1),
  (1,2,2,225467384832,1,1),
  (2,0,3,228669227736,2,1),
  (2,1,2,226131059808,0,1),
  (2,2,1,226131059808,0,1),
  (1,2,3,150184814234112,2,1),
  (2,1,3,151080034729536,2,1),
  (2,2,2,149757415400448,0,1),
  (2,3,1,151080034729536,1,1),
  (1,3,3,96924152367078912,1,1),
  (2,1,4,99152828802590352,2,1),
  (2,2,3,96476232151991808,2,1),
  (2,3,2,96476232151991808,1,1),
  (1,3,4,60735838693815272448,2,1),
  (2,2,4,60399002037574377216,2,1),
  (2,3,3,59845178433988712448,1,1),
  (3,2,3,60169895334673215552,0,1),
  (3,3,2,60169895334673215552,0,1),
  (1,4,4,36307965474133170388992,1,1),
  (2,3,4,35763021307795870061568,2,1),
  (3,2,4,36051507582559092776736,0,2),
  (3,3,3,35228800652359561569792,0,2),
  (1,4,5,21002273949551578931091456,2,1),
  (2,4,4,20170979575483608309144576,1,2),
  (3,3,4,19729431010715471773701120,2,2),
  (3,4,3,19729431010715471773701120,1,2),
  (1,5,5,11469795988372561393018914816,1,2),
  (2,4,5,10866265022801097865737495552,2,2),
  (3,4,4,10343239223794979556945530880,1,2),
  (4,3,4,10389260818008560739974839776,0,2),
  (1,5,6,5995944334779364570077789843456,2,2),
  (2,5,5,5493355768214103847917324693504,1,2),
  (3,4,5,5202943713676817398222268028928,2,2),
  (4,4,4,5137455328645711370902621777920,0,2),
  (1,6,6,2929553297052195436456588441104384,1,2),
  (2,5,6,2695715496682188743639868478876672,2,2),
  (3,5,5,2484129733851235067999042578632192,1,3),
  (4,4,5,2424735113394297468549618266388480,2,3),
  (2,6,6,1245208258670817581740007248738521088,1,3),
  (3,5,6,1139967777040221902715235943483387904,2,3),
  (4,5,5,1091122339935381772384655561455160320,1,3),
  (2,6,7,559580668294919897778919657413783179264,2,3),
  (3,6,6,503052475210071190134345348836435200205,1,4),
  (4,5,6,475169747228256771729405426171902160896,2,4),
  (3,6,7,215543494563312946392668982462709224896146,2,4),
  (4,6,6,199978296749569603984474556474451753813675,1,5),
  (3,7,7,89305328387394274349837636737944204485434412,1,5),
  (4,6,7,82189100723134248875811601953415318768048550,2,5),
  (4,7,7,32939925825691036936066485202778667960339426272,1,6),
  (4,7,8,12978971117286648119929756965681549542280837906414,2,7)
]

private lemma check_cycTri_5_6_8 : checkCycTriCert 709 cycTriCert_5_6_8 = true := by decide +kernel
private lemma check_cycTri_4_7_8 : checkCycTriCert 697 cycTriCert_4_7_8 = true := by decide +kernel

private lemma num_K5_6_8_ok :
    17269677566588190129128523499519116491146072454555 * choose3mDen 118 * 3 ^ 118 <
      2 * ((5 : ℕ).factorial * (6 : ℕ).factorial * (8 : ℕ).factorial) * choose3mNum 118 := by
  exact of_decide_eq_true (by decide +kernel)

private lemma num_K4_7_8_ok :
    12978971117286648119929756965681549542280837906414 * choose3mDen 116 * 3 ^ 116 <
      2 * ((4 : ℕ).factorial * (7 : ℕ).factorial * (8 : ℕ).factorial) * choose3mNum 116 := by
  exact of_decide_eq_true (by decide +kernel)

private lemma mem_cycTri_5_6_8 :
    (5, 6, 8, 17269677566588190129128523499519116491146072454555, 2, 7) ∈ cycTriCert_5_6_8 :=
  of_decide_eq_true (by decide +kernel)

private lemma mem_cycTri_4_7_8 :
    (4, 7, 8, 12978971117286648119929756965681549542280837906414, 2, 7) ∈ cycTriCert_4_7_8 :=
  of_decide_eq_true (by decide +kernel)

/-- **Even-`m` Complete Tripartite Disproof `K_{5,6,8}`** (`m = 118, r = 3, N = 709`). -/
theorem not_hasBalancedRainbowProperty_K5_6_8 :
    ¬ HasBalancedRainbowProperty (graphTripartite 5 6 8) :=
  not_hasBalancedRainbowProperty_Kabc_of_cycTriCert (r := 3) (by decide) (by decide) (by decide) (by decide)
    118 (by decide) cycTriCert_5_6_8 2 7 check_cycTri_5_6_8 mem_cycTri_5_6_8 num_K5_6_8_ok rfl

theorem fc_not_hasBalancedRainbowProperty_K5_6_8 :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphTripartite 5 6 8) :=
  fun h => not_hasBalancedRainbowProperty_K5_6_8
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc (graphTripartite 5 6 8)
      (by rw [card_edges_tripartite']; decide)).mpr h)

/-- **Even-`m` Complete Tripartite Disproof `K_{4,7,8}`** (`m = 116, r = 3, N = 697`). -/
theorem not_hasBalancedRainbowProperty_K4_7_8 :
    ¬ HasBalancedRainbowProperty (graphTripartite 4 7 8) :=
  not_hasBalancedRainbowProperty_Kabc_of_cycTriCert (r := 3) (by decide) (by decide) (by decide) (by decide)
    116 (by decide) cycTriCert_4_7_8 2 7 check_cycTri_4_7_8 mem_cycTri_4_7_8 num_K4_7_8_ok rfl

theorem fc_not_hasBalancedRainbowProperty_K4_7_8 :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphTripartite 4 7 8) :=
  fun h => not_hasBalancedRainbowProperty_K4_7_8
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc (graphTripartite 4 7 8)
      (by rw [card_edges_tripartite']; decide)).mpr h)

/-! ### Section 3: Local Dirac Boundary & Prism Helpers (built on public `TheoryOf811Ext` exports) -/

private lemma degree_graphPrism_loc (a : ℕ) (u : Fin (2 * a)) : (graphPrism a).degree u = a := by
  rw [SimpleGraph.degree]
  have hcA : (Finset.univ.filter (fun v : Fin (2 * a) => v.val < a)).card = a :=
    (Finset.card_bij (fun x hx => (⟨x.val, (mem_filter.mp hx).2⟩ : Fin a))
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)).trans (by simp)
  by_cases hu : u.val < a
  · let mate : Fin (2 * a) := ⟨u.val + a, by omega⟩
    have hset : (graphPrism a).neighborFinset u =
        insert mate ((Finset.univ.filter (fun v : Fin (2 * a) => v.val < a)).erase u) := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_erase, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hne, h1 | h2 | h3⟩
        · right; exact ⟨hne.symm, by by_cases hv : v.val < a <;> simp [hu, hv] at h1 ⊢⟩
        · left; exact Fin.ext (by dsimp [mate]; omega)
        · exfalso; omega
      · rintro (rfl | ⟨hvu, hv⟩)
        · exact ⟨fun e => by have := congrArg Fin.val e; dsimp [mate] at this; omega, Or.inr (Or.inl rfl)⟩
        · exact ⟨hvu.symm, Or.inl (by simp [hu, hv])⟩
    have hnm : mate ∉ (Finset.univ.filter (fun v : Fin (2 * a) => v.val < a)).erase u := fun h => by
      have := (mem_filter.mp (mem_erase.mp h).2).2; dsimp [mate] at this; omega
    rw [hset, Finset.card_insert_of_notMem hnm, Finset.card_erase_of_mem (by simp [hu]), hcA]; omega
  · let mate : Fin (2 * a) := ⟨u.val - a, by have := u.isLt; omega⟩
    have hset : (graphPrism a).neighborFinset u =
        insert mate ((Finset.univ.filter (fun v : Fin (2 * a) => ¬ v.val < a)).erase u) := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_erase, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hne, h1 | h2 | h3⟩
        · right; exact ⟨hne.symm, by by_cases hv : v.val < a <;> simp [hu, hv] at h1 ⊢⟩
        · exfalso; have := v.isLt; omega
        · left; exact Fin.ext (by dsimp [mate]; omega)
      · rintro (rfl | ⟨hvu, hv⟩)
        · exact ⟨fun e => by have := congrArg Fin.val e; dsimp [mate] at this; omega, Or.inr (Or.inr (by dsimp [mate]; omega))⟩
        · exact ⟨hvu.symm, Or.inl (by simp [hu, hv])⟩
    have hnm : mate ∉ (Finset.univ.filter (fun v : Fin (2 * a) => ¬ v.val < a)).erase u := fun h => by
      have := (mem_filter.mp (mem_erase.mp h).2).2; dsimp [mate] at this; omega
    have hcB : (Finset.univ.filter (fun v : Fin (2 * a) => ¬ v.val < a)).card = a := by
      have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * a)))) (p := fun v => v.val < a)
      rw [hcA, Finset.card_univ, Fintype.card_fin] at hp; omega
    have hmem_u : u ∈ Finset.univ.filter (fun v : Fin (2 * a) => ¬ v.val < a) := mem_filter.mpr ⟨mem_univ _, hu⟩
    rw [hset, Finset.card_insert_of_notMem hnm, Finset.card_erase_of_mem hmem_u, hcB]; omega

private lemma isTwoPercolating_top_loc {a : ℕ} (ha : 2 ≤ a) :
    IsTwoPercolating (⊤ : SimpleGraph (Fin (a + 1))) := by
  refine isTwoPercolating_of_dirac (by omega) ⊤ fun u => ?_
  have hd : (⊤ : SimpleGraph (Fin (a + 1))).degree u = a := by
    rw [SimpleGraph.degree]
    have hs : (⊤ : SimpleGraph (Fin (a + 1))).neighborFinset u = Finset.univ.erase u := by ext w; simp
    rw [hs, Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]; omega
  rw [hd]; omega

private lemma degree_contractEdge_ge {v' d : ℕ} (hd : 2 ≤ d) (H : SimpleGraph (Fin (v' + 1))) [DecidableRel H.Adj]
    (hdeg : ∀ z, d ≤ H.degree z) {u₀ v₀ : Fin (v' + 1)} (hne : u₀ ≠ v₀) (hadj : H.Adj u₀ v₀)
    (htf : ∀ z, ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) (x : Fin v') :
    d ≤ (contractEdge H u₀ v₀ hne).degree x := by
  classical
  let Hc := contractEdge H u₀ v₀ hne
  have h1 : d ≤ H.degree (v₀.succAbove x) := hdeg _
  by_cases hxu : v₀.succAbove x = u₀
  · let Nu := (H.neighborFinset u₀).erase v₀
    let Nv := (H.neighborFinset v₀).erase u₀
    have hdisj : Disjoint Nu Nv := Finset.disjoint_left.mpr fun z h1' h2' =>
      htf z ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h1').2,
             (SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h2').2⟩
    have hcard_ge : 2 * d - 2 ≤ (Nu ∪ Nv).card := by
      rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj),
          Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm)]
      have hdu := hdeg u₀; have hdv := hdeg v₀
      rw [SimpleGraph.degree] at hdu hdv; omega
    have hsub : (Nu ∪ Nv).card ≤ (Hc.neighborFinset x).card := by
      refine Finset.card_le_card_of_injOn
        (fun z => if hz : z = v₀ then x else Classical.choose (Fin.exists_succAbove_eq hz)) ?_ ?_
      · intro z hz
        have hzv : z ≠ v₀ := by
          rcases mem_union.mp hz with h' | h'
          · exact (mem_erase.mp h').1
          · exact (H.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h').2)).symm
        have hzu : z ≠ u₀ := by
          rcases mem_union.mp hz with h' | h'
          · exact (H.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h').2)).symm
          · exact (mem_erase.mp h').1
        simp only [dif_neg hzv]
        set y := Classical.choose (Fin.exists_succAbove_eq hzv)
        have hy : v₀.succAbove y = z := Classical.choose_spec (Fin.exists_succAbove_eq hzv)
        refine (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨fun e => hzu (by rw [← hy, ← e, hxu]), Or.inl ⟨hxu, ?_⟩⟩
        rw [hy]; rcases mem_union.mp hz with h' | h'
        · exact Or.inl ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h').2)
        · exact Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h').2)
      · intro z1 hz1 z2 hz2 heq'
        have hzv1 : z1 ≠ v₀ := by
          rcases mem_union.mp hz1 with h' | h'
          · exact (mem_erase.mp h').1
          · exact (H.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h').2)).symm
        have hzv2 : z2 ≠ v₀ := by
          rcases mem_union.mp hz2 with h' | h'
          · exact (mem_erase.mp h').1
          · exact (H.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h').2)).symm
        simp only [dif_neg hzv1, dif_neg hzv2] at heq'
        have h1' := Classical.choose_spec (Fin.exists_succAbove_eq hzv1)
        have h2' := Classical.choose_spec (Fin.exists_succAbove_eq hzv2)
        rw [← h1', ← h2', heq']
    rw [SimpleGraph.degree]; exact (by omega : d ≤ 2 * d - 2).trans (hcard_ge.trans hsub)
  · have hsub : (H.neighborFinset (v₀.succAbove x)).card ≤ (Hc.neighborFinset x).card := by
      refine Finset.card_le_card_of_injOn
        (fun z => if hz : z = v₀ then Classical.choose (Fin.exists_succAbove_eq hne)
                  else Classical.choose (Fin.exists_succAbove_eq hz)) ?_ ?_
      · intro z hz
        have had := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
        by_cases hzv : z = v₀
        · dsimp only; rw [dif_pos hzv]
          set y := Classical.choose (Fin.exists_succAbove_eq hne)
          have hy : v₀.succAbove y = u₀ := Classical.choose_spec (Fin.exists_succAbove_eq hne)
          exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨fun e => hxu (by rw [e, hy]), Or.inr (Or.inl ⟨hy, Or.inr (hzv ▸ had).symm⟩)⟩
        · dsimp only; rw [dif_neg hzv]
          set y := Classical.choose (Fin.exists_succAbove_eq hzv)
          have hy : v₀.succAbove y = z := Classical.choose_spec (Fin.exists_succAbove_eq hzv)
          refine (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨fun e => H.ne_of_adj had (by rw [← hy, ← e]), ?_⟩
          by_cases hzu : z = u₀
          · exact Or.inr (Or.inl ⟨by rwa [hy], Or.inl (by exact (hzu ▸ had).symm)⟩)
          · exact Or.inr (Or.inr ⟨hxu, by rwa [hy], by rwa [hy]⟩)
      · intro z1 hz1 z2 hz2 heq'
        have ha1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hz1
        have ha2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hz2
        by_cases h1v : z1 = v₀ <;> by_cases h2v : z2 = v₀
        · exact h1v.trans h2v.symm
        · exfalso; dsimp only at heq'; rw [dif_pos h1v, dif_neg h2v] at heq'
          have hy1 := Classical.choose_spec (Fin.exists_succAbove_eq hne)
          have hy2 := Classical.choose_spec (Fin.exists_succAbove_eq h2v)
          have hz2u : z2 = u₀ := by rw [← hy2, ← heq', hy1]
          exact htf (v₀.succAbove x) ⟨(hz2u ▸ ha2).symm, (h1v ▸ ha1).symm⟩
        · exfalso; dsimp only at heq'; rw [dif_neg h1v, dif_pos h2v] at heq'
          have hy1 := Classical.choose_spec (Fin.exists_succAbove_eq h1v)
          have hy2 := Classical.choose_spec (Fin.exists_succAbove_eq hne)
          have hz1u : z1 = u₀ := by rw [← hy1, heq', hy2]
          exact htf (v₀.succAbove x) ⟨(hz1u ▸ ha1).symm, (h2v ▸ ha2).symm⟩
        · dsimp only at heq'; rw [dif_neg h1v, dif_neg h2v] at heq'
          rw [← Classical.choose_spec (Fin.exists_succAbove_eq h1v),
              ← Classical.choose_spec (Fin.exists_succAbove_eq h2v), heq']
    exact h1.trans hsub

private lemma card_edges_contractEdge_tf {v' : ℕ} (H : SimpleGraph (Fin (v' + 1))) [DecidableRel H.Adj]
    {u₀ v₀ : Fin (v' + 1)} (hne : u₀ ≠ v₀) (hadj : H.Adj u₀ v₀)
    (htf : ∀ z, ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) :
    (contractEdge H u₀ v₀ hne).edgeFinset.card = H.edgeFinset.card - 1 := by
  let Hc := contractEdge H u₀ v₀ hne
  rcases Fin.exists_succAbove_eq hne with ⟨u₀', hu₀'⟩
  let proj (z : Fin (v' + 1)) : Fin v' :=
    if hz : z = v₀ then u₀' else Classical.choose (Fin.exists_succAbove_eq hz)
  have hpa : ∀ z, z ≠ v₀ → v₀.succAbove (proj z) = z := fun z hz => by
    dsimp [proj]; rw [dif_neg hz]; exact Classical.choose_spec (Fin.exists_succAbove_eq hz)
  have hp_eq : ∀ z₁ z₂, proj z₁ = proj z₂ → z₁ = z₂ ∨ (z₁ = u₀ ∧ z₂ = v₀) ∨ (z₁ = v₀ ∧ z₂ = u₀) := by
    intro z₁ z₂ hp
    by_cases h1 : z₁ = v₀ <;> by_cases h2 : z₂ = v₀
    · exact Or.inl (h1.trans h2.symm)
    · right; right; refine ⟨h1, ?_⟩
      rw [h1, show proj v₀ = u₀' by simp [proj]] at hp
      have := congrArg v₀.succAbove hp; rwa [hu₀', hpa z₂ h2, eq_comm] at this
    · right; left; refine ⟨?_, h2⟩
      rw [h2, show proj v₀ = u₀' by simp [proj]] at hp
      have := congrArg v₀.succAbove hp; rwa [hu₀', hpa z₁ h1] at this
    · left; have := congrArg v₀.succAbove hp; rwa [hpa z₁ h1, hpa z₂ h2] at this
  have hbij : (H.edgeFinset.erase s(u₀, v₀)).card = Hc.edgeFinset.card := by
    refine Finset.card_bij (fun e _ => Sym2.map proj e) ?_ ?_ ?_
    · intro e he; rcases mem_erase.mp he with ⟨he_ne, heE⟩
      induction e using Sym2.ind with | _ a b =>
        have hab := SimpleGraph.mem_edgeFinset.mp heE
        refine SimpleGraph.mem_edgeFinset.mpr ?_
        by_cases ha : a = v₀
        · have hb : b ≠ v₀ := fun h => H.ne_of_adj hab (ha.trans h.symm)
          have hbu : b ≠ u₀ := fun h => he_ne (by rw [ha, h, Sym2.eq_swap])
          refine ⟨fun eq => hbu (by dsimp [Prod.map] at eq; rw [← hpa b hb, ← eq, ha, show proj v₀ = u₀' by simp [proj], hu₀']),
            Or.inl ⟨by dsimp [Prod.map]; rw [ha]; simp [proj, hu₀'], Or.inr (by dsimp [Prod.map]; rw [hpa b hb]; exact ha ▸ hab)⟩⟩
        · by_cases hb : b = v₀
          · have hau : a ≠ u₀ := fun h => he_ne (by rw [h, hb])
            refine ⟨fun eq => hau (by dsimp [Prod.map] at eq; rw [← hpa a ha, eq, hb, show proj v₀ = u₀' by simp [proj], hu₀']),
              Or.inr (Or.inl ⟨by dsimp [Prod.map]; rw [hb]; simp [proj, hu₀'], Or.inr (by dsimp [Prod.map]; rw [hpa a ha]; exact (hb ▸ hab).symm)⟩)⟩
          · have hne_p : proj a ≠ proj b := fun eq => H.ne_of_adj hab (by rw [← hpa a ha, ← hpa b hb, eq])
            by_cases hau : a = u₀
            · exact ⟨hne_p, Or.inl ⟨by dsimp [Prod.map]; rw [hpa a ha, hau], Or.inl (by dsimp [Prod.map]; rw [hpa b hb]; exact hau ▸ hab)⟩⟩
            · by_cases hbu : b = u₀
              · exact ⟨hne_p, Or.inr (Or.inl ⟨by dsimp [Prod.map]; rw [hpa b hb, hbu], Or.inl (by dsimp [Prod.map]; rw [hpa a ha]; exact (hbu ▸ hab).symm)⟩)⟩
              · exact ⟨hne_p, Or.inr (Or.inr ⟨by dsimp [Prod.map]; rwa [hpa a ha], by dsimp [Prod.map]; rwa [hpa b hb], by dsimp [Prod.map]; rwa [hpa a ha, hpa b hb]⟩)⟩
    · intro e₁ h1 e₂ h2 heq
      rcases mem_erase.mp h1 with ⟨hn1, hE1⟩; rcases mem_erase.mp h2 with ⟨hn2, hE2⟩
      induction e₁ using Sym2.ind with | _ a1 b1 =>
      induction e₂ using Sym2.ind with | _ a2 b2 =>
        have ha1 := SimpleGraph.mem_edgeFinset.mp hE1; have ha2 := SimpleGraph.mem_edgeFinset.mp hE2
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        have hcase : ∀ x1 y1 x2 y2, H.Adj x1 y1 → H.Adj x2 y2 → s(x1, y1) ≠ s(u₀, v₀) → s(x2, y2) ≠ s(u₀, v₀) →
            proj x1 = proj x2 → proj y1 = proj y2 → s(x1, y1) = s(x2, y2) := by
          intro x1 y1 x2 y2 hx1 hx2 e1 e2 px py
          rcases hp_eq x1 x2 px with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hp_eq y1 y2 py with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact absurd ⟨hx1.symm, hx2.symm⟩ (htf x1) |> False.elim
            · exact absurd ⟨hx2.symm, hx1.symm⟩ (htf x1) |> False.elim
          · rcases hp_eq y1 y2 py with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd ⟨hx1, hx2⟩ (htf y1) |> False.elim
            · exact False.elim (H.loopless.irrefl _ hx1)
            · exact absurd rfl e1
          · rcases hp_eq y1 y2 py with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd ⟨hx2, hx1⟩ (htf y1) |> False.elim
            · exact absurd Sym2.eq_swap e1
            · exact False.elim (H.loopless.irrefl _ hx2)
        rcases heq with ⟨pa, pb⟩ | ⟨pa, pb⟩
        · exact hcase a1 b1 a2 b2 ha1 ha2 hn1 hn2 pa pb
        · exact (hcase a1 b1 b2 a2 ha1 ha2.symm hn1 (by rwa [Sym2.eq_swap]) pa pb).trans Sym2.eq_swap
    · intro e' he'
      induction e' using Sym2.ind with | _ x y =>
        have hxy := SimpleGraph.mem_edgeFinset.mp he'
        have hps : ∀ z, proj (v₀.succAbove z) = z := fun z =>
          Fin.succAbove_right_injective (hpa (v₀.succAbove z) (Fin.succAbove_ne v₀ z))
        rcases hxy.2 with ⟨hx, ha | hb⟩ | ⟨hy, ha | hb⟩ | ⟨_, _, hab⟩
        · exact ⟨s(u₀, v₀.succAbove y), mem_erase.mpr ⟨fun e => by
            rcases Sym2.eq_iff.mp e with ⟨_, e2⟩ | ⟨e1, _⟩
            · exact Fin.succAbove_ne v₀ y e2
            · exact hne e1, SimpleGraph.mem_edgeFinset.mpr ha⟩,
            by simp [Sym2.map_mk, hps, show proj u₀ = u₀' by rw [← hu₀', hps], show x = u₀' from Fin.succAbove_right_injective (hx.trans hu₀'.symm)]⟩
        · exact ⟨s(v₀, v₀.succAbove y), mem_erase.mpr ⟨fun e => by
            rcases Sym2.eq_iff.mp e with ⟨e1, _⟩ | ⟨_, e2⟩
            · exact hne e1.symm
            · exact hxy.1 ((Fin.succAbove_right_injective (hx.trans e2.symm))), SimpleGraph.mem_edgeFinset.mpr hb⟩,
            by simp [Sym2.map_mk, hps, show proj v₀ = u₀' by simp [proj], show x = u₀' from Fin.succAbove_right_injective (hx.trans hu₀'.symm)]⟩
        · exact ⟨s(v₀.succAbove x, u₀), mem_erase.mpr ⟨fun e => by
            rcases Sym2.eq_iff.mp e with ⟨_, e2⟩ | ⟨e1, _⟩
            · exact hne e2
            · exact Fin.succAbove_ne v₀ x e1, SimpleGraph.mem_edgeFinset.mpr ha.symm⟩,
            by simp [Sym2.map_mk, hps, show proj u₀ = u₀' by rw [← hu₀', hps], show y = u₀' from Fin.succAbove_right_injective (hy.trans hu₀'.symm)]⟩
        · exact ⟨s(v₀.succAbove x, v₀), mem_erase.mpr ⟨fun e => by
            rcases Sym2.eq_iff.mp e with ⟨e1, _⟩ | ⟨_, e2⟩
            · exact hxy.1 ((Fin.succAbove_right_injective (e1.trans hu₀'.symm)).trans
                (Fin.succAbove_right_injective (hy.trans hu₀'.symm)).symm)
            · exact hne e2.symm, SimpleGraph.mem_edgeFinset.mpr hb.symm⟩,
            by simp [Sym2.map_mk, hps, show proj v₀ = u₀' by simp [proj], show y = u₀' from Fin.succAbove_right_injective (hy.trans hu₀'.symm)]⟩
        · exact ⟨s(v₀.succAbove x, v₀.succAbove y), mem_erase.mpr ⟨fun e => by
            rcases Sym2.eq_iff.mp e with ⟨_, e2⟩ | ⟨e1, _⟩
            · exact Fin.succAbove_ne v₀ y e2
            · exact Fin.succAbove_ne v₀ x e1, SimpleGraph.mem_edgeFinset.mpr hab⟩, by simp [Sym2.map_mk, hps]⟩
  rw [← hbij, Finset.card_erase_of_mem (SimpleGraph.mem_edgeFinset.mpr hadj)]

private lemma hasRainbow_contractEdge_swap {n m t k : ℕ} (c : BalancedColoring n m t)
    (H : SimpleGraph (Fin (k + 1))) [DecidableRel H.Adj]
    {u v : Fin (k + 1)} (hne : u ≠ v) :
    HasRainbow c (contractEdge H u v hne) → HasRainbow c (contractEdge H v u hne.symm) := by
  rintro ⟨g, hg⟩
  let φ : Fin k ≃ Fin k :=
    { toFun := fun x =>
        if hx : v.succAbove x = u then Classical.choose (Fin.exists_succAbove_eq hne.symm)
        else Classical.choose (Fin.exists_succAbove_eq hx)
      invFun := fun y =>
        if hy : u.succAbove y = v then Classical.choose (Fin.exists_succAbove_eq hne)
        else Classical.choose (Fin.exists_succAbove_eq hy)
      left_inv := fun x => by
        by_cases hx : v.succAbove x = u
        · simp only [dif_pos hx]
          have h1 := Classical.choose_spec (Fin.exists_succAbove_eq hne.symm)
          simp only [dif_pos h1]
          exact Fin.succAbove_right_injective ((Classical.choose_spec (Fin.exists_succAbove_eq hne)).trans hx.symm)
        · simp only [dif_neg hx]
          have h1 := Classical.choose_spec (Fin.exists_succAbove_eq hx)
          have h2 : u.succAbove (Classical.choose (Fin.exists_succAbove_eq hx)) ≠ v := by
            rw [h1]; exact Fin.succAbove_ne v x
          simp only [dif_neg h2]
          exact Fin.succAbove_right_injective ((Classical.choose_spec (Fin.exists_succAbove_eq h2)).trans h1)
      right_inv := fun y => by
        by_cases hy : u.succAbove y = v
        · simp only [dif_pos hy]
          have h1 := Classical.choose_spec (Fin.exists_succAbove_eq hne)
          simp only [dif_pos h1]
          exact Fin.succAbove_right_injective ((Classical.choose_spec (Fin.exists_succAbove_eq hne.symm)).trans hy.symm)
        · simp only [dif_neg hy]
          have h1 := Classical.choose_spec (Fin.exists_succAbove_eq hy)
          have h2 : v.succAbove (Classical.choose (Fin.exists_succAbove_eq hy)) ≠ u := by
            rw [h1]; exact Fin.succAbove_ne u y
          simp only [dif_neg h2]
          exact Fin.succAbove_right_injective ((Classical.choose_spec (Fin.exists_succAbove_eq h2)).trans h1) }
  have hpφ : ∀ z : Fin k, u.succAbove (φ z) = if v.succAbove z = u then v else v.succAbove z := fun z => by
    dsimp [φ]; split_ifs with hz
    · exact Classical.choose_spec (Fin.exists_succAbove_eq hne.symm)
    · exact Classical.choose_spec (Fin.exists_succAbove_eq hz)
  have h1 : ∀ z : Fin k, u.succAbove (φ z) = v ↔ v.succAbove z = u := fun z => by
    rw [hpφ z]; split_ifs with hz
    · exact ⟨fun _ => hz, fun _ => rfl⟩
    · exact ⟨fun h => absurd h (Fin.succAbove_ne v z), fun h => absurd h hz⟩
  have hadj_iff : ∀ x y : Fin k,
      (contractEdge H u v hne).Adj x y ↔ (contractEdge H v u hne.symm).Adj (φ x) (φ y) := by
    intro x y; constructor
    · rintro ⟨hne', h'⟩; refine ⟨φ.injective.ne hne', ?_⟩
      rcases h' with ⟨hx, ha | hb⟩ | ⟨hy, ha | hb⟩ | ⟨hx, hy, hab⟩
      · left; have hyn : v.succAbove y ≠ u := fun h => hne' (Fin.succAbove_right_injective (hx.trans h.symm))
        rw [hpφ y, if_neg hyn]; exact ⟨(h1 x).mpr hx, Or.inr ha⟩
      · left; have hyn : v.succAbove y ≠ u := fun h => hne' (Fin.succAbove_right_injective (hx.trans h.symm))
        rw [hpφ y, if_neg hyn]; exact ⟨(h1 x).mpr hx, Or.inl hb⟩
      · right; left; have hxn : v.succAbove x ≠ u := fun h => hne' (Fin.succAbove_right_injective (h.trans hy.symm))
        rw [hpφ x, if_neg hxn]; exact ⟨(h1 y).mpr hy, Or.inr ha⟩
      · right; left; have hxn : v.succAbove x ≠ u := fun h => hne' (Fin.succAbove_right_injective (h.trans hy.symm))
        rw [hpφ x, if_neg hxn]; exact ⟨(h1 y).mpr hy, Or.inl hb⟩
      · right; right; rw [hpφ x, hpφ y, if_neg hx, if_neg hy]
        exact ⟨Fin.succAbove_ne v x, Fin.succAbove_ne v y, hab⟩
    · rintro ⟨hne', h'⟩; refine ⟨fun e => hne' (congrArg φ e), ?_⟩
      rcases h' with ⟨hx, ha | hb⟩ | ⟨hy, ha | hb⟩ | ⟨hx, hy, hab⟩
      · left; have hx' := (h1 x).mp hx
        have hy' : v.succAbove y ≠ u := fun h => hne' (congrArg φ (Fin.succAbove_right_injective (hx'.trans h.symm)))
        rw [hpφ y, if_neg hy'] at ha; exact ⟨hx', Or.inr ha⟩
      · left; have hx' := (h1 x).mp hx
        have hy' : v.succAbove y ≠ u := fun h => hne' (congrArg φ (Fin.succAbove_right_injective (hx'.trans h.symm)))
        rw [hpφ y, if_neg hy'] at hb; exact ⟨hx', Or.inl hb⟩
      · right; left; have hy' := (h1 y).mp hy
        have hx' : v.succAbove x ≠ u := fun h => hne' (congrArg φ (Fin.succAbove_right_injective (h.trans hy'.symm)))
        rw [hpφ x, if_neg hx'] at ha; exact ⟨hy', Or.inr ha⟩
      · right; left; have hy' := (h1 y).mp hy
        have hx' : v.succAbove x ≠ u := fun h => hne' (congrArg φ (Fin.succAbove_right_injective (h.trans hy'.symm)))
        rw [hpφ x, if_neg hx'] at hb; exact ⟨hy', Or.inl hb⟩
      · right; right
        have hx' : v.succAbove x ≠ u := fun h => hx ((h1 x).mpr h)
        have hy' : v.succAbove y ≠ u := fun h => hy ((h1 y).mpr h)
        rw [hpφ x, hpφ y, if_neg hx', if_neg hy'] at hab
        exact ⟨hx', hy', hab⟩
  refine ⟨φ.symm.toEmbedding.trans g, fun x₁ y₁ x₂ y₂ h₁ h₂ hcol => ?_⟩
  have hs := hg ((hadj_iff _ _).mpr (by simpa using h₁)) ((hadj_iff _ _).mpr (by simpa using h₂)) hcol
  rcases Sym2.eq_iff.mp hs with ⟨p, q⟩ | ⟨p, q⟩
  · rw [φ.symm.injective p, φ.symm.injective q]
  · rw [φ.symm.injective p, φ.symm.injective q, Sym2.eq_swap]

private lemma hasRainbow_contractEdge_cast_eq {n m t v k : ℕ} (c : BalancedColoring n m t)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    {u₁ v₁ u₂ v₂ : Fin v} (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂) (heq1 heq2 : v = k + 1)
    (hs : s(u₁, v₁) = s(u₂, v₂)) :
    HasRainbow c (contractEdge (heq1 ▸ H) (heq1 ▸ u₁) (heq1 ▸ v₁) (castFin_ne' heq1 h1)) →
    HasRainbow c (contractEdge (heq2 ▸ H) (heq2 ▸ u₂) (heq2 ▸ v₂) (castFin_ne' heq2 h2)) := by
  subst heq1
  have : heq2 = rfl := Subsingleton.elim _ _
  subst this
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact id
  · exact hasRainbow_contractEdge_swap c H h1

private lemma isTwoPercolating_contractEdge_loc {a : ℕ} (ha : 2 ≤ a)
    (H : SimpleGraph (Fin (2 * a))) [DecidableRel H.Adj]
    (hdeg : ∀ z, a ≤ H.degree z) {u₀ v₀ : Fin (2 * a)} (hne : u₀ ≠ v₀) (hadj : H.Adj u₀ v₀)
    (htf : ∀ z, ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) (heq : 2 * a = (2 * a - 1) + 1) :
    @IsTwoPercolating (2 * a - 1)
      (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne' heq hne))
      (Classical.decRel _) := by
  classical
  have hgen : ∀ (n : ℕ) (Hn : SimpleGraph (Fin (n + 1))) (decHn : DecidableRel Hn.Adj)
      (hn : n + 1 = 2 * a) (hdn : ∀ z, a ≤ @SimpleGraph.degree _ Hn z (Fintype.ofFinite _))
      (u v : Fin (n + 1)) (huv : u ≠ v)
      (had : Hn.Adj u v) (ht : ∀ z, ¬ (Hn.Adj u z ∧ Hn.Adj v z)),
      @IsTwoPercolating n (contractEdge Hn u v huv) (Classical.decRel _) := by
    intro n Hn decHn hn hdn u v huv had ht
    let : DecidableRel Hn.Adj := decHn
    let : DecidableRel (contractEdge Hn u v huv).Adj := Classical.decRel _
    refine isTwoPercolating_of_dirac (by omega) _ fun x => ?_
    have hdx := degree_contractEdge_ge (by omega : 2 ≤ a) Hn (fun z => by
      have := hdn z; rwa [degree_eq_of_fintype Hn z _ _] at this) huv had ht x
    have hdeg_x : a ≤ (contractEdge Hn u v huv).degree x := hdx.trans_eq (degree_eq_of_fintype _ x _ _)
    omega
  have hcast_gen : ∀ (n m : ℕ) (he : n = m) (H1 : SimpleGraph (Fin n)) (dec1 : DecidableRel H1.Adj)
      (hd1 : ∀ z, a ≤ @SimpleGraph.degree _ H1 z _)
      (u1 v1 : Fin n) (had1 : H1.Adj u1 v1) (ht1 : ∀ z, ¬ (H1.Adj u1 z ∧ H1.Adj v1 z)),
      (∀ z, a ≤ @SimpleGraph.degree _ (he ▸ H1) z _) ∧
      (he ▸ H1).Adj (he ▸ u1) (he ▸ v1) ∧
      (∀ z, ¬ ((he ▸ H1).Adj (he ▸ u1) z ∧ (he ▸ H1).Adj (he ▸ v1) z)) := by
    intro n m he H1 dec1 hd1 u1 v1 had1 ht1; subst he
    refine ⟨fun z => ?_, had1, ht1⟩
    convert hd1 z using 1
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact congrArg Finset.card (by ext w; simp [SimpleGraph.mem_neighborFinset])
  have hd_all : ∀ z, a ≤ @SimpleGraph.degree _ H z _ := fun z => hdeg z
  rcases hcast_gen _ _ heq H inferInstance hd_all u₀ v₀ hadj htf with ⟨hd', had', ht'⟩
  exact hgen (2 * a - 1) (heq ▸ H) (Classical.decRel _) (by omega)
    (fun z => by
      convert hd' z using 1
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact congrArg Finset.card (by ext w; simp [SimpleGraph.mem_neighborFinset]))
    (heq ▸ u₀) (heq ▸ v₀) (castFin_ne' heq hne) had' ht'

private theorem not_hasBalancedRainbowProperty_of_dirac_np_base {a t : ℕ} (ha : 2 ≤ a) (ht : 1 ≤ t)
    (H : SimpleGraph (Fin (2 * a))) [DecidableRel H.Adj]
    (hdeg : ∀ u, a ≤ H.degree u) (hnp : ¬ IsPrism H)
    (c₀ : BalancedColoring (H.edgeFinset.card * t + 1) H.edgeFinset.card t)
    (hnoH : ¬ HasRainbow c₀ H)
    (hnoC : ∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀), H.Adj u₀ v₀ → (∀ z, ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
      ∀ (heq : 2 * a = (2 * a - 1) + 1),
        ¬ HasRainbow c₀ (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne' heq hne))) :
    ¬ HasBalancedRainbowProperty H := by
  let m := H.edgeFinset.card
  have hm_pos : 1 ≤ m := by
    have hh := H.sum_degrees_eq_twice_card_edges
    have hs : 2 * a * a ≤ ∑ u : Fin (2 * a), H.degree u := by
      calc 2 * a * a = ∑ _u : Fin (2 * a), a := by simp
        _ ≤ _ := Finset.sum_le_sum fun u _ => hdeg u
    nlinarith
  have hpow : ∀ s : ℕ, ∃ t' : ℕ, s + 1 ≤ t' ∧ ∃ c : BalancedColoring (m * t' + 1) m t',
      ¬ HasRainbow c H ∧ ∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀), H.Adj u₀ v₀ → (∀ z, ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
        ∀ (heq : 2 * a = (2 * a - 1) + 1), ¬ HasRainbow c (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne' heq hne)) := by
    intro s; induction s with
    | zero => exact ⟨t, ht, c₀, hnoH, hnoC⟩
    | succ s ih =>
      rcases ih with ⟨t', ht', c', hH', hC'⟩
      have hn1 : 0 < m * t' + 1 := Nat.succ_pos _
      have hn2 : 0 < m * t + 1 := Nat.succ_pos _
      let cNext := c'.lexProd c₀ hn1 hn2
      have hHNext : ¬ HasRainbow cNext H := fun hr => by
        rcases dirac_boundary_quotient_classification ha H hdeg c' c₀ hn1 hn2 hr with
          h1 | h2 | ⟨u₀, v₀, hne, hadj, htf, heq, h3⟩ | ⟨hp, _⟩
        · exact hH' h1
        · exact hnoH h2
        · exact hC' u₀ v₀ hne hadj htf heq h3
        · exact hnp hp
      have hCNext : ∀ u₀ v₀ hne, H.Adj u₀ v₀ → (∀ z, ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
          ∀ (heq : 2 * a = (2 * a - 1) + 1), ¬ HasRainbow cNext (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne' heq hne)) :=
        fun u₀ v₀ hne hadj htf heq =>
          @noRainbow_lexProd_of_twoPercolating _ _ _ _ _ _ _ (Classical.decRel _)
            (isTwoPercolating_contractEdge_loc ha H hdeg hne hadj htf heq)
            c' c₀ hn1 hn2 (hC' u₀ v₀ hne hadj htf heq) (hnoC u₀ v₀ hne hadj htf heq)
      have hord : (m * t' + 1) * (m * t + 1) = m * ((m * t + 1) * t' + t) + 1 := by ring
      refine ⟨(m * t + 1) * t' + t, by nlinarith, hord ▸ cNext, ?_⟩
      have hc : ∀ (n n' : ℕ) (hn : n = n') (t'' : ℕ) (c : BalancedColoring n m t''),
          (¬ HasRainbow c H) → (∀ u₀ v₀ hne, H.Adj u₀ v₀ → (∀ z, ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
            ∀ (heq : 2 * a = (2 * a - 1) + 1), ¬ HasRainbow c (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne' heq hne))) →
          (¬ HasRainbow (hn ▸ c) H) ∧ (∀ u₀ v₀ hne, H.Adj u₀ v₀ → (∀ z, ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
            ∀ (heq : 2 * a = (2 * a - 1) + 1), ¬ HasRainbow (hn ▸ c) (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne' heq hne))) := by
        intro n n' hn t'' c h1 h2; subst hn; exact ⟨h1, h2⟩
      exact hc _ _ hord _ cNext hHNext hCNext
  rintro ⟨t₀, hall⟩
  rcases hpow t₀ with ⟨t', ht', c', hH', _⟩
  exact hH' (hall t' (by omega) c')

private theorem not_hasBalancedRainbowProperty_of_prism_base_loc {a t : ℕ} (ha : 2 ≤ a) (ht : 1 ≤ t)
    (c₀ : BalancedColoring ((graphPrism a).edgeFinset.card * t + 1) (graphPrism a).edgeFinset.card t)
    (hnoH : ¬ HasRainbow c₀ (graphPrism a))
    (hnoK : ¬ HasRainbow c₀ (⊤ : SimpleGraph (Fin (a + 1))))
    (hnoC : ∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀), (graphPrism a).Adj u₀ v₀ →
      (∀ z, ¬ ((graphPrism a).Adj u₀ z ∧ (graphPrism a).Adj v₀ z)) →
      ∀ (heq : 2 * a = (2 * a - 1) + 1),
        ¬ HasRainbow c₀ (contractEdge (heq ▸ graphPrism a) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne' heq hne))) :
    ¬ HasBalancedRainbowProperty (graphPrism a) := by
  let H := graphPrism a; let m := H.edgeFinset.card
  have hm_eq : m = a * a := card_edges_graphPrism a
  have hm_pos : 1 ≤ m := by rw [hm_eq]; nlinarith
  have hdeg : ∀ u, a ≤ H.degree u := fun u => le_of_eq (degree_graphPrism_loc a u).symm
  have hpow : ∀ s : ℕ, ∃ t' : ℕ, s + 1 ≤ t' ∧ ∃ c : BalancedColoring (m * t' + 1) m t',
      ¬ HasRainbow c H ∧ ¬ HasRainbow c (⊤ : SimpleGraph (Fin (a + 1))) ∧
      ∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀), H.Adj u₀ v₀ → (∀ z, ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
        ∀ (heq : 2 * a = (2 * a - 1) + 1), ¬ HasRainbow c (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne' heq hne)) := by
    intro s; induction s with
    | zero => exact ⟨t, ht, c₀, hnoH, hnoK, hnoC⟩
    | succ s ih =>
      rcases ih with ⟨t', ht', c', hH', hK', hC'⟩
      have hn1 : 0 < m * t' + 1 := Nat.succ_pos _
      have hn2 : 0 < m * t + 1 := Nat.succ_pos _
      let cNext := c'.lexProd c₀ hn1 hn2
      have hHNext : ¬ HasRainbow cNext H := fun hr => by
        rcases dirac_boundary_quotient_classification ha H hdeg c' c₀ hn1 hn2 hr with
          h1 | h2 | ⟨u₀, v₀, hne, hadj, htf, heq, h3⟩ | ⟨_, h4⟩
        · exact hH' h1
        · exact hnoH h2
        · exact hC' u₀ v₀ hne hadj htf heq h3
        · exact hK' h4
      have hKNext : ¬ HasRainbow cNext (⊤ : SimpleGraph (Fin (a + 1))) :=
        noRainbow_lexProd_of_twoPercolating (isTwoPercolating_top_loc ha) c' c₀ hn1 hn2 hK' hnoK
      have hCNext : ∀ u₀ v₀ hne, H.Adj u₀ v₀ → (∀ z, ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
          ∀ (heq : 2 * a = (2 * a - 1) + 1), ¬ HasRainbow cNext (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne' heq hne)) :=
        fun u₀ v₀ hne hadj htf heq =>
          @noRainbow_lexProd_of_twoPercolating _ _ _ _ _ _ _ (Classical.decRel _)
            (isTwoPercolating_contractEdge_loc ha H hdeg hne hadj htf heq)
            c' c₀ hn1 hn2 (hC' u₀ v₀ hne hadj htf heq) (hnoC u₀ v₀ hne hadj htf heq)
      have hord : (m * t' + 1) * (m * t + 1) = m * ((m * t + 1) * t' + t) + 1 := by ring
      refine ⟨(m * t + 1) * t' + t, by nlinarith, hord ▸ cNext, ?_⟩
      have hc : ∀ (n n' : ℕ) (hn : n = n') (t'' : ℕ) (c : BalancedColoring n m t''),
          (¬ HasRainbow c H) → (¬ HasRainbow c (⊤ : SimpleGraph (Fin (a + 1)))) →
          (∀ u₀ v₀ hne, H.Adj u₀ v₀ → (∀ z, ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
            ∀ (heq : 2 * a = (2 * a - 1) + 1), ¬ HasRainbow c (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne' heq hne))) →
          (¬ HasRainbow (hn ▸ c) H) ∧ (¬ HasRainbow (hn ▸ c) (⊤ : SimpleGraph (Fin (a + 1)))) ∧
          (∀ u₀ v₀ hne, H.Adj u₀ v₀ → (∀ z, ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
            ∀ (heq : 2 * a = (2 * a - 1) + 1), ¬ HasRainbow (hn ▸ c) (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne' heq hne))) := by
        intro n n' hn t'' c h1 h2 h3; subst hn; exact ⟨h1, h2, h3⟩
      exact hc _ _ hord _ cNext hHNext hKNext hCNext
  rintro ⟨t₀, hall⟩
  rcases hpow t₀ with ⟨t', ht', c', hH', _, _⟩
  exact hH' (hall t' (by omega) c')

open Classical in
private lemma card_badRest_cyclic_loc {a r m : ℕ} (ha : 2 ≤ a) (hr : 1 ≤ r) (hm_pos : 1 ≤ m)
    (H : SimpleGraph (Fin (2 * a))) [DecidableRel H.Adj]
    (hdeg : ∀ u, a ≤ H.degree u) (hE : H.edgeFinset.card = m) :
    let Parts := Finset.univ.filter (IsBalancedCyclicPartition r m)
    let heq0 : 2 * a = (2 * a - 1) + 1 := by omega
    let BadH := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π, HasRainbow (cyclicColoring hm_pos π hπ) H)
    let TFE := H.edgeFinset.filter (fun e => ∀ z, ¬ (H.Adj e.out.1 z ∧ H.Adj e.out.2 z))
    let badE (e : Sym2 (Fin (2 * a))) : Finset (Fin (r * m) → Fin m) :=
      if he : e ∈ TFE then
        let u₀ := e.out.1; let v₀ := e.out.2
        have hne : u₀ ≠ v₀ := H.ne_of_adj (edge_out_adj (mem_filter.mp he).1)
        @Finset.filter _ (fun π => ∃ hπ : IsBalancedCyclicPartition r m π,
          HasRainbow (cyclicColoring hm_pos π hπ) (contractEdge (heq0 ▸ H) (heq0 ▸ u₀) (heq0 ▸ v₀) (castFin_ne' heq0 hne)))
          (Classical.decPred _) Parts
      else ∅
    (BadH ∪ TFE.biUnion badE).card * (2 * (r * m).choose m) ≤
      Parts.card * ((m + 1) * (2 * r * m) ^ (2 * a - 1) * r ^ m) := by
  classical
  intro Parts heq0 BadH TFE badE
  let Aut1 : Finset (Equiv.Perm (Fin (2 * a))) := {1}
  let v0 : Fin (2 * a) := ⟨0, by omega⟩
  have hΔH : ∃ u, 2 ≤ (H.neighborFinset u).card := ⟨v0, by change 2 ≤ H.degree v0; have := hdeg v0; omega⟩
  have hbH := card_badParts_cyclic_le' hm_pos hr hm_pos (le_refl m) H v0 hE hΔH Aut1
    (fun σ hσ u w => by rw [mem_singleton.mp hσ]; simp)
  simp only [Aut1, Finset.card_singleton, Nat.choose_self, mul_one] at hbH
  have hbadH : BadH.card * (2 * (r * m).choose m) ≤ Parts.card * ((2 * r * m) ^ (2 * a - 1) * r ^ m) := by
    change (Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π, HasRainbow (cyclicColoring hm_pos π hπ) H)).card * _ ≤ _
    exact hbH.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_Idist0_le_pow (r := r) (m := m) H v0)))
  have hm2 : 2 ≤ m := by
    have hh := H.sum_degrees_eq_twice_card_edges
    have hs : 2 * a * a ≤ ∑ u : Fin (2 * a), H.degree u := by
      calc 2 * a * a = ∑ _u : Fin (2 * a), a := by simp
        _ ≤ _ := Finset.sum_le_sum fun u _ => hdeg u
    nlinarith
  have hbadE_le : ∀ e ∈ TFE, (badE e).card * (2 * (r * m).choose m) ≤ Parts.card * ((2 * r * m) ^ (2 * a - 1) * r ^ m) := by
    intro e he; dsimp only [badE]; rw [dif_pos he]
    let u₀ := e.out.1; let v₀ := e.out.2
    have hadj := edge_out_adj (mem_filter.mp he).1; have hne := H.ne_of_adj hadj; have htf := (mem_filter.mp he).2
    let Hc := contractEdge (heq0 ▸ H) (heq0 ▸ u₀) (heq0 ▸ v₀) (castFin_ne' heq0 hne)
    have hE_c : Hc.edgeFinset.card = m - 1 := by
      have hgen : ∀ (n k : ℕ) (hk : n = k + 1) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
          (u v : Fin n) (huv : u ≠ v) (had : G.Adj u v) (ht : ∀ z, ¬ (G.Adj u z ∧ G.Adj v z)),
          (@SimpleGraph.edgeFinset _ (contractEdge (hk ▸ G) (hk ▸ u) (hk ▸ v) (castFin_ne' hk huv)) (Fintype.ofFinite _)).card =
            G.edgeFinset.card - 1 := by
        intro n k hk G _ u v huv had ht; subst hk; convert card_edges_contractEdge_tf G huv had ht
      rw [← hE]; convert hgen (2 * a) (2 * a - 1) heq0 H u₀ v₀ hne hadj htf
    have hΔc : ∃ u : Fin (2 * a - 1), 2 ≤ (Hc.neighborFinset u).card := by
      have hpc := isTwoPercolating_contractEdge_loc ha H hdeg hne hadj htf heq0
      by_contra hall; push Not at hall
      have hS : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (2 * a - 1))) = Finset.univ :=
        hpc _ (by simp [Fin.ext_iff]) fun w _ =>
          (Finset.card_le_card fun x hx => (SimpleGraph.mem_neighborFinset _ _ _).mpr
            ((@Finset.mem_filter _ _ (fun x => (Classical.decRel Hc.Adj) w x) _ _).mp hx).2).trans
            (by have := hall w; omega)
      have hc := congrArg Finset.card hS
      rw [Finset.card_pair (by simp [Fin.ext_iff]), Finset.card_univ, Fintype.card_fin] at hc; omega
    let Aut1c : Finset (Equiv.Perm (Fin (2 * a - 1))) := {1}
    let v0c : Fin (2 * a - 1) := ⟨0, by omega⟩
    have hbC := card_badParts_cyclic_le' hm_pos hr (by omega : 1 ≤ m - 1) (by omega : m - 1 ≤ m)
      Hc v0c hE_c hΔc Aut1c (fun σ hσ u w => by rw [mem_singleton.mp hσ]; simp)
    simp only [Aut1c, Finset.card_singleton, mul_one] at hbC
    have hch_sub : m.choose (m - 1) = m := by
      rw [← Nat.choose_symm (by omega : m - 1 ≤ m), show m - (m - 1) = 1 by omega, Nat.choose_one_right]
    have hrel : (r * m).choose (m - 1) * ((r - 1) * m + 1) = (r * m).choose m * m := by
      have h := Nat.choose_succ_right_eq (r * m) (m - 1)
      have hsub : r * m - (m - 1) = (r - 1) * m + 1 := by
        have : r * m = (r - 1) * m + m := by conv_lhs => rw [show r = (r - 1) + 1 by omega]; rw [add_mul, one_mul]
        omega
      rw [show m - 1 + 1 = m by omega, hsub] at h; exact h.symm
    have hIdc : (Idist0 (r := r) (m := m) Hc v0c).card ≤ (2 * r * m) ^ (2 * a - 2) := by
      simpa [show 2 * a - 1 - 1 = 2 * a - 2 by omega] using card_Idist0_le_pow (r := r) (m := m) Hc v0c
    set Bc := @Finset.filter _ (fun π => ∃ hπ : IsBalancedCyclicPartition r m π,
      HasRainbow (cyclicColoring hm_pos π hπ) Hc) (Classical.decPred _) Parts
    have hmul_b : m * (Bc.card * (2 * (r * m).choose m)) ≤ m * (Parts.card * ((2 * r * m) ^ (2 * a - 1) * r ^ m)) := by
      have hle_lhs : ((r - 1) * m + 1) * (m * ((2 * r * m) ^ (2 * a - 2) * r ^ (m - 1))) ≤
          m * ((2 * r * m) ^ (2 * a - 1) * r ^ m) := by
        rw [show (2 * r * m) ^ (2 * a - 1) = (2 * r * m) ^ (2 * a - 2) * (2 * r * m) by rw [← pow_succ, show 2 * a - 2 + 1 = 2 * a - 1 by omega],
            show r ^ m = r ^ (m - 1) * r by rw [← pow_succ, show m - 1 + 1 = m by omega]]
        have hr_ineq : (r - 1) * m + 1 ≤ 2 * r * r * m :=
          calc (r - 1) * m + 1 ≤ r * m + r * m := Nat.add_le_add (Nat.mul_le_mul_right m (Nat.sub_le r 1)) (hm_pos.trans (Nat.le_mul_of_pos_left m hr))
            _ = 2 * r * m := by ring
            _ ≤ (2 * r * m) * r := Nat.le_mul_of_pos_right _ hr
            _ = 2 * r * r * m := by ring
        set A := (2 * r * m) ^ (2 * a - 2) * r ^ (m - 1)
        calc _ ≤ (2 * r * r * m) * (m * A) := Nat.mul_le_mul_right _ hr_ineq
          _ = m * ((2 * r * m) ^ (2 * a - 2) * (2 * r * m) * (r ^ (m - 1) * r)) := by dsimp [A]; ring
      have hbC' : Bc.card * (2 * (r * m).choose (m - 1)) ≤ Parts.card * (m * ((2 * r * m) ^ (2 * a - 2) * r ^ (m - 1))) := by
        rw [hch_sub] at hbC
        have heq_bc : Bc.card = (Parts.filter (fun π => ∃ hπ, HasRainbow (cyclicColoring hm_pos π hπ) Hc)).card := by
          congr 1; ext π; simp [Bc]
        rw [heq_bc]; exact hbC.trans (Nat.mul_le_mul_left _ (by
          rw [mul_assoc (Idist0 (r := r) (m := m) Hc v0c).card]
          have := Nat.mul_le_mul_right (m * r ^ (m - 1)) hIdc
          linarith))
      calc m * (Bc.card * (2 * (r * m).choose m))
          = Bc.card * (2 * ((r * m).choose m * m)) := by ring
        _ = ((r - 1) * m + 1) * (Bc.card * (2 * (r * m).choose (m - 1))) := by rw [← hrel]; ring
        _ ≤ ((r - 1) * m + 1) * (Parts.card * (m * ((2 * r * m) ^ (2 * a - 2) * r ^ (m - 1)))) := Nat.mul_le_mul_left _ hbC'
        _ = Parts.card * (((r - 1) * m + 1) * (m * ((2 * r * m) ^ (2 * a - 2) * r ^ (m - 1)))) := by ring
        _ ≤ Parts.card * (m * ((2 * r * m) ^ (2 * a - 1) * r ^ m)) := Nat.mul_le_mul_left _ hle_lhs
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hmul_b hm_pos
  have hc := (Finset.card_union_le BadH (TFE.biUnion badE)).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hTFE_le : TFE.card ≤ m := hE ▸ Finset.card_filter_le _ _
  calc (BadH ∪ TFE.biUnion badE).card * (2 * (r * m).choose m)
      ≤ BadH.card * (2 * (r * m).choose m) + ∑ e ∈ TFE, (badE e).card * (2 * (r * m).choose m) := by
          rw [← Finset.sum_mul]; exact (Nat.mul_le_mul_right _ hc).trans_eq (by ring)
    _ ≤ Parts.card * ((2 * r * m) ^ (2 * a - 1) * r ^ m) +
          ∑ _e ∈ TFE, Parts.card * ((2 * r * m) ^ (2 * a - 1) * r ^ m) :=
          Nat.add_le_add hbadH (Finset.sum_le_sum hbadE_le)
    _ = (TFE.card + 1) * (Parts.card * ((2 * r * m) ^ (2 * a - 1) * r ^ m)) := by simp; ring
    _ ≤ (m + 1) * (Parts.card * ((2 * r * m) ^ (2 * a - 1) * r ^ m)) := Nat.mul_le_mul_right _ (by omega)
    _ = Parts.card * ((m + 1) * (2 * r * m) ^ (2 * a - 1) * r ^ m) := by ring

private lemma exists_badRest_cyclic_loc {a r m : ℕ} (ha : 2 ≤ a) (hr : 1 ≤ r) (hm_pos : 1 ≤ m)
    [DecidablePred (IsBalancedCyclicPartition r m)]
    (H : SimpleGraph (Fin (2 * a))) [DecidableRel H.Adj]
    (hdeg : ∀ u, a ≤ H.degree u) (hE : H.edgeFinset.card = m) :
    ∃ BadRest : Finset (Fin (r * m) → Fin m),
      BadRest ⊆ Finset.univ.filter (IsBalancedCyclicPartition r m) ∧
      BadRest.card * (2 * (r * m).choose m) ≤
        (Finset.univ.filter (IsBalancedCyclicPartition r m)).card * ((m + 1) * (2 * r * m) ^ (2 * a - 1) * r ^ m) ∧
      (∀ π (hπ : IsBalancedCyclicPartition r m π), HasRainbow (cyclicColoring hm_pos π hπ) H → π ∈ BadRest) ∧
      (∀ π (hπ : IsBalancedCyclicPartition r m π) (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀),
        H.Adj u₀ v₀ → (∀ z, ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) → ∀ (heq : 2 * a = (2 * a - 1) + 1),
        HasRainbow (cyclicColoring hm_pos π hπ) (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne' heq hne)) →
        π ∈ BadRest) := by
  classical
  let Parts := Finset.univ.filter (IsBalancedCyclicPartition r m)
  let heq0 : 2 * a = (2 * a - 1) + 1 := by omega
  let BadH := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π, HasRainbow (cyclicColoring hm_pos π hπ) H)
  let TFE := H.edgeFinset.filter (fun e => ∀ z, ¬ (H.Adj e.out.1 z ∧ H.Adj e.out.2 z))
  let badE (e : Sym2 (Fin (2 * a))) : Finset (Fin (r * m) → Fin m) :=
    if he : e ∈ TFE then
      let u₀ := e.out.1; let v₀ := e.out.2
      have hne : u₀ ≠ v₀ := H.ne_of_adj (edge_out_adj (mem_filter.mp he).1)
      @Finset.filter _ (fun π => ∃ hπ : IsBalancedCyclicPartition r m π,
        HasRainbow (cyclicColoring hm_pos π hπ) (contractEdge (heq0 ▸ H) (heq0 ▸ u₀) (heq0 ▸ v₀) (castFin_ne' heq0 hne)))
        (Classical.decPred _) Parts
    else ∅
  have hraw := card_badRest_cyclic_loc ha hr hm_pos H hdeg hE
  refine ⟨BadH ∪ TFE.biUnion badE, ?_, ?_, ?_, ?_⟩
  · refine Finset.union_subset (Finset.filter_subset _ _) (Finset.biUnion_subset.mpr fun ed _ => ?_)
    dsimp only [badE]; by_cases hed : ed ∈ TFE
    · rw [dif_pos hed]; exact @Finset.filter_subset _ _ (Classical.decPred _) Parts
    · rw [dif_neg hed]; exact Finset.empty_subset _
  · refine le_trans (le_of_eq ?_) (hraw.trans (le_of_eq ?_))
    · congr 2; convert rfl; ext π; simp [Parts]
    · congr 2; convert rfl
  · intro π hπ hrH
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hπ⟩, hπ, hrH⟩)
  · intro π hπ u₀ v₀ hne hadj htf heq hrE
    have hed : s(u₀, v₀) ∈ TFE := mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, triFree_out H htf⟩
    refine mem_union_right _ (mem_biUnion.mpr ⟨s(u₀, v₀), hed, ?_⟩)
    dsimp only [badE]; rw [dif_pos hed]
    refine (@Finset.mem_filter _ _ (Classical.decPred _) Parts π).mpr ⟨mem_filter.mpr ⟨mem_univ _, hπ⟩, hπ, ?_⟩
    exact hasRainbow_contractEdge_cast_eq (cyclicColoring hm_pos π hπ) H hne
      (H.ne_of_adj (edge_out_adj (mem_filter.mp hed).1)) heq heq0 (Quot.out_eq s(u₀, v₀)).symm hrE

/-! ### Section 4: Prism Disproofs (`K_a □ K_2`: Cyclic `a ≥ 52`, Polygon odd `a ∈ {47, 49, 51}`) -/

private lemma card_edges_top_fin (k : ℕ) : (⊤ : SimpleGraph (Fin k)).edgeFinset.card = k * (k - 1) / 2 := by
  have hh := (⊤ : SimpleGraph (Fin k)).sum_degrees_eq_twice_card_edges
  have hd : ∀ u : Fin k, (⊤ : SimpleGraph (Fin k)).degree u = k - 1 := fun u => by
    rw [SimpleGraph.degree, show (⊤ : SimpleGraph (Fin k)).neighborFinset u = Finset.univ.erase u by ext w; simp,
        Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]
  simp_rw [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hh; omega

private lemma degree_top_fin {k : ℕ} (u : Fin k) : (⊤ : SimpleGraph (Fin k)).degree u = k - 1 := by
  rw [SimpleGraph.degree, show (⊤ : SimpleGraph (Fin k)).neighborFinset u = Finset.univ.erase u by ext w; simp,
      Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]

private lemma cyc_clique_ds_step {r_col m_col sub ub ub_prev ub_cur : ℕ}
    (hm : 1 ≤ m_col) (hr : 1 ≤ r_col) (hsub : 1 ≤ sub) (r : ℕ)
    (hprev : ∀ (h2 : 2 ≤ sub), (Idist0 (r := r_col) (m := m_col) (⊤ : SimpleGraph (Fin (sub - 1))) ⟨0, by omega⟩).card ≤ ub_prev)
    (hcur : (Idist0 (r := r_col) (m := m_col) (⊤ : SimpleGraph (Fin sub)) ⟨0, by omega⟩).card ≤ ub_cur)
    (hcheck :
      let Nmod := 2 * r_col * m_col + 1
      let f0 := sub * (sub - 1) / 2
      let f0_s := 2 * f0 + 1
      if r = 0 then (Nmod - f0_s) * ub_cur ≤ ub
      else
        let d_p := sub - 1
        let fsr := 2 * ((sub - 1) * (sub - 2) / 2) + 1
        let pc := fsr * (fsr - 1) + d_p * Nmod + 2 * d_p * fsr + (1 + Nat.gcd 3 Nmod) * d_p * d_p
        let np := sub * (sub - 1) / 2
        let den := r * (r + 1)
        let lhs := den * (Nmod - sub) + 2 * r * sub * sub
        let rhs := 2 * r * sub * f0_s
        rhs ≤ lhs ∧ (lhs - rhs) * ub_cur + 2 * np * pc * ub_prev ≤ den * ub) :
    (Idist0 (r := r_col) (m := m_col) (⊤ : SimpleGraph (Fin (sub + 1))) ⟨0, by omega⟩).card ≤ ub := by
  classical
  let Nmod := 2 * r_col * m_col + 1
  have : NeZero Nmod := ⟨by omega⟩
  let H := (⊤ : SimpleGraph (Fin (sub + 1)))
  let H₀ := (⊤ : SimpleGraph (Fin sub))
  let w : Fin (sub + 1) := Fin.last sub
  let f0 := sub * (sub - 1) / 2
  let f0_s := 2 * f0 + 1
  have hE0 : H₀.edgeFinset.card = f0 := card_edges_top_fin sub
  let I0 := Idist0 (r := r_col) (m := m_col) H₀ ⟨0, by omega⟩
  have hmap : (Idist0 (r := r_col) (m := m_col) H ⟨0, by omega⟩).card ≤
      ∑ f₀ ∈ I0, ((Finset.univ \ Finset.univ.image f₀).filter
        (fun x => ∀ i : Fin sub, x ∉ cyclicForbSet H₀ f₀ i)).card := by
    let Ext := I0.biUnion (fun f₀ =>
      ((Finset.univ \ Finset.univ.image f₀).filter
        (fun x => ∀ i : Fin sub, x ∉ cyclicForbSet H₀ f₀ i)).image (fun x => (f₀, x)))
    have hExt : Ext.card = ∑ f₀ ∈ I0, ((Finset.univ \ Finset.univ.image f₀).filter
        (fun x => ∀ i : Fin sub, x ∉ cyclicForbSet H₀ f₀ i)).card := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun _ _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro f₁ _ f₂ _ hne; exact Finset.disjoint_left.mpr fun ⟨_, _⟩ ha hb => by
          rcases mem_image.mp ha with ⟨_, _, ea⟩; rcases mem_image.mp hb with ⟨_, _, eb⟩
          exact hne ((Prod.mk.inj ea).1.trans (Prod.mk.inj eb).1.symm)
    rw [← hExt]
    refine Finset.card_le_card_of_injOn (fun f => (fun i => f (w.succAbove i), f w)) ?_ ?_
    · intro f hf; rcases (mem_filter.mp hf).2 with ⟨hf0, hfd⟩
      have hf0_in : (fun i => f (w.succAbove i)) ∈ I0 :=
        mem_filter.mpr ⟨mem_univ _, by change f (w.succAbove ⟨0, by omega⟩) = 0; rw [show w.succAbove ⟨0, by omega⟩ = ⟨0, by omega⟩ by simp [w, Fin.succAbove_last]]; exact hf0,
          hfd.1.comp Fin.succAbove_right_injective, fun u₁ v₁ u₂ v₂ h1 h2 hdist => by
            have hs := hfd.2 _ _ _ _ (Fin.succAbove_right_injective.ne h1) (Fin.succAbove_right_injective.ne h2) hdist
            rcases Sym2.eq_iff.mp hs with ⟨a, b⟩ | ⟨a, b⟩
            · rw [Fin.succAbove_right_injective a, Fin.succAbove_right_injective b]
            · rw [Fin.succAbove_right_injective a, Fin.succAbove_right_injective b, Sym2.eq_swap]⟩
      refine Finset.mem_coe.mpr (mem_biUnion.mpr ⟨_, hf0_in, mem_image.mpr ⟨f w,
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hm => by
          rcases mem_image.mp hm with ⟨i, _, hi⟩; exact Fin.succAbove_ne w i (hfd.1 hi)⟩,
        fun i hforb => by
          have hne_i : f w ≠ f (w.succAbove i) := fun h => Fin.succAbove_ne w i (hfd.1 h.symm)
          unfold cyclicForbSet at hforb
          rcases mem_image.mp ((mem_insert.mp hforb).resolve_left hne_i) with ⟨s, hs, hsub⟩
          have hd : ∃ e ∈ H₀.edgeFinset, absDist r_col m_col (f w) (f (w.succAbove i)) =
              absDist r_col m_col (f (w.succAbove e.out.1)) (f (w.succAbove e.out.2)) := by
            unfold cyclicDiffSet at hs
            rcases mem_union.mp hs with h | h <;> rcases mem_image.mp h with ⟨e, he, rfl⟩
            · exact ⟨e, he, (absDist_eq_iff _ _ _ _).mpr (Or.inl (by linear_combination -hsub))⟩
            · exact ⟨e, he, (absDist_eq_iff _ _ _ _).mpr (Or.inr (by linear_combination -hsub))⟩
          rcases hd with ⟨e, he, had⟩
          have hs_eq := hfd.2 _ _ _ _ (Fin.succAbove_right_injective.ne (edge_out_adj he)) (Fin.succAbove_ne w i).symm had.symm
          rcases Sym2.eq_iff.mp hs_eq with ⟨e1, _⟩ | ⟨_, e2⟩
          · exact Fin.succAbove_ne w e.out.1 e1
          · exact Fin.succAbove_ne w e.out.2 e2⟩, rfl⟩⟩)
    · intro f₁ _ f₂ _ heq; rcases Prod.mk.inj heq with ⟨hg, hw⟩
      funext u; by_cases hu : u = w
      · subst hu; exact hw
      · rcases Fin.exists_succAbove_eq hu with ⟨i, rfl⟩; exact congrFun hg i
  by_cases hr0 : r = 0
  · subst hr0; dsimp only at hcheck; rw [if_pos rfl] at hcheck
    refine hmap.trans (le_trans ?_ hcheck)
    let i0 : Fin sub := ⟨0, by omega⟩
    calc _ ≤ ∑ f₀ ∈ I0, (Finset.univ \ cyclicForbSet H₀ f₀ i0).card :=
            Finset.sum_le_sum fun f₀ _ => Finset.card_le_card fun x hx => by
              simp only [mem_filter, mem_sdiff, mem_univ, true_and] at hx ⊢; exact hx.2 i0
      _ = ∑ _f₀ ∈ I0, (Nmod - f0_s) := Finset.sum_congr rfl fun f₀ hf₀ => by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
                card_cyclicForbSet_eq H₀ (mem_filter.mp hf₀).2.2 i0, hE0]
      _ = (Nmod - f0_s) * I0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hcur
  · dsimp only at hcheck; rw [if_neg hr0] at hcheck
    rcases hcheck with ⟨hlin_ok, hds_ok⟩
    by_cases hsub1 : sub = 1
    · subst hsub1
      have hden_pos : 0 < r * (r + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hr0) (Nat.succ_pos r)
      have hle_ub : (Nmod - 1) * ub_cur ≤ ub := by
        have : r * (r + 1) * ((Nmod - 1) * ub_cur) ≤ r * (r + 1) * ub := by
          simpa [Nmod, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hds_ok
        exact Nat.le_of_mul_le_mul_left this hden_pos
      refine hmap.trans (le_trans ?_ hle_ub)
      calc _ ≤ ∑ f₀ ∈ I0, (Finset.univ \ Finset.univ.image f₀).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)
        _ = ∑ _f₀ ∈ I0, (Nmod - 1) := Finset.sum_congr rfl fun f₀ hf₀ => by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
                  Finset.card_image_of_injective _ (mem_filter.mp hf₀).2.2.1, Finset.card_univ, Fintype.card_fin]
        _ = (Nmod - 1) * I0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ (Nmod - 1) * ub_cur := Nat.mul_le_mul_left _ hcur
    have hsub2 : 2 ≤ sub := by omega
    let d_p := sub - 1
    let fsr := 2 * ((sub - 1) * (sub - 2) / 2) + 1
    let pc := fsr * (fsr - 1) + d_p * Nmod + 2 * d_p * fsr + (1 + Nat.gcd 3 Nmod) * d_p * d_p
    let np := sub * (sub - 1) / 2
    have hpair_total : ∑ f ∈ I0, ∑ p ∈ (Finset.univ : Finset (Fin sub)).offDiag,
        ((cyclicForbSet H₀ f p.1 ∩ cyclicForbSet H₀ f p.2) \ Finset.univ.image f).card ≤ 2 * np * pc * ub_prev := by
      rw [Finset.sum_comm]
      have hoff_c : (Finset.univ : Finset (Fin sub)).offDiag.card = 2 * np := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
        have hd : 2 ∣ sub * (sub - 1) := by
          cases Nat.even_or_odd sub with
          | inl he => rcases he with ⟨t, rfl⟩; exact ⟨t * (t + t - 1), by ring⟩
          | inr ho => rcases ho with ⟨t, rfl⟩; exact ⟨(2 * t + 1) * t, by rw [show 2 * t + 1 - 1 = 2 * t by omega]; ring⟩
        rw [Nat.mul_div_cancel' hd]
        cases sub with | zero => simp | succ t => simp [Nat.mul_succ]
      have hterm : ∀ p ∈ (Finset.univ : Finset (Fin sub)).offDiag,
          ∑ f ∈ I0, ((cyclicForbSet H₀ f p.1 ∩ cyclicForbSet H₀ f p.2) \ Finset.univ.image f).card ≤ pc * ub_prev := by
        intro p hp; rcases mem_offDiag.mp hp with ⟨_, _, hne⟩
        have hpick : ∃ (px qx : Fin sub), px ≠ ⟨0, by omega⟩ ∧ px ≠ qx ∧ s(px, qx) = s(p.1, p.2) := by
          by_cases h1 : p.1 = ⟨0, by omega⟩
          · exact ⟨p.2, p.1, h1 ▸ hne.symm, hne.symm, Sym2.eq_swap⟩
          · exact ⟨p.1, p.2, h1, hne, rfl⟩
        rcases hpick with ⟨px, qx, hpx0, hpxq, hseq⟩
        have heq_s : ∀ (f : Fin sub → ZMod Nmod), cyclicForbSet H₀ f p.1 ∩ cyclicForbSet H₀ f p.2 =
            cyclicForbSet H₀ f px ∩ cyclicForbSet H₀ f qx := fun f => by
          rcases Sym2.eq_iff.mp hseq with ⟨a, b⟩ | ⟨a, b⟩
          · rw [a, b]
          · rw [a, b, Finset.inter_comm]
        simp_rw [heq_s]
        have hcp : ∀ (n k : ℕ) (hn : n = k + 1) (hns : n = sub) (v0x px' qx' : Fin n) (h0 : px' ≠ v0x) (hq : px' ≠ qx'),
            ∑ f ∈ Idist0 (r := r_col) (m := m_col) (⊤ : SimpleGraph (Fin n)) v0x,
              ((cyclicForbSet (⊤ : SimpleGraph (Fin n)) f px' ∩ cyclicForbSet (⊤ : SimpleGraph (Fin n)) f qx') \ Finset.univ.image f).card ≤
            pc * ub_prev := by
          intro n k hn hns v0x px' qx' h0 hq
          subst hn
          have hraw := cyclic_restricted_pair_out_le hm hr (⊤ : SimpleGraph (Fin (k + 1))) v0x px' qx' h0 hq
          have hk_eq : k = sub - 1 := by omega
          have htop : delV (⊤ : SimpleGraph (Fin (k + 1))) px' = (⊤ : SimpleGraph (Fin k)) := by
            ext x y; change px'.succAbove x ≠ px'.succAbove y ↔ x ≠ y
            exact Fin.succAbove_right_injective.ne_iff
          have hId_eq : (Idist0 (r := r_col) (m := m_col) (delV (⊤ : SimpleGraph (Fin (k + 1))) px')
              (Classical.choose (Fin.exists_succAbove_eq h0.symm))).card =
              (Idist0 (r := r_col) (m := m_col) (⊤ : SimpleGraph (Fin (sub - 1))) ⟨0, by omega⟩).card := by
            rw [htop]
            let v0' := Classical.choose (Fin.exists_succAbove_eq h0.symm)
            subst hk_eq
            let σ : Equiv.Perm (Fin (sub - 1)) := Equiv.swap v0' ⟨0, by omega⟩
            refine Finset.card_bij (fun f _ => f ∘ σ) ?_ ?_ ?_
            · intro f hf; rcases (mem_filter.mp hf).2 with ⟨hf0, hfd⟩
              exact mem_filter.mpr ⟨mem_univ _, by change f (σ ⟨0, _⟩) = 0; dsimp only [σ]; rw [Equiv.swap_apply_right]; exact hf0,
                hfd.1.comp σ.injective, fun u₁ v₁ u₂ v₂ h1 h2 hd => by
                  rcases Sym2.eq_iff.mp (hfd.2 _ _ _ _ (σ.injective.ne h1) (σ.injective.ne h2) hd) with ⟨a, b⟩ | ⟨a, b⟩
                  · rw [σ.injective a, σ.injective b]
                  · rw [σ.injective a, σ.injective b, Sym2.eq_swap]⟩
            · intro f₁ _ f₂ _ h; funext u; simpa using congrFun h (σ.symm u)
            · intro g hg; rcases (mem_filter.mp hg).2 with ⟨hg0, hgd⟩
              refine ⟨g ∘ σ, mem_filter.mpr ⟨mem_univ _, by change g (σ v0') = 0; dsimp only [σ]; rw [Equiv.swap_apply_left]; exact hg0,
                hgd.1.comp σ.injective, fun u₁ v₁ u₂ v₂ h1 h2 hd => by
                  rcases Sym2.eq_iff.mp (hgd.2 _ _ _ _ (σ.injective.ne h1) (σ.injective.ne h2) hd) with ⟨a, b⟩ | ⟨a, b⟩
                  · rw [σ.injective a, σ.injective b]
                  · rw [σ.injective a, σ.injective b, Sym2.eq_swap]⟩, by funext u; exact congrArg g (Equiv.swap_apply_self _ _ u)⟩
          have hek : (⊤ : SimpleGraph (Fin (k + 1))).edgeFinset.card = f0 := by
            rw [card_edges_top_fin]; dsimp [f0]; rw [hns, hk_eq]
          have hdk : (⊤ : SimpleGraph (Fin (k + 1))).degree px' = d_p := by
            rw [degree_top_fin]; dsimp [d_p]; omega
          have hsub_e : f0 - d_p = (sub - 1) * (sub - 2) / 2 := by
            dsimp [f0, d_p]
            have hmul : sub * (sub - 1) = 2 * (sub - 1) + (sub - 1) * (sub - 2) := by
              rcases sub with _ | _ | t
              · omega
              · omega
              · change (t + 2) * (t + 1) = 2 * (t + 1) + (t + 1) * t; ring
            omega
          exact hraw.trans (by
            rw [hId_eq, hek, hdk, hsub_e]
            exact Nat.mul_le_mul_left pc (hprev hsub2))
        have hsub_eq : sub = (sub - 1) + 1 := by omega
        exact hcp sub (sub - 1) hsub_eq rfl ⟨0, by omega⟩ px qx hpx0 hpxq
      calc _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin sub)).offDiag, (pc * ub_prev) := Finset.sum_le_sum hterm
        _ = 2 * np * pc * ub_prev := by rw [Finset.sum_const, smul_eq_mul, hoff_c]; ring
    let den := r * (r + 1)
    have hden_pos : 0 < den := Nat.mul_pos (Nat.pos_of_ne_zero hr0) (Nat.succ_pos r)
    have hfilt_eq : ∀ f₀ : Fin sub → ZMod Nmod,
        ((Finset.univ \ Finset.univ.image f₀).filter (fun x => ∀ i ∈ (Finset.univ : Finset (Fin sub)), x ∉ cyclicForbSet H₀ f₀ i)).card =
        ((Finset.univ \ Finset.univ.image f₀).filter (fun x => ∀ i : Fin sub, x ∉ cyclicForbSet H₀ f₀ i)).card :=
      fun _ => by congr 1; ext x; simp
    have hds_sum := Finset.sum_le_sum (s := I0) fun f₀ _ =>
      card_avoid_restricted_ds (Finset.univ \ Finset.univ.image f₀) (Finset.univ : Finset (Fin sub)) (cyclicForbSet H₀ f₀) r
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.mem_univ, true_implies] at hds_sum
    have hU_sum : ∑ f₀ ∈ I0, (Finset.univ \ Finset.univ.image f₀).card = (Nmod - sub) * I0.card := by
      rw [Finset.sum_congr rfl fun f₀ hf₀ => by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
            Finset.card_image_of_injective _ (mem_filter.mp hf₀).2.2.1, Finset.card_univ, Fintype.card_fin],
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hpe : ∀ f₀ ∈ I0, ∑ p ∈ (Finset.univ : Finset (Fin sub)).offDiag,
        ((cyclicForbSet H₀ f₀ p.1 ∩ cyclicForbSet H₀ f₀ p.2) ∩ (Finset.univ \ Finset.univ.image f₀)).card =
        ∑ p ∈ (Finset.univ : Finset (Fin sub)).offDiag,
        ((cyclicForbSet H₀ f₀ p.1 ∩ cyclicForbSet H₀ f₀ p.2) \ Finset.univ.image f₀).card :=
      fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1; ext x; simp [mem_sdiff, mem_inter, and_assoc]
    rw [hU_sum, Finset.sum_congr rfl hpe, ← mul_assoc (r * (r + 1)) (Nmod - sub) I0.card] at hds_sum
    have hV0_total : ∑ f ∈ I0, ∑ i : Fin sub, (cyclicForbSet H₀ f i ∩ Finset.univ.image f).card ≤ sub * sub * I0.card := by
      calc _ ≤ ∑ _f ∈ I0, ∑ _i : Fin sub, sub := Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun i _ =>
              (Finset.card_le_card Finset.inter_subset_right).trans
                (Finset.card_image_le.trans_eq (by simp [Fintype.card_fin]))
        _ = sub * sub * I0.card := by
              simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]; ring
    have hpart_forb : (∑ f₀ ∈ I0, ∑ i : Fin sub, (cyclicForbSet H₀ f₀ i ∩ (Finset.univ \ Finset.univ.image f₀)).card) +
        (∑ f₀ ∈ I0, ∑ i : Fin sub, (cyclicForbSet H₀ f₀ i ∩ Finset.univ.image f₀).card) = sub * f0_s * I0.card := by
      rw [← Finset.sum_add_distrib]
      calc _ = ∑ f₀ ∈ I0, ∑ i : Fin sub, ((cyclicForbSet H₀ f₀ i ∩ (Finset.univ \ Finset.univ.image f₀)).card +
              (cyclicForbSet H₀ f₀ i ∩ Finset.univ.image f₀).card) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib.symm
        _ = ∑ _f₀ ∈ I0, ∑ _i : Fin sub, f0_s := Finset.sum_congr rfl fun f₀ hf₀ =>
              Finset.sum_congr rfl fun i _ => by
                rw [card_inter_compl_add_card_inter, card_cyclicForbSet_eq H₀ (mem_filter.mp hf₀).2.2 i, hE0]
        _ = sub * f0_s * I0.card := by
              simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]; ring
    have hfinal : den * (Idist0 (r := r_col) (m := m_col) H ⟨0, by omega⟩).card ≤ den * ub := by
      have h1 := Nat.mul_le_mul_left den hmap
      have hlin2 : den * (Idist0 (r := r_col) (m := m_col) H ⟨0, by omega⟩).card ≤
          (den * (Nmod - sub) + 2 * r * sub * sub - 2 * r * sub * f0_s) * I0.card + 2 * np * pc * ub_prev :=
        h1.trans (ds_lin_cancel hlin_ok hds_sum hpart_forb hV0_total hpair_total)
      exact hlin2.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ hcur) _).trans hds_ok)
    exact Nat.le_of_mul_le_mul_left hfinal hden_pos

/-- Compute the verified DS upper-bound sequence `[ub(1), ub(2), ..., ub(k)]` for Cyclic `K_k`. -/
def cycCliqueUBStep (Nmod sub ub_prev ub_cur r : ℕ) : ℕ :=
  let f0 := sub * (sub - 1) / 2
  let f0_s := 2 * f0 + 1
  if r = 0 then (Nmod - f0_s) * ub_cur
  else
    let d_p := sub - 1
    let fsr := 2 * ((sub - 1) * (sub - 2) / 2) + 1
    let pc := fsr * (fsr - 1) + d_p * Nmod + 2 * d_p * fsr + (1 + Nat.gcd 3 Nmod) * d_p * d_p
    let np := sub * (sub - 1) / 2
    let den := r * (r + 1)
    let lhs := den * (Nmod - sub) + 2 * r * sub * sub
    let rhs := 2 * r * sub * f0_s
    ceilDiv ((lhs - rhs) * ub_cur + 2 * np * pc * ub_prev) den

def cycCliqueUBAux (Nmod : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, ub_cur => ub_cur
  | r :: rs, sub, ub_prev, ub_cur =>
    let ub_next := cycCliqueUBStep Nmod sub ub_prev ub_cur r
    cycCliqueUBAux Nmod rs (sub + 1) ub_cur ub_next

def cycCliqueRValid (Nmod : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | r :: rs, sub =>
    let ok := if r = 0 then true
      else decide (2 * r * sub * (2 * (sub * (sub - 1) / 2) + 1) ≤ r * (r + 1) * (Nmod - sub) + 2 * r * sub * sub)
    ok && cycCliqueRValid Nmod rs (sub + 1)

private lemma cycCliqueUBAux_sound {r_col m_col : ℕ} (hm : 1 ≤ m_col) (hr : 1 ≤ r_col)
    (rlist : List ℕ) (sub ub_prev ub_cur : ℕ) (hsub : 1 ≤ sub)
    (hvalid : cycCliqueRValid (2 * r_col * m_col + 1) rlist sub = true)
    (hprev : ∀ (h2 : 2 ≤ sub), (Idist0 (r := r_col) (m := m_col) (⊤ : SimpleGraph (Fin (sub - 1))) ⟨0, by omega⟩).card ≤ ub_prev)
    (hcur : (Idist0 (r := r_col) (m := m_col) (⊤ : SimpleGraph (Fin sub)) ⟨0, by omega⟩).card ≤ ub_cur) :
    (Idist0 (r := r_col) (m := m_col) (⊤ : SimpleGraph (Fin (sub + rlist.length))) ⟨0, by omega⟩).card ≤
      cycCliqueUBAux (2 * r_col * m_col + 1) rlist sub ub_prev ub_cur := by
  induction rlist generalizing sub ub_prev ub_cur with
  | nil => simpa [cycCliqueUBAux] using hcur
  | cons r rs ih =>
    simp only [cycCliqueRValid, Bool.and_eq_true] at hvalid
    have hstep : (Idist0 (r := r_col) (m := m_col) (⊤ : SimpleGraph (Fin (sub + 1))) ⟨0, by omega⟩).card ≤
        cycCliqueUBStep (2 * r_col * m_col + 1) sub ub_prev ub_cur r := by
      refine cyc_clique_ds_step hm hr hsub r hprev hcur ?_
      by_cases hr0 : r = 0
      · subst hr0; simp [cycCliqueUBStep]
      · have hok : 2 * r * sub * (2 * (sub * (sub - 1) / 2) + 1) ≤
            r * (r + 1) * (2 * r_col * m_col + 1 - sub) + 2 * r * sub * sub := by
          simpa [hr0] using hvalid.1
        dsimp only; rw [if_neg hr0]; refine ⟨hok, ?_⟩
        have hden : 0 < r * (r + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hr0) (Nat.succ_pos r)
        dsimp only [cycCliqueUBStep]; rw [if_neg hr0]
        exact le_mul_ceilDiv hden
    have hres := ih (sub + 1) ub_cur (cycCliqueUBStep (2 * r_col * m_col + 1) sub ub_prev ub_cur r)
      (by omega) hvalid.2 (fun _ => hcur) hstep
    have hlen_eq : sub + 1 + rs.length = sub + (rs.length + 1) := by omega
    have hcast : ∀ (n1 n2 : ℕ) (he : n1 = n2) (h1 : 0 < n1) (h2 : 0 < n2),
        (Idist0 (r := r_col) (m := m_col) (⊤ : SimpleGraph (Fin n1)) ⟨0, h1⟩).card =
        (Idist0 (r := r_col) (m := m_col) (⊤ : SimpleGraph (Fin n2)) ⟨0, h2⟩).card := by
      intro n1 n2 he h1 h2; subst he; rfl
    exact (hcast _ _ hlen_eq (by omega) (by omega)).symm.trans_le hres

private lemma card_Idist0_K1 {r m : ℕ} :
    (Idist0 (r := r) (m := m) (⊤ : SimpleGraph (Fin 1)) ⟨0, by decide⟩).card ≤ 1 := by
  classical
  have hsub : Idist0 (r := r) (m := m) (⊤ : SimpleGraph (Fin 1)) ⟨0, by decide⟩ ⊆ {fun _ => 0} := by
    intro f hf; rw [mem_singleton]; funext u
    have hu : u = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp u.isLt)
    rw [hu]; exact (mem_filter.mp hf).2.1
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

def prismCycR_52 : List ℕ := [0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 7, 7, 8, 8, 8, 9, 9]

def prismPolyR_47 : List ℕ := [0, 30, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 6, 6, 6, 7, 7, 8, 8, 9]

def prismPolyR_49 : List ℕ := [0, 30, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9]

def prismPolyR_51 : List ℕ := [0, 30, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 7, 7]

def np36R_324_H : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 7]

def np36R_324_Hs : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 7]

def np36R_325_H : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 7]

def np36R_325_Hs : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 7]

def np36R_326_H : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 7]

def np36R_326_Hs : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 7]

def np36R_327_H : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 7]

def np36R_327_Hs : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 7]

def checkPrismCyc (a r : ℕ) (rlist : List ℕ) : Bool :=
  let m := a * a; let e := a * (a + 1) / 2; let Nmod := 2 * r * m + 1
  let ub := cycCliqueUBAux Nmod rlist 1 0 1
  decide (3 ≤ a ∧ 1 ≤ r ∧ rlist.length = a) &&
  cycCliqueRValid Nmod rlist 1 &&
  decide (2 * ub * (descProd m e * r ^ e) < 2 * (a + 1).factorial * descProd (r * m) e) &&
  decide (2 * (m + 1) * (2 * r * m) ^ (2 * a - 1) * r ^ m * descProd m m < 2 * descProd (r * m) m)

private lemma not_hasBalancedRainbowProperty_prism_cyc_of_check {a r : ℕ} {rlist : List ℕ}
    (hchk : checkPrismCyc a r rlist = true) :
    ¬ HasBalancedRainbowProperty (graphPrism a) := by
  classical
  unfold checkPrismCyc at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨ha3, hr1, hlen⟩, hval⟩, hk_ok⟩, hr_ok⟩
  let m := a * a; let e := a * (a + 1) / 2
  have hm1 : 1 ≤ m := by dsimp [m]; nlinarith
  have he1 : 1 ≤ e := by
    dsimp [e]
    have : 2 ≤ a * (a + 1) := by nlinarith
    omega
  have he_le : e ≤ m := by
    dsimp [e, m]
    have : a * (a + 1) ≤ 2 * (a * a) := by nlinarith
    omega
  have hId_raw := cycCliqueUBAux_sound (r_col := r) (m_col := m) hm1 hr1
    rlist 1 0 1 (by decide) hval (fun h => by omega) card_Idist0_K1
  have hId : (Idist0 (r := r) (m := m) (⊤ : SimpleGraph (Fin (a + 1))) ⟨0, by omega⟩).card ≤
      cycCliqueUBAux (2 * r * m + 1) rlist 1 0 1 := by
    have hcast : ∀ (n1 n2 : ℕ) (he : n1 = n2) (h1 : 0 < n1) (h2 : 0 < n2),
        (Idist0 (r := r) (m := m) (⊤ : SimpleGraph (Fin n1)) ⟨0, h1⟩).card =
        (Idist0 (r := r) (m := m) (⊤ : SimpleGraph (Fin n2)) ⟨0, h2⟩).card := by
      intro n1 n2 he h1 h2; subst he; rfl
    exact (hcast (a + 1) (1 + rlist.length) (by omega) (by omega) (by omega)).trans_le hId_raw
  let Parts := Finset.univ.filter (IsBalancedCyclicPartition r m)
  have hPpos := card_balancedCyclicPartitions_pos hm1 hr1
  let H := graphPrism a
  have hE : H.edgeFinset.card = m := card_edges_graphPrism a
  have hdeg : ∀ u, a ≤ H.degree u := fun u => le_of_eq (degree_graphPrism_loc a u).symm
  have hEK : (⊤ : SimpleGraph (Fin (a + 1))).edgeFinset.card = e := by
    rw [card_edges_top_fin]; dsimp [e]; simp [mul_comm]
  let BadK := Parts.filter (fun π => ∃ hπ, HasRainbow (cyclicColoring hm1 π hπ) (⊤ : SimpleGraph (Fin (a + 1))))
  have hΔK : ∃ v : Fin (a + 1), 2 ≤ ((⊤ : SimpleGraph (Fin (a + 1))).neighborFinset v).card :=
    ⟨⟨0, by omega⟩, by change 2 ≤ (⊤ : SimpleGraph (Fin (a + 1))).degree _; rw [degree_top_fin]; omega⟩
  have hbK := card_badParts_cyclic_le' hm1 hr1 he1 he_le
    (⊤ : SimpleGraph (Fin (a + 1))) ⟨0, by omega⟩ hEK hΔK (Finset.univ : Finset (Equiv.Perm (Fin (a + 1)))) (fun σ _ u v => σ.injective.ne_iff)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hbK
  have hbK' : BadK.card * (2 * (a + 1).factorial * (r * m).choose e) ≤
      Parts.card * (cycCliqueUBAux (2 * r * m + 1) rlist 1 0 1 * m.choose e * r ^ e) :=
    hbK.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hId)))
  rcases exists_badRest_cyclic_loc (a := a) (r := r) (m := m) (by omega) hr1 hm1 H hdeg hE with
    ⟨BadRest, hBR_sub, hbR, hBR_H, hBR_E⟩
  set dK := 2 * (a + 1).factorial * (r * m).choose e
  set dR := 2 * (r * m).choose m
  set nK := cycCliqueUBAux (2 * r * m + 1) rlist 1 0 1 * m.choose e * r ^ e
  set nR := (m + 1) * (2 * r * m) ^ (2 * a - 1) * r ^ m
  have hlt : (BadK ∪ BadRest).card < Parts.card := by
    have hk_ch := lt_choose_of_descProd_e he_le hr1 hk_ok
    have hr_ch := lt_choose_of_descProd_m hr1 hr_ok
    have hKn : 2 * nK < dK := by
      rw [show 2 * nK = 2 * cycCliqueUBAux (2 * r * m + 1) rlist 1 0 1 * m.choose e * r ^ e by dsimp only [nK]; ring]
      exact hk_ch
    have hRn : 2 * nR < dR := by
      rw [show 2 * nR = 2 * (m + 1) * (2 * r * m) ^ (2 * a - 1) * r ^ m by dsimp only [nR]; ring]
      exact hr_ch
    exact (Finset.card_union_le _ _).trans_lt (prism_cyc_card_lt hPpos hbK' hbR hKn hRn)
  have hpos : 0 < (Parts \ (BadK ∪ BadRest)).card := by
    have hs : BadK ∪ BadRest ⊆ Parts := Finset.union_subset (Finset.filter_subset _ _) hBR_sub
    have := Finset.card_sdiff_add_card_eq_card hs; omega
  rcases Finset.card_pos.mp hpos with ⟨π, hπ⟩
  rcases mem_sdiff.mp hπ with ⟨hπP, hπnB⟩
  have hπb := (mem_filter.mp hπP).2
  let c0 := cyclicColoring hm1 π hπb
  have hn_eq : 2 * r * m + 1 = H.edgeFinset.card * (2 * r) + 1 := by rw [hE]; ring
  rcases castBalancedColoring' hn_eq hE.symm rfl c0 with ⟨c0', hc0'⟩
  refine not_hasBalancedRainbowProperty_of_prism_base_loc (a := a) (t := 2 * r) (by omega) (by omega) c0'
    (fun hr => hπnB (mem_union_right _ (hBR_H π hπb ((hc0' H).mp hr))))
    (fun hr => hπnB (mem_union_left _ (mem_filter.mpr ⟨hπP, hπb, (hc0' (⊤ : SimpleGraph (Fin (a + 1)))).mp hr⟩))) ?_
  · intro u₀ v₀ hne hadj htf heq hr'
    exact hπnB (mem_union_right _ (hBR_E π hπb u₀ v₀ hne hadj htf heq ((hc0' _).mp hr')))

private lemma prismCyc52_ok : checkPrismCyc 52 6 prismCycR_52 = true := by decide +kernel

/-- **Cyclic Prism Disproof `K_{52} □ K_2`** (`v = 104, m = 2704, r = 6, N = 32449`). -/
theorem not_hasBalancedRainbowProperty_prism_52 :
    ¬ HasBalancedRainbowProperty (graphPrism 52) :=
  not_hasBalancedRainbowProperty_prism_cyc_of_check prismCyc52_ok

/-- **Cyclic Prism Disproof for all `a ≥ 52`**. -/
theorem not_hasBalancedRainbowProperty_prism_ge_52 (a : ℕ) (ha : 52 ≤ a) :
    ¬ HasBalancedRainbowProperty (graphPrism a) := by
  by_cases h52 : a = 52
  · subst h52; exact not_hasBalancedRainbowProperty_prism_52
  · exact not_hasBalancedRainbowProperty_prism_ge_53 a (by omega)

/-! #### Polygon Odd Prisms `a ∈ {47, 49, 51}` (sound `M * ub[a+1] + (a+1) * M * ub[a]`) -/

private lemma poly_clique_ds_step {M sub ub ub_prev ub_cur : ℕ} [NeZero M] (_hM : 1 ≤ M) (hodd : M % 2 = 1)
    (hsub : 1 ≤ sub) (r : ℕ)
    (hprev : ∀ (h2 : 2 ≤ sub), (IdistPolyFin0 M (⊤ : SimpleGraph (Fin (sub - 1))) ⟨0, by omega⟩).card ≤ ub_prev)
    (hcur : (IdistPolyFin0 M (⊤ : SimpleGraph (Fin sub)) ⟨0, by omega⟩).card ≤ ub_cur)
    (hcheck :
      let f0 := sub * (sub - 1) / 2
      if r = 0 then (M - f0) * ub_cur ≤ ub
      else
        let f0_r := (sub - 1) * (sub - 2) / 2
        let np := sub * (sub - 1) / 2
        let den := r * (r + 1)
        let lhs := den * (M - sub) + 2 * r * sub * sub
        let rhs := 2 * r * sub * f0
        rhs ≤ lhs ∧ (lhs - rhs) * ub_cur + 2 * np * f0_r * (f0 - 1) * ub_prev ≤ den * ub) :
    (IdistPolyFin0 M (⊤ : SimpleGraph (Fin (sub + 1))) ⟨0, by omega⟩).card ≤ ub := by
  classical
  let H := (⊤ : SimpleGraph (Fin (sub + 1)))
  let H₀ := (⊤ : SimpleGraph (Fin sub))
  let w : Fin (sub + 1) := Fin.last sub
  let f0 := sub * (sub - 1) / 2
  have hE0 : H₀.edgeFinset.card = f0 := card_edges_top_fin sub
  let I0 := IdistPolyFin0 M H₀ ⟨0, by omega⟩
  have hmap : (IdistPolyFin0 M H ⟨0, by omega⟩).card ≤
      ∑ f₀ ∈ I0, ((Finset.univ \ Finset.univ.image f₀).filter
        (fun x => ∀ i : Fin sub, x ∉ polyForbSet H₀ f₀ i)).card := by
    let Ext := I0.biUnion (fun f₀ =>
      ((Finset.univ \ Finset.univ.image f₀).filter
        (fun x => ∀ i : Fin sub, x ∉ polyForbSet H₀ f₀ i)).image (fun x => (f₀, x)))
    have hExt : Ext.card = ∑ f₀ ∈ I0, ((Finset.univ \ Finset.univ.image f₀).filter
        (fun x => ∀ i : Fin sub, x ∉ polyForbSet H₀ f₀ i)).card := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun _ _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro f₁ _ f₂ _ hne; exact Finset.disjoint_left.mpr fun ⟨_, _⟩ ha hb => by
          rcases mem_image.mp ha with ⟨_, _, ea⟩; rcases mem_image.mp hb with ⟨_, _, eb⟩
          exact hne ((Prod.mk.inj ea).1.trans (Prod.mk.inj eb).1.symm)
    rw [← hExt]
    refine Finset.card_le_card_of_injOn (fun f => (fun i => f (w.succAbove i), f w)) ?_ ?_
    · intro f hf; rcases (mem_filter.mp hf).2 with ⟨hf0, hfd⟩
      have hf0_in : (fun i => f (w.succAbove i)) ∈ I0 :=
        mem_filter.mpr ⟨mem_univ _, by change f (w.succAbove ⟨0, by omega⟩) = 0; rw [show w.succAbove ⟨0, by omega⟩ = ⟨0, by omega⟩ by simp [w, Fin.succAbove_last]]; exact hf0,
          hfd.1.comp Fin.succAbove_right_injective, fun u₁ v₁ u₂ v₂ h1 h2 hs => by
            have he := hfd.2 _ _ _ _ (Fin.succAbove_right_injective.ne h1) (Fin.succAbove_right_injective.ne h2) hs
            rcases Sym2.eq_iff.mp he with ⟨a, b⟩ | ⟨a, b⟩
            · rw [Fin.succAbove_right_injective a, Fin.succAbove_right_injective b]
            · rw [Fin.succAbove_right_injective a, Fin.succAbove_right_injective b, Sym2.eq_swap]⟩
      refine Finset.mem_coe.mpr (mem_biUnion.mpr ⟨_, hf0_in, mem_image.mpr ⟨f w,
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hm => by
          rcases mem_image.mp hm with ⟨i, _, hi⟩; exact Fin.succAbove_ne w i (hfd.1 hi)⟩,
        fun i hforb => by
          rcases mem_image.mp hforb with ⟨s, hs, hsub⟩
          rcases mem_image.mp hs with ⟨e, he, rfl⟩
          induction e using Sym2.ind with
          | _ u v =>
            simp only [edgeSum_mk] at hsub
            have heq := hfd.2 _ _ _ _ (Fin.succAbove_right_injective.ne (SimpleGraph.mem_edgeFinset.mp he))
              (Fin.succAbove_ne w i).symm (by linear_combination hsub)
            rcases Sym2.eq_iff.mp heq with ⟨e1, _⟩ | ⟨_, e2⟩
            · exact Fin.succAbove_ne w u e1
            · exact Fin.succAbove_ne w v e2⟩, rfl⟩⟩)
    · intro f₁ _ f₂ _ heq; rcases Prod.mk.inj heq with ⟨hg, hw⟩
      funext u; by_cases hu : u = w
      · subst hu; exact hw
      · rcases Fin.exists_succAbove_eq hu with ⟨i, rfl⟩; exact congrFun hg i
  by_cases hr0 : r = 0
  · subst hr0; dsimp only at hcheck; rw [if_pos rfl] at hcheck
    refine hmap.trans (le_trans ?_ hcheck)
    let i0 : Fin sub := ⟨0, by omega⟩
    calc _ ≤ ∑ f₀ ∈ I0, (Finset.univ \ polyForbSet H₀ f₀ i0).card :=
            Finset.sum_le_sum fun f₀ _ => Finset.card_le_card fun x hx => by
              simp only [mem_filter, mem_sdiff, mem_univ, true_and] at hx ⊢; exact hx.2 i0
      _ = ∑ _f₀ ∈ I0, (M - f0) := Finset.sum_congr rfl fun f₀ hf₀ => by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
                card_polyForbSet_eq H₀ (mem_filter.mp hf₀).2.2 i0, hE0]
      _ = (M - f0) * I0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hcur
  · dsimp only at hcheck; rw [if_neg hr0] at hcheck
    rcases hcheck with ⟨hlin_ok, hds_ok⟩
    by_cases hsub1 : sub = 1
    · subst hsub1
      have hden_pos : 0 < r * (r + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hr0) (Nat.succ_pos r)
      have hle_ub : (M - 1) * ub_cur ≤ ub := by
        have hle : r * (r + 1) * ((M - 1) * ub_cur) ≤
            (r * (r + 1) * (M - 1) + 2 * r * 1 * 1 - 2 * r * 1 * (1 * (1 - 1) / 2)) * ub_cur +
              2 * (1 * (1 - 1) / 2) * ((1 - 1) * (1 - 2) / 2) * (1 * (1 - 1) / 2 - 1) * ub_prev := by
          simp only [Nat.sub_self, mul_zero, Nat.zero_div, Nat.sub_zero, add_zero, zero_mul]
          calc r * (r + 1) * ((M - 1) * ub_cur)
              = r * (r + 1) * (M - 1) * ub_cur := by ring
            _ ≤ (r * (r + 1) * (M - 1) + 2 * r * 1 * 1) * ub_cur := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        exact Nat.le_of_mul_le_mul_left (hle.trans hds_ok) hden_pos
      refine hmap.trans (le_trans ?_ hle_ub)
      calc _ ≤ ∑ f₀ ∈ I0, (Finset.univ \ Finset.univ.image f₀).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)
        _ = ∑ _f₀ ∈ I0, (M - 1) := Finset.sum_congr rfl fun f₀ hf₀ => by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
                  Finset.card_image_of_injective _ (mem_filter.mp hf₀).2.2.1, Finset.card_univ, Fintype.card_fin]
        _ = (M - 1) * I0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ (M - 1) * ub_cur := Nat.mul_le_mul_left _ hcur
    have hsub2 : 2 ≤ sub := by omega
    let f0_r := (sub - 1) * (sub - 2) / 2
    let np := sub * (sub - 1) / 2
    have hpair_total : ∑ f ∈ I0, ∑ p ∈ (Finset.univ : Finset (Fin sub)).offDiag,
        ((polyForbSet H₀ f p.1 ∩ polyForbSet H₀ f p.2) \ Finset.univ.image f).card ≤
        2 * np * f0_r * (f0 - 1) * ub_prev := by
      rw [Finset.sum_comm]
      have hoff_c : (Finset.univ : Finset (Fin sub)).offDiag.card = 2 * np := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
        have hd : 2 ∣ sub * (sub - 1) := by
          cases Nat.even_or_odd sub with
          | inl he => rcases he with ⟨t, rfl⟩; exact ⟨t * (t + t - 1), by ring⟩
          | inr ho => rcases ho with ⟨t, rfl⟩; exact ⟨(2 * t + 1) * t, by rw [show 2 * t + 1 - 1 = 2 * t by omega]; ring⟩
        rw [Nat.mul_div_cancel' hd]
        cases sub with | zero => simp | succ t => simp [Nat.mul_succ]
      have hterm : ∀ p ∈ (Finset.univ : Finset (Fin sub)).offDiag,
          ∑ f ∈ I0, ((polyForbSet H₀ f p.1 ∩ polyForbSet H₀ f p.2) \ Finset.univ.image f).card ≤
          f0_r * (f0 - 1) * ub_prev := by
        intro p hp; rcases mem_offDiag.mp hp with ⟨_, _, hne⟩
        have hpick : ∃ (px qx : Fin sub), px ≠ ⟨0, by omega⟩ ∧ px ≠ qx ∧ s(px, qx) = s(p.1, p.2) := by
          by_cases h1 : p.1 = ⟨0, by omega⟩
          · exact ⟨p.2, p.1, h1 ▸ hne.symm, hne.symm, Sym2.eq_swap⟩
          · exact ⟨p.1, p.2, h1, hne, rfl⟩
        rcases hpick with ⟨px, qx, hpx0, hpxq, hseq⟩
        have heq_s : ∀ (f : Fin sub → ZMod M), polyForbSet H₀ f p.1 ∩ polyForbSet H₀ f p.2 =
            polyForbSet H₀ f px ∩ polyForbSet H₀ f qx := fun f => by
          rcases Sym2.eq_iff.mp hseq with ⟨a, b⟩ | ⟨a, b⟩
          · rw [a, b]
          · rw [a, b, Finset.inter_comm]
        simp_rw [heq_s]
        have hcp : ∀ (n k : ℕ) (hn : n = k + 1) (hns : n = sub) (v0x px' qx' : Fin n) (h0 : px' ≠ v0x) (hq : px' ≠ qx'),
            ∑ f ∈ IdistPolyFin0 M (⊤ : SimpleGraph (Fin n)) v0x,
              ((polyForbSet (⊤ : SimpleGraph (Fin n)) f px' ∩ polyForbSet (⊤ : SimpleGraph (Fin n)) f qx') \ Finset.univ.image f).card ≤
            f0_r * (f0 - 1) * ub_prev := by
          intro n k hn hns v0x px' qx' h0 hq; subst hn
          have hraw := poly_restricted_pair_out_le hodd (⊤ : SimpleGraph (Fin (k + 1))) v0x px' qx' h0 hq
          have hk_eq : k = sub - 1 := by omega
          have htop : delV (⊤ : SimpleGraph (Fin (k + 1))) px' = (⊤ : SimpleGraph (Fin k)) := by
            ext x y; change px'.succAbove x ≠ px'.succAbove y ↔ x ≠ y
            exact Fin.succAbove_right_injective.ne_iff
          have hId_eq : (IdistPolyFin0 M (delV (⊤ : SimpleGraph (Fin (k + 1))) px')
              (Classical.choose (Fin.exists_succAbove_eq h0.symm))).card =
              (IdistPolyFin0 M (⊤ : SimpleGraph (Fin (sub - 1))) ⟨0, by omega⟩).card := by
            rw [htop]
            let v0' := Classical.choose (Fin.exists_succAbove_eq h0.symm)
            subst hk_eq
            let σ : Equiv.Perm (Fin (sub - 1)) := Equiv.swap v0' ⟨0, by omega⟩
            refine Finset.card_bij (fun f _ => f ∘ σ) ?_ ?_ ?_
            · intro f hf; rcases (mem_filter.mp hf).2 with ⟨hf0, hfd⟩
              exact mem_filter.mpr ⟨mem_univ _, by change f (σ ⟨0, _⟩) = 0; dsimp only [σ]; rw [Equiv.swap_apply_right]; exact hf0,
                hfd.1.comp σ.injective, fun u₁ v₁ u₂ v₂ h1 h2 hs => by
                  rcases Sym2.eq_iff.mp (hfd.2 _ _ _ _ (σ.injective.ne h1) (σ.injective.ne h2) hs) with ⟨a, b⟩ | ⟨a, b⟩
                  · rw [σ.injective a, σ.injective b]
                  · rw [σ.injective a, σ.injective b, Sym2.eq_swap]⟩
            · intro f₁ _ f₂ _ h; funext u; simpa using congrFun h (σ.symm u)
            · intro g hg; rcases (mem_filter.mp hg).2 with ⟨hg0, hgd⟩
              refine ⟨g ∘ σ, mem_filter.mpr ⟨mem_univ _, by change g (σ v0') = 0; dsimp only [σ]; rw [Equiv.swap_apply_left]; exact hg0,
                hgd.1.comp σ.injective, fun u₁ v₁ u₂ v₂ h1 h2 hs => by
                  rcases Sym2.eq_iff.mp (hgd.2 _ _ _ _ (σ.injective.ne h1) (σ.injective.ne h2) hs) with ⟨a, b⟩ | ⟨a, b⟩
                  · rw [σ.injective a, σ.injective b]
                  · rw [σ.injective a, σ.injective b, Sym2.eq_swap]⟩, by funext u; exact congrArg g (Equiv.swap_apply_self _ _ u)⟩
          have hek : (⊤ : SimpleGraph (Fin (k + 1))).edgeFinset.card = f0 := by
            rw [card_edges_top_fin]; dsimp [f0]; rw [hns, hk_eq]
          have hsub_e : f0 - (⊤ : SimpleGraph (Fin (k + 1))).degree px' = f0_r := by
            rw [degree_top_fin]; dsimp [f0, f0_r]
            have hmul : sub * (sub - 1) = 2 * (sub - 1) + (sub - 1) * (sub - 2) := by
              rcases sub with _ | _ | t
              · omega
              · omega
              · change (t + 2) * (t + 1) = 2 * (t + 1) + (t + 1) * t; ring
            omega
          exact hraw.trans (by rw [hId_eq, hek, hsub_e]; exact Nat.mul_le_mul_left _ (hprev hsub2))
        exact hcp sub (sub - 1) (by omega) rfl ⟨0, by omega⟩ px qx hpx0 hpxq
      calc _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin sub)).offDiag, (f0_r * (f0 - 1) * ub_prev) := Finset.sum_le_sum hterm
        _ = 2 * np * f0_r * (f0 - 1) * ub_prev := by rw [Finset.sum_const, smul_eq_mul, hoff_c]; ring
    let den := r * (r + 1)
    have hden_pos : 0 < den := Nat.mul_pos (Nat.pos_of_ne_zero hr0) (Nat.succ_pos r)
    have hfilt_eq : ∀ f₀ : Fin sub → ZMod M,
        ((Finset.univ \ Finset.univ.image f₀).filter (fun x => ∀ i ∈ (Finset.univ : Finset (Fin sub)), x ∉ polyForbSet H₀ f₀ i)).card =
        ((Finset.univ \ Finset.univ.image f₀).filter (fun x => ∀ i : Fin sub, x ∉ polyForbSet H₀ f₀ i)).card :=
      fun _ => by congr 1; ext x; simp
    have hds_sum := Finset.sum_le_sum (s := I0) fun f₀ _ =>
      card_avoid_restricted_ds (Finset.univ \ Finset.univ.image f₀) (Finset.univ : Finset (Fin sub)) (polyForbSet H₀ f₀) r
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.mem_univ, true_implies] at hds_sum
    have hU_sum : ∑ f₀ ∈ I0, (Finset.univ \ Finset.univ.image f₀).card = (M - sub) * I0.card := by
      rw [Finset.sum_congr rfl fun f₀ hf₀ => by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
            Finset.card_image_of_injective _ (mem_filter.mp hf₀).2.2.1, Finset.card_univ, Fintype.card_fin],
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hpe : ∀ f₀ ∈ I0, ∑ p ∈ (Finset.univ : Finset (Fin sub)).offDiag,
        ((polyForbSet H₀ f₀ p.1 ∩ polyForbSet H₀ f₀ p.2) ∩ (Finset.univ \ Finset.univ.image f₀)).card =
        ∑ p ∈ (Finset.univ : Finset (Fin sub)).offDiag,
        ((polyForbSet H₀ f₀ p.1 ∩ polyForbSet H₀ f₀ p.2) \ Finset.univ.image f₀).card :=
      fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1; ext x; simp [mem_sdiff, mem_inter, and_assoc]
    rw [hU_sum, Finset.sum_congr rfl hpe, ← mul_assoc (r * (r + 1)) (M - sub) I0.card] at hds_sum
    have hV0_total : ∑ f ∈ I0, ∑ i : Fin sub, (polyForbSet H₀ f i ∩ Finset.univ.image f).card ≤ sub * sub * I0.card := by
      calc _ ≤ ∑ _f ∈ I0, ∑ _i : Fin sub, sub := Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun i _ =>
              (Finset.card_le_card Finset.inter_subset_right).trans
                (Finset.card_image_le.trans_eq (by simp [Fintype.card_fin]))
        _ = sub * sub * I0.card := by
              simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]; ring
    have hpart_forb : (∑ f₀ ∈ I0, ∑ i : Fin sub, (polyForbSet H₀ f₀ i ∩ (Finset.univ \ Finset.univ.image f₀)).card) +
        (∑ f₀ ∈ I0, ∑ i : Fin sub, (polyForbSet H₀ f₀ i ∩ Finset.univ.image f₀).card) = sub * f0 * I0.card := by
      rw [← Finset.sum_add_distrib]
      calc _ = ∑ f₀ ∈ I0, ∑ i : Fin sub, ((polyForbSet H₀ f₀ i ∩ (Finset.univ \ Finset.univ.image f₀)).card +
              (polyForbSet H₀ f₀ i ∩ Finset.univ.image f₀).card) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib.symm
        _ = ∑ _f₀ ∈ I0, ∑ _i : Fin sub, f0 := Finset.sum_congr rfl fun f₀ hf₀ =>
              Finset.sum_congr rfl fun i _ => by
                rw [card_inter_compl_add_card_inter, card_polyForbSet_eq H₀ (mem_filter.mp hf₀).2.2 i, hE0]
        _ = sub * f0 * I0.card := by
              simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]; ring
    have hfinal : den * (IdistPolyFin0 M H ⟨0, by omega⟩).card ≤ den * ub := by
      have h1 := Nat.mul_le_mul_left den hmap
      have hlin2 : den * (IdistPolyFin0 M H ⟨0, by omega⟩).card ≤
          (den * (M - sub) + 2 * r * sub * sub - 2 * r * sub * f0) * I0.card + 2 * np * f0_r * (f0 - 1) * ub_prev :=
        h1.trans (ds_lin_cancel hlin_ok hds_sum hpart_forb hV0_total hpair_total)
      exact hlin2.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ hcur) _).trans hds_ok)
    exact Nat.le_of_mul_le_mul_left hfinal hden_pos

def polyCliqueUBStep (M sub ub_prev ub_cur r : ℕ) : ℕ :=
  let f0 := sub * (sub - 1) / 2
  if r = 0 then (M - f0) * ub_cur
  else
    let f0_r := (sub - 1) * (sub - 2) / 2
    let np := sub * (sub - 1) / 2
    let den := r * (r + 1)
    let lhs := den * (M - sub) + 2 * r * sub * sub
    let rhs := 2 * r * sub * f0
    ceilDiv ((lhs - rhs) * ub_cur + 2 * np * f0_r * (f0 - 1) * ub_prev) den

def polyCliqueUBPair (M : ℕ) : List ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ)
  | [], _, ub_prev, ub_cur => (ub_prev, ub_cur)
  | r :: rs, sub, ub_prev, ub_cur =>
    polyCliqueUBPair M rs (sub + 1) ub_cur (polyCliqueUBStep M sub ub_prev ub_cur r)

def polyCliqueRValid (M : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | r :: rs, sub =>
    let ok := if r = 0 then true
      else decide (2 * r * sub * (sub * (sub - 1) / 2) ≤ r * (r + 1) * (M - sub) + 2 * r * sub * sub)
    ok && polyCliqueRValid M rs (sub + 1)

private lemma polyCliqueUBPair_sound {M : ℕ} [NeZero M] (hM : 1 ≤ M) (hodd : M % 2 = 1)
    (rlist : List ℕ) (sub ub_prev ub_cur : ℕ) (hsub : 1 ≤ sub) (hlen2 : 2 ≤ sub + rlist.length)
    (hvalid : polyCliqueRValid M rlist sub = true)
    (hprev : ∀ (h2 : 2 ≤ sub), (IdistPolyFin0 M (⊤ : SimpleGraph (Fin (sub - 1))) ⟨0, by omega⟩).card ≤ ub_prev)
    (hcur : (IdistPolyFin0 M (⊤ : SimpleGraph (Fin sub)) ⟨0, by omega⟩).card ≤ ub_cur) :
    (IdistPolyFin0 M (⊤ : SimpleGraph (Fin (sub + rlist.length - 1))) ⟨0, by omega⟩).card ≤
      (polyCliqueUBPair M rlist sub ub_prev ub_cur).1 ∧
    (IdistPolyFin0 M (⊤ : SimpleGraph (Fin (sub + rlist.length))) ⟨0, by omega⟩).card ≤
      (polyCliqueUBPair M rlist sub ub_prev ub_cur).2 := by
  induction rlist generalizing sub ub_prev ub_cur with
  | nil =>
    simp only [List.length_nil, add_zero, polyCliqueUBPair] at hlen2 ⊢
    exact ⟨hprev hlen2, hcur⟩
  | cons r rs ih =>
    simp only [polyCliqueRValid, Bool.and_eq_true] at hvalid
    have hstep : (IdistPolyFin0 M (⊤ : SimpleGraph (Fin (sub + 1))) ⟨0, by omega⟩).card ≤
        polyCliqueUBStep M sub ub_prev ub_cur r := by
      refine poly_clique_ds_step hM hodd hsub r hprev hcur ?_
      by_cases hr0 : r = 0
      · subst hr0; simp [polyCliqueUBStep]
      · have hok : 2 * r * sub * (sub * (sub - 1) / 2) ≤ r * (r + 1) * (M - sub) + 2 * r * sub * sub := by
          simpa [hr0] using hvalid.1
        dsimp only; rw [if_neg hr0]; refine ⟨hok, ?_⟩
        have hden : 0 < r * (r + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hr0) (Nat.succ_pos r)
        dsimp only [polyCliqueUBStep]; rw [if_neg hr0]
        exact le_mul_ceilDiv hden
    have hres := ih (sub + 1) ub_cur (polyCliqueUBStep M sub ub_prev ub_cur r) (by omega)
      (by simp only [List.length_cons] at hlen2; omega) hvalid.2 (fun _ => hcur) hstep
    have hcast : ∀ (n1 n2 : ℕ) (he : n1 = n2) (h1 : 0 < n1) (h2 : 0 < n2),
        (IdistPolyFin0 M (⊤ : SimpleGraph (Fin n1)) ⟨0, h1⟩).card =
        (IdistPolyFin0 M (⊤ : SimpleGraph (Fin n2)) ⟨0, h2⟩).card := by
      intro _ _ he _ _; subst he; rfl
    have heq1 : sub + (r :: rs).length - 1 = sub + 1 + rs.length - 1 := by simp [List.length_cons]
    have heq2 : sub + (r :: rs).length = sub + 1 + rs.length := by simp [List.length_cons]; omega
    exact ⟨(hcast _ _ heq1 (by omega) (by omega)).trans_le hres.1,
           (hcast _ _ heq2 (by omega) (by omega)).trans_le hres.2⟩

private lemma card_IdistPolyFin0_K1 {M : ℕ} [NeZero M] :
    (IdistPolyFin0 M (⊤ : SimpleGraph (Fin 1)) ⟨0, by decide⟩).card ≤ 1 := by
  classical
  have hsub : IdistPolyFin0 M (⊤ : SimpleGraph (Fin 1)) ⟨0, by decide⟩ ⊆ {fun _ => 0} := by
    intro f hf; rw [mem_singleton]; funext u
    have hu : u = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp u.isLt)
    rw [hu]; exact (mem_filter.mp hf).2.1
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

private lemma exists_aut_graphPrism {a : ℕ} (ha : 1 ≤ a) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (2 * a))),
      2 * a.factorial ≤ AutSet.card ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (2 * a), (graphPrism a).Adj (σ u) (σ v) ↔ (graphPrism a).Adj u v := by
  let mkσ (p : Bool × Equiv.Perm (Fin a)) : Equiv.Perm (Fin (2 * a)) :=
    { toFun := fun u =>
        if hu : u.val < a then ⟨(p.2 ⟨u.val, hu⟩).val + (if p.1 then a else 0), by have := (p.2 ⟨u.val, hu⟩).isLt; split_ifs <;> omega⟩
        else ⟨(p.2 ⟨u.val - a, by have := u.isLt; omega⟩).val + (if p.1 then 0 else a), by have := (p.2 ⟨u.val - a, by have := u.isLt; omega⟩).isLt; split_ifs <;> omega⟩
      invFun := fun u =>
        if hu : u.val < a then ⟨(p.2.symm ⟨u.val, hu⟩).val + (if p.1 then a else 0), by have := (p.2.symm ⟨u.val, hu⟩).isLt; split_ifs <;> omega⟩
        else ⟨(p.2.symm ⟨u.val - a, by have := u.isLt; omega⟩).val + (if p.1 then 0 else a), by have := (p.2.symm ⟨u.val - a, by have := u.isLt; omega⟩).isLt; split_ifs <;> omega⟩
      left_inv := fun u => by
        apply Fin.ext; cases p.1 <;> by_cases hu : u.val < a
        · simp [hu, (p.2 ⟨u.val, hu⟩).isLt]
        · have h1 := (p.2 ⟨u.val - a, by have := u.isLt; omega⟩).isLt
          have h2 : ¬ ((p.2 ⟨u.val - a, by have := u.isLt; omega⟩).val + a < a) := by omega
          simp [hu, h2]; omega
        · have h1 := (p.2 ⟨u.val, hu⟩).isLt
          have h2 : ¬ ((p.2 ⟨u.val, hu⟩).val + a < a) := by omega
          simp [hu, h2]
        · have h1 := (p.2 ⟨u.val - a, by have := u.isLt; omega⟩).isLt
          simp [hu, h1]; omega
      right_inv := fun u => by
        apply Fin.ext; cases p.1 <;> by_cases hu : u.val < a
        · simp [hu, (p.2.symm ⟨u.val, hu⟩).isLt]
        · have h1 := (p.2.symm ⟨u.val - a, by have := u.isLt; omega⟩).isLt
          have h2 : ¬ ((p.2.symm ⟨u.val - a, by have := u.isLt; omega⟩).val + a < a) := by omega
          simp [hu, h2]; omega
        · have h1 := (p.2.symm ⟨u.val, hu⟩).isLt
          have h2 : ¬ ((p.2.symm ⟨u.val, hu⟩).val + a < a) := by omega
          simp [hu, h2]
        · have h1 := (p.2.symm ⟨u.val - a, by have := u.isLt; omega⟩).isLt
          simp [hu, h1]; omega }
  let AutSet := (Finset.univ : Finset (Bool × Equiv.Perm (Fin a))).image mkσ
  refine ⟨AutSet, ?_, ?_⟩
  · have hinj : Function.Injective mkσ := fun ⟨b1, s1⟩ ⟨b2, s2⟩ heq => by
      have hb : b1 = b2 := by
        have h0 := congrArg Fin.val (congrArg (fun σ => σ ⟨0, by omega⟩) heq)
        simp only [mkσ, Equiv.coe_fn_mk, show 0 < a by omega, ↓reduceDIte] at h0
        have l1 := (s1 ⟨0, by omega⟩).isLt; have l2 := (s2 ⟨0, by omega⟩).isLt
        cases b1 <;> cases b2
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h0; omega
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h0; omega
        · rfl
      subst hb; refine Prod.ext rfl (Equiv.ext fun i => Fin.ext ?_)
      have hi := congrArg Fin.val (congrArg (fun σ => σ ⟨i.val, by have := i.isLt; omega⟩) heq)
      simp only [mkσ, Equiv.coe_fn_mk, i.isLt, ↓reduceDIte] at hi
      cases b1 <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero, add_left_inj] at hi <;> exact hi
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_perm, Fintype.card_fin]
  · intro σ hσ u v; rcases mem_image.mp hσ with ⟨⟨b, s⟩, _, rfl⟩
    change (mkσ (b, s) u ≠ mkσ (b, s) v ∧ _) ↔ (u ≠ v ∧ _)
    refine and_congr (mkσ (b, s)).injective.ne_iff ?_
    have hside : ∀ x : Fin (2 * a), ((mkσ (b, s) x).val < a) = (if b then ¬ (x.val < a) else x.val < a) := fun x => by
      dsimp [mkσ]; cases b <;> by_cases hx : x.val < a
      · simp [hx, (s ⟨x.val, hx⟩).isLt]
      · have := (s ⟨x.val - a, by have := x.isLt; omega⟩).isLt; simp [hx]
      · have := (s ⟨x.val, hx⟩).isLt; simp [hx]
      · have := (s ⟨x.val - a, by have := x.isLt; omega⟩).isLt; simp [hx]
    have hidx : ∀ x : Fin (2 * a), (mkσ (b, s) x).val % a = (s ⟨x.val % a, Nat.mod_lt _ (by have := x.isLt; omega)⟩).val := fun x => by
      dsimp [mkσ]; by_cases hx : x.val < a
      · have hmod : x.val % a = x.val := Nat.mod_eq_of_lt hx
        have hl := (s ⟨x.val, hx⟩).isLt
        cases b <;> simp [hx, hmod, Nat.mod_eq_of_lt hl]
      · have hlt : x.val - a < a := by have := x.isLt; omega
        have hmod : x.val % a = x.val - a := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt]
        have hl := (s ⟨x.val - a, hlt⟩).isLt
        have hfin : (⟨x.val % a, Nat.mod_lt _ (by have := x.isLt; omega)⟩ : Fin a) = ⟨x.val - a, hlt⟩ := Fin.ext hmod
        rw [hfin]; simp only [hx, ↓reduceDIte]
        cases b
        · simp [Nat.add_mod_right, Nat.mod_eq_of_lt hl]
        · simp [Nat.mod_eq_of_lt hl]
    have h1 : ((mkσ (b, s) u).val < a) = ((mkσ (b, s) v).val < a) ↔ (u.val < a) = (v.val < a) := by
      rw [hside u, hside v]; cases b <;> by_cases hu : u.val < a <;> by_cases hv : v.val < a <;> simp [hu, hv]
    have h2 : ((mkσ (b, s) u).val + a = (mkσ (b, s) v).val ∨ (mkσ (b, s) v).val + a = (mkσ (b, s) u).val) ↔
        (u.val + a = v.val ∨ v.val + a = u.val) := by
      have ha_pos : 0 < a := by have := u.isLt; omega
      have hmod_iff : ∀ x y : Fin (2 * a), (x.val + a = y.val ∨ y.val + a = x.val) ↔ (x ≠ y ∧ x.val % a = y.val % a) := by
        intro x y; constructor
        · rintro (h | h)
          · refine ⟨fun e => by subst e; omega, ?_⟩
            rw [← h, Nat.add_mod_right]
          · refine ⟨fun e => by subst e; omega, ?_⟩
            rw [← h, Nat.add_mod_right]
        · rintro ⟨hne, hm⟩
          have hx := x.isLt; have hy := y.isLt
          by_cases hxa : x.val < a <;> by_cases hya : y.val < a
          · rw [Nat.mod_eq_of_lt hxa, Nat.mod_eq_of_lt hya] at hm; exact absurd (Fin.ext hm) hne
          · rw [Nat.mod_eq_of_lt hxa, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm; left; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hya] at hm; right; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm
            exact absurd (Fin.ext (by omega)) hne
      rw [hmod_iff, hmod_iff, (mkσ (b, s)).injective.ne_iff, hidx u, hidx v]
      have hs_eq : (s ⟨u.val % a, Nat.mod_lt _ ha_pos⟩).val = (s ⟨v.val % a, Nat.mod_lt _ ha_pos⟩).val ↔
          u.val % a = v.val % a :=
        ⟨fun h => congrArg Fin.val (s.injective (Fin.ext h)), fun h => congrArg (fun i => (s i).val) (Fin.ext h)⟩
      rw [hs_eq]
    rw [h1, h2]

private lemma exists_aut_graphPrism_contract {a : ℕ} (ha : 3 ≤ a)
    {u₀ v₀ : Fin (2 * a)} (hne : u₀ ≠ v₀) (hadj : (graphPrism a).Adj u₀ v₀)
    (htf : ∀ z, ¬ ((graphPrism a).Adj u₀ z ∧ (graphPrism a).Adj v₀ z))
    (heq : 2 * a = (2 * a - 1) + 1) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (2 * a - 1))),
      (a - 1).factorial ≤ AutSet.card ∧
      ∀ σ ∈ AutSet, ∀ x y : Fin (2 * a - 1),
        (contractEdge (heq ▸ graphPrism a) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne' heq hne)).Adj (σ x) (σ y) ↔
        (contractEdge (heq ▸ graphPrism a) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne' heq hne)).Adj x y := by
  -- Every triangle-free edge in `K_a □ K_2` (`a ≥ 3`) is a matching edge `{i₀, i₀ + a}`
  have hmatch : u₀.val + a = v₀.val ∨ v₀.val + a = u₀.val := by
    rcases hadj.2 with hsame | hm
    · exfalso
      have h3 : ∃ z : Fin (2 * a), z ≠ u₀ ∧ z ≠ v₀ ∧ (z.val < a) = (u₀.val < a) := by
        by_cases hu : u₀.val < a
        · have hv : v₀.val < a := by by_cases h : v₀.val < a <;> simp [hu, h] at hsame ⊢
          let S := (Finset.univ.filter (fun z : Fin (2 * a) => z.val < a)) \ {u₀, v₀}
          have hcA : (Finset.univ.filter (fun z : Fin (2 * a) => z.val < a)).card = a :=
            (Finset.card_bij (fun x hx => (⟨x.val, (mem_filter.mp hx).2⟩ : Fin a))
              (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)).trans (by simp)
          have hpos : 0 < S.card := by
            have hsd := Finset.card_sdiff_add_card_eq_card (show ({u₀, v₀} : Finset _) ⊆ Finset.univ.filter (fun z => z.val < a) by
              intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [hu, hv])
            change S.card + ({u₀, v₀} : Finset _).card = _ at hsd
            rw [hcA] at hsd
            have hle2 := Finset.card_le_two (a := u₀) (b := v₀); omega
          rcases Finset.card_pos.mp hpos with ⟨z, hz⟩
          rcases mem_sdiff.mp hz with ⟨hz1, hz2⟩
          simp only [mem_insert, mem_singleton, not_or] at hz2
          exact ⟨z, hz2.1, hz2.2, by simp [(mem_filter.mp hz1).2, hu]⟩
        · have hv : ¬ v₀.val < a := by by_cases h : v₀.val < a <;> simp [hu, h] at hsame ⊢
          let S := (Finset.univ.filter (fun z : Fin (2 * a) => ¬ z.val < a)) \ {u₀, v₀}
          have hcA : (Finset.univ.filter (fun z : Fin (2 * a) => z.val < a)).card = a :=
            (Finset.card_bij (fun x hx => (⟨x.val, (mem_filter.mp hx).2⟩ : Fin a))
              (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)).trans (by simp)
          have hcB : (Finset.univ.filter (fun z : Fin (2 * a) => ¬ z.val < a)).card = a := by
            have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * a)))) (p := fun v => v.val < a)
            rw [hcA, Finset.card_univ, Fintype.card_fin] at hp; omega
          have hpos : 0 < S.card := by
            have hsd := Finset.card_sdiff_add_card_eq_card (show ({u₀, v₀} : Finset _) ⊆ Finset.univ.filter (fun z => ¬ z.val < a) by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              simp only [mem_filter, mem_univ, true_and]
              rcases hx with rfl | rfl
              · exact hu
              · exact hv)
            change S.card + ({u₀, v₀} : Finset _).card = _ at hsd
            rw [hcB] at hsd
            have hle2 := Finset.card_le_two (a := u₀) (b := v₀); omega
          rcases Finset.card_pos.mp hpos with ⟨z, hz⟩
          rcases mem_sdiff.mp hz with ⟨hz1, hz2⟩
          simp only [mem_insert, mem_singleton, not_or] at hz2
          exact ⟨z, hz2.1, hz2.2, by simp [(mem_filter.mp hz1).2, hu]⟩
      rcases h3 with ⟨z, hzu, hzv, hz⟩
      exact htf z ⟨⟨hzu.symm, Or.inl hz.symm⟩, ⟨hzv.symm, Or.inl (hsame.symm.trans hz.symm)⟩⟩
    · exact hm
  -- Build `(a - 1)!` automorphisms fixing `i₀ := min u₀.val v₀.val`
  let i₀ : Fin a := ⟨min u₀.val v₀.val, by rcases hmatch with h | h <;> have := u₀.isLt <;> have := v₀.isLt <;> omega⟩
  have hfix_mod : ∀ (τ : Equiv.Perm (Fin a)), τ i₀ = i₀ →
      ∀ (x : Fin (2 * a)),
        let act (y : Fin (2 * a)) : Fin (2 * a) :=
          if hy : y.val < a then ⟨(τ ⟨y.val, hy⟩).val, by have := (τ ⟨y.val, hy⟩).isLt; omega⟩
          else ⟨(τ ⟨y.val - a, by have := y.isLt; omega⟩).val + a, by have := (τ ⟨y.val - a, by have := y.isLt; omega⟩).isLt; omega⟩
        (act u₀ = u₀ ∧ act v₀ = v₀) := by
    intro τ hτ _; refine ⟨?_, ?_⟩ <;> apply Fin.ext <;> dsimp <;> rcases hmatch with hm | hm
    · have h1 : u₀.val < a := by have := v₀.isLt; omega
      have hmin : i₀ = ⟨u₀.val, h1⟩ := Fin.ext (by dsimp [i₀]; omega)
      simp [h1, hmin ▸ hτ]
    · have h1 : ¬ u₀.val < a := by omega
      have hmin : i₀ = ⟨u₀.val - a, by have := u₀.isLt; omega⟩ := Fin.ext (by dsimp [i₀]; omega)
      simp [h1, hmin ▸ hτ]; omega
    · have h1 : ¬ v₀.val < a := by omega
      have hmin : i₀ = ⟨v₀.val - a, by have := v₀.isLt; omega⟩ := Fin.ext (by dsimp [i₀]; omega)
      simp [h1, hmin ▸ hτ]; omega
    · have h1 : v₀.val < a := by have := u₀.isLt; omega
      have hmin : i₀ = ⟨v₀.val, h1⟩ := Fin.ext (by dsimp [i₀]; omega)
      simp [h1, hmin ▸ hτ]
  -- Embed `{τ ∈ Perm(Fin a) | τ i₀ = i₀}` (card `(a - 1)!`) into `Aut(contractEdge ...)`
  have hgen : ∀ (n : ℕ) (hn : n + 1 = 2 * a) (u v : Fin (n + 1)) (huv : u ≠ v)
      (hm : u.val + a = v.val ∨ v.val + a = u.val),
      ∃ AutSet : Finset (Equiv.Perm (Fin n)), (a - 1).factorial ≤ AutSet.card ∧
        ∀ σ ∈ AutSet, ∀ x y : Fin n,
          (contractEdge (hn.symm ▸ graphPrism a) u v huv).Adj (σ x) (σ y) ↔
          (contractEdge (hn.symm ▸ graphPrism a) u v huv).Adj x y := by
    intro n hn u v huv hm
    let i₀ : Fin a := ⟨min u.val v.val, by rcases hm with h | h <;> have := u.isLt <;> have := v.isLt <;> omega⟩
    let Fix := (Finset.univ : Finset (Equiv.Perm (Fin a))).filter (fun τ => τ i₀ = i₀)
    have hFix_c : Fix.card = (a - 1).factorial := by
      have hb : Fix.card = Fintype.card (Equiv.Perm {j : Fin a // j ≠ i₀}) :=
        Finset.card_bij
          (fun τ hτ =>
            { toFun := fun j => ⟨τ j.val, fun h => j.property (τ.injective (h.trans (mem_filter.mp hτ).2.symm))⟩
              invFun := fun j => ⟨τ.symm j.val, fun h => j.property (by
                have := congrArg τ h; rw [τ.apply_symm_apply, (mem_filter.mp hτ).2] at this; exact this)⟩
              left_inv := fun j => Subtype.ext (τ.symm_apply_apply j.val)
              right_inv := fun j => Subtype.ext (τ.apply_symm_apply j.val) })
          (fun _ _ => mem_univ _)
          (fun τ₁ h1 τ₂ h2 heq => Equiv.ext fun x => by
            by_cases hx : x = i₀
            · subst hx; exact (mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm
            · exact congrArg Subtype.val (congrArg (fun σ => σ ⟨x, hx⟩) heq))
          (fun σ _ => by
            let τ : Equiv.Perm (Fin a) :=
              { toFun := fun x => if hx : x = i₀ then i₀ else (σ ⟨x, hx⟩).val
                invFun := fun x => if hx : x = i₀ then i₀ else (σ.symm ⟨x, hx⟩).val
                left_inv := fun x => by
                  by_cases hx : x = i₀
                  · simp [hx]
                  · simp [hx, (σ ⟨x, hx⟩).property]
                right_inv := fun x => by
                  by_cases hx : x = i₀
                  · simp [hx]
                  · simp [hx, (σ.symm ⟨x, hx⟩).property] }
            exact ⟨τ, mem_filter.mpr ⟨mem_univ _, by simp [τ]⟩, Equiv.ext fun j => Subtype.ext (by simp [τ, j.property])⟩)
      rw [hb, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    let act (τ : Equiv.Perm (Fin a)) : Equiv.Perm (Fin (2 * a)) :=
      { toFun := fun y =>
          if hy : y.val < a then ⟨(τ ⟨y.val, hy⟩).val, by have := (τ ⟨y.val, hy⟩).isLt; omega⟩
          else ⟨(τ ⟨y.val - a, by have := y.isLt; omega⟩).val + a, by have := (τ ⟨y.val - a, by have := y.isLt; omega⟩).isLt; omega⟩
        invFun := fun y =>
          if hy : y.val < a then ⟨(τ.symm ⟨y.val, hy⟩).val, by have := (τ.symm ⟨y.val, hy⟩).isLt; omega⟩
          else ⟨(τ.symm ⟨y.val - a, by have := y.isLt; omega⟩).val + a, by have := (τ.symm ⟨y.val - a, by have := y.isLt; omega⟩).isLt; omega⟩
        left_inv := fun y => by
          apply Fin.ext; by_cases hy : y.val < a
          · simp [hy, (τ ⟨y.val, hy⟩).isLt]
          · have h1 := (τ ⟨y.val - a, by have := y.isLt; omega⟩).isLt
            simp [hy, show ¬ ((τ ⟨y.val - a, by have := y.isLt; omega⟩).val + a < a) by omega]; omega
        right_inv := fun y => by
          apply Fin.ext; by_cases hy : y.val < a
          · simp [hy, (τ.symm ⟨y.val, hy⟩).isLt]
          · have h1 := (τ.symm ⟨y.val - a, by have := y.isLt; omega⟩).isLt
            simp [hy, show ¬ ((τ.symm ⟨y.val - a, by have := y.isLt; omega⟩).val + a < a) by omega]; omega }
    have hact_adj : ∀ τ x y, (graphPrism a).Adj (act τ x) (act τ y) ↔ (graphPrism a).Adj x y := fun τ x y => by
      change ((act τ x) ≠ (act τ y) ∧ _) ↔ (x ≠ y ∧ _)
      refine and_congr (act τ).injective.ne_iff ?_
      have hs : ∀ z : Fin (2 * a), ((act τ z).val < a) = (z.val < a) := fun z => by
        dsimp [act]; by_cases hz : z.val < a
        · simp [hz, (τ ⟨z.val, hz⟩).isLt]
        · have := (τ ⟨z.val - a, by have := z.isLt; omega⟩).isLt; simp [hz]
      have hm' : ((act τ x).val + a = (act τ y).val ∨ (act τ y).val + a = (act τ x).val) ↔
          (x.val + a = y.val ∨ y.val + a = x.val) := by
        dsimp [act]; by_cases hx : x.val < a <;> by_cases hy : y.val < a
        · have := (τ ⟨x.val, hx⟩).isLt; have := (τ ⟨y.val, hy⟩).isLt; simp [hx, hy]; omega
        · simp only [hx, hy, ↓reduceDIte]
          exact ⟨fun h => by
                    have := (τ ⟨x.val, hx⟩).isLt; have := (τ ⟨y.val - a, by have := y.isLt; omega⟩).isLt
                    have hval : (τ ⟨x.val, hx⟩).val = (τ ⟨y.val - a, by have := y.isLt; omega⟩).val := by omega
                    have := congrArg Fin.val (τ.injective (Fin.ext hval)); dsimp at this; omega,
                 fun h => by have : (⟨x.val, hx⟩ : Fin a) = ⟨y.val - a, by have := y.isLt; omega⟩ := Fin.ext (by dsimp only; rcases h with h | h <;> omega); simp [this]⟩
        · simp only [hx, hy, ↓reduceDIte]
          exact ⟨fun h => by
                    have := (τ ⟨y.val, hy⟩).isLt; have := (τ ⟨x.val - a, by have := x.isLt; omega⟩).isLt
                    have hval : (τ ⟨y.val, hy⟩).val = (τ ⟨x.val - a, by have := x.isLt; omega⟩).val := by omega
                    have := congrArg Fin.val (τ.injective (Fin.ext hval)); dsimp at this; omega,
                 fun h => by have : (⟨y.val, hy⟩ : Fin a) = ⟨x.val - a, by have := x.isLt; omega⟩ := Fin.ext (by dsimp only; rcases h with h | h <;> omega); simp [this]⟩
        · have := (τ ⟨x.val - a, by have := x.isLt; omega⟩).isLt; have := (τ ⟨y.val - a, by have := y.isLt; omega⟩).isLt
          have := x.isLt; have := y.isLt; simp [hx, hy]; omega
      rw [hs x, hs y, hm']
    have hact_fix : ∀ τ ∈ Fix, act τ (hn ▸ u) = hn ▸ u ∧ act τ (hn ▸ v) = hn ▸ v := by
      intro τ hτ; have hτ0 := (mem_filter.mp hτ).2
      have hcu : (hn ▸ u).val = u.val := val_castFin hn u
      have hcv' : (hn ▸ v).val = v.val := val_castFin hn v
      refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> dsimp [act] <;> rcases hm with h | h
      · have h1 : (hn ▸ u).val < a := by have := v.isLt; omega
        have hi : (⟨(hn ▸ u).val, h1⟩ : Fin a) = i₀ := Fin.ext (by dsimp [i₀]; omega)
        simp [h1, hi, hτ0, i₀]; omega
      · have h1 : ¬ (hn ▸ u).val < a := by omega
        have hi : (⟨(hn ▸ u).val - a, by have := u.isLt; omega⟩ : Fin a) = i₀ := Fin.ext (by dsimp [i₀]; omega)
        simp [h1, hi, hτ0, i₀]; omega
      · have h1 : ¬ (hn ▸ v).val < a := by omega
        have hi : (⟨(hn ▸ v).val - a, by have := v.isLt; omega⟩ : Fin a) = i₀ := Fin.ext (by dsimp [i₀]; omega)
        simp [h1, hi, hτ0, i₀]; omega
      · have h1 : (hn ▸ v).val < a := by have := u.isLt; omega
        have hi : (⟨(hn ▸ v).val, h1⟩ : Fin a) = i₀ := Fin.ext (by dsimp [i₀]; omega)
        simp [h1, hi, hτ0, i₀]; omega
    let Hn : SimpleGraph (Fin (n + 1)) := hn.symm ▸ graphPrism a
    let actN (τ : Equiv.Perm (Fin a)) : Equiv.Perm (Fin (n + 1)) :=
      { toFun := fun x => hn.symm ▸ act τ (hn ▸ x)
        invFun := fun x => hn.symm ▸ (act τ).symm (hn ▸ x)
        left_inv := fun x => by
          have hg : ∀ (p q : ℕ) (h : p = q) (σ : Equiv.Perm (Fin q)) (y : Fin p),
              h.symm ▸ σ.symm (h ▸ h.symm ▸ σ (h ▸ y)) = y := by intro _ _ h σ y; subst h; simp
          exact hg _ _ hn (act τ) x
        right_inv := fun x => by
          have hg : ∀ (p q : ℕ) (h : p = q) (σ : Equiv.Perm (Fin q)) (y : Fin p),
              h.symm ▸ σ (h ▸ h.symm ▸ σ.symm (h ▸ y)) = y := by intro _ _ h σ y; subst h; simp
          exact hg _ _ hn (act τ) x }
    have hactN_fix : ∀ τ ∈ Fix, actN τ u = u ∧ actN τ v = v := fun τ hτ => by
      have ⟨hu, hv⟩ := hact_fix τ hτ
      exact ⟨by dsimp [actN]; rw [hu, castFin_right_left hn u],
             by dsimp [actN]; rw [hv, castFin_right_left hn v]⟩
    have hactN_adj : ∀ τ x y, Hn.Adj (actN τ x) (actN τ y) ↔ Hn.Adj x y := fun τ x y => by
      dsimp only [Hn, actN]
      rw [adj_castGraph hn.symm, adj_castGraph hn.symm]
      change (graphPrism a).Adj (hn ▸ hn.symm ▸ act τ (hn ▸ x)) (hn ▸ hn.symm ▸ act τ (hn ▸ y)) ↔ _
      rw [castFin_left_right hn, castFin_left_right hn]
      exact hact_adj τ (hn ▸ x) (hn ▸ y)
    let lift (τ : Equiv.Perm (Fin a)) : Equiv.Perm (Fin n) :=
      if hτ : τ ∈ Fix then
        have hfv : actN τ v = v := (hactN_fix τ hτ).2
        have hfv' : (actN τ).symm v = v := by
          have := congrArg (actN τ).symm hfv; simpa using this.symm
        { toFun := fun x => Classical.choose (Fin.exists_succAbove_eq
            (fun h => Fin.succAbove_ne v x ((actN τ).injective (h.trans hfv.symm))))
          invFun := fun x => Classical.choose (Fin.exists_succAbove_eq
            (fun h => Fin.succAbove_ne v x ((actN τ).symm.injective (h.trans hfv'.symm))))
          left_inv := fun x => by
            have h1 := Classical.choose_spec (Fin.exists_succAbove_eq
              (fun h => Fin.succAbove_ne v x ((actN τ).injective (h.trans hfv.symm))))
            set y := Classical.choose (Fin.exists_succAbove_eq
              (fun h => Fin.succAbove_ne v x ((actN τ).injective (h.trans hfv.symm))))
            have h2 := Classical.choose_spec (Fin.exists_succAbove_eq
              (fun h => Fin.succAbove_ne v y ((actN τ).symm.injective (h.trans hfv'.symm))))
            exact Fin.succAbove_right_injective (by rw [h2, h1]; simp)
          right_inv := fun x => by
            have h1 := Classical.choose_spec (Fin.exists_succAbove_eq
              (fun h => Fin.succAbove_ne v x ((actN τ).symm.injective (h.trans hfv'.symm))))
            set y := Classical.choose (Fin.exists_succAbove_eq
              (fun h => Fin.succAbove_ne v x ((actN τ).symm.injective (h.trans hfv'.symm))))
            have h2 := Classical.choose_spec (Fin.exists_succAbove_eq
              (fun h => Fin.succAbove_ne v y ((actN τ).injective (h.trans hfv.symm))))
            exact Fin.succAbove_right_injective (by rw [h2, h1]; simp) }
      else 1
    have hspec : ∀ τ (hτ : τ ∈ Fix) (x : Fin n), v.succAbove (lift τ x) = actN τ (v.succAbove x) := fun τ hτ x => by
      dsimp [lift]; rw [dif_pos hτ]
      exact Classical.choose_spec (Fin.exists_succAbove_eq
        (fun h => Fin.succAbove_ne v x ((actN τ).injective (h.trans (hactN_fix τ hτ).2.symm))))
    refine ⟨Fix.image lift, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn]
      · exact le_of_eq hFix_c.symm
      · intro τ₁ h1 τ₂ h2 heq
        have hact_eq : ∀ y : Fin (n + 1), actN τ₁ y = actN τ₂ y := fun y => by
          by_cases hy : y = v
          · subst hy; exact (hactN_fix τ₁ h1).2.trans (hactN_fix τ₂ h2).2.symm
          · rcases Fin.exists_succAbove_eq hy with ⟨x, rfl⟩
            rw [← hspec τ₁ h1 x, ← hspec τ₂ h2 x, congrArg (fun σ => σ x) heq]
        refine Equiv.ext fun i => Fin.ext ?_
        let xi : Fin (2 * a) := ⟨i.val, by have := i.isLt; omega⟩
        have := congrArg Fin.val (hact_eq (hn.symm ▸ xi))
        dsimp only [actN, Equiv.coe_fn_mk] at this
        rw [val_castFin hn.symm, val_castFin hn.symm, castFin_left_right hn xi] at this
        have hi : xi.val < a := i.isLt
        dsimp only [act, Equiv.coe_fn_mk] at this
        simp only [hi, ↓reduceDIte] at this
        exact this
    · intro σ hσ x y; rcases mem_image.mp hσ with ⟨τ, hτ, rfl⟩
      have hfu := (hactN_fix τ hτ).1
      change (lift τ x ≠ lift τ y ∧ _) ↔ (x ≠ y ∧ _)
      refine and_congr (lift τ).injective.ne_iff ?_
      have heu : ∀ z : Fin n, v.succAbove (lift τ z) = u ↔ v.succAbove z = u := fun z => by
        rw [hspec τ hτ z]; exact ⟨fun h => (actN τ).injective (h.trans hfu.symm), fun h => by rw [h, hfu]⟩
      have ha1 : ∀ z : Fin n, Hn.Adj u (v.succAbove (lift τ z)) ↔ Hn.Adj u (v.succAbove z) := fun z => by
        rw [hspec τ hτ z]; simpa only [hfu] using hactN_adj τ u (v.succAbove z)
      have ha2 : ∀ z : Fin n, Hn.Adj v (v.succAbove (lift τ z)) ↔ Hn.Adj v (v.succAbove z) := fun z => by
        rw [hspec τ hτ z]; simpa only [(hactN_fix τ hτ).2] using hactN_adj τ v (v.succAbove z)
      have ha3 : Hn.Adj (v.succAbove (lift τ x)) (v.succAbove (lift τ y)) ↔ Hn.Adj (v.succAbove x) (v.succAbove y) := by
        rw [hspec τ hτ x, hspec τ hτ y]; exact hactN_adj τ _ _
      simp only [heu, ne_eq]; rw [ha1 x, ha1 y, ha2 x, ha2 y, ha3]
  exact hgen (2 * a - 1) (by omega) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne' heq hne)
    (by have hc : ∀ (p q : ℕ) (hp : p = q) (x : Fin p), (hp ▸ x).val = x.val := fun _ _ hp _ => by subst hp; rfl
        rwa [hc _ _ heq u₀, hc _ _ heq v₀])

/-- **Polygon Odd Prism Disproof Kernel** (`a` odd, `r` odd, sound `M*ub[a+1] + (a+1)*M*ub[a]`, `descProd` per-term budgets `1/2, 1/4, 1/4`). -/
def checkPrismPoly (a r : ℕ) (rlist : List ℕ) : Bool :=
  let m := a * a; let e := a * (a + 1) / 2; let M := r * m
  let (ubA, ubAp1) := polyCliqueUBPair M rlist 1 0 1
  decide (a % 2 = 1 ∧ r % 2 = 1 ∧ 3 ≤ a ∧ 1 ≤ r ∧ rlist.length = a) &&
  polyCliqueRValid M rlist 1 &&
  decide (2 * (M * ubAp1 + (a + 1) * M * ubA) * (descProd m e * r ^ e) < (a + 1).factorial * descProd M e) &&
  decide (4 * (M + 1) ^ (2 * a) * r ^ m * descProd m m < 2 * a.factorial * descProd M m) &&
  decide (4 * m * (M + 1) ^ (2 * a - 1) * m * r ^ (m - 1) * descProd (m - 1) (m - 1) < (a - 1).factorial * descProd M (m - 1))

private lemma not_hasBalancedRainbowProperty_prism_poly_of_check {a r : ℕ} {rlist : List ℕ}
    (hchk : checkPrismPoly a r rlist = true) :
    ¬ HasBalancedRainbowProperty (graphPrism a) := by
  classical
  unfold checkPrismPoly at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨ha_odd, hr_odd, ha3, hr1, hlen⟩, hval⟩, hk_ok⟩, hh_ok⟩, hhs_ok⟩
  let m := a * a; let e := a * (a + 1) / 2; let M := r * m
  have hm1 : 1 ≤ m := by dsimp [m]; nlinarith
  have hodd : M % 2 = 1 := by
    have : m % 2 = 1 := by dsimp [m]; rw [Nat.mul_mod, ha_odd]
    dsimp [M]; rw [Nat.mul_mod, hr_odd, this]
  have hM1 : 1 ≤ M := Nat.mul_pos hr1 hm1
  have : NeZero M := ⟨by omega⟩
  have he_le : e ≤ m := by
    dsimp [e, m]; have : a * (a + 1) ≤ 2 * (a * a) := by nlinarith
    omega
  have hId_pair := polyCliqueUBPair_sound hM1 hodd rlist 1 0 1 (by decide) (by omega) hval (fun h => by omega) card_IdistPolyFin0_K1
  have hlen1 : 1 + rlist.length - 1 = a := by omega
  have hlen2 : 1 + rlist.length = a + 1 := by omega
  set ubA := (polyCliqueUBPair M rlist 1 0 1).1
  set ubAp1 := (polyCliqueUBPair M rlist 1 0 1).2
  have hId_A : (IdistPolyFin0 M (⊤ : SimpleGraph (Fin a)) ⟨0, by omega⟩).card ≤ ubA := by
    have hcast : ∀ (n1 n2 : ℕ) (he : n1 = n2) (h1 : 0 < n1) (h2 : 0 < n2),
        (IdistPolyFin0 M (⊤ : SimpleGraph (Fin n1)) ⟨0, h1⟩).card =
        (IdistPolyFin0 M (⊤ : SimpleGraph (Fin n2)) ⟨0, h2⟩).card := by intro _ _ he _ _; subst he; rfl
    exact (hcast _ _ hlen1.symm (by omega) (by omega)).trans_le hId_pair.1
  have hId_Ap1 : (IdistPolyFin0 M (⊤ : SimpleGraph (Fin (a + 1))) ⟨0, by omega⟩).card ≤ ubAp1 := by
    have hcast : ∀ (n1 n2 : ℕ) (he : n1 = n2) (h1 : 0 < n1) (h2 : 0 < n2),
        (IdistPolyFin0 M (⊤ : SimpleGraph (Fin n1)) ⟨0, h1⟩).card =
        (IdistPolyFin0 M (⊤ : SimpleGraph (Fin n2)) ⟨0, h2⟩).card := by intro _ _ he _ _; subst he; rfl
    exact (hcast _ _ hlen2.symm (by omega) (by omega)).trans_le hId_pair.2
  have hIdFac_K : (IdistFac hm1 hr1 (⊤ : SimpleGraph (Fin (a + 1)))).card ≤ M * ubAp1 + (a + 1) * M * ubA := by
    have h1 := card_IdistFac_le_polyFin hm1 hr1 hodd (⊤ : SimpleGraph (Fin (a + 1)))
    have h2 : (IdistPolyFin M (⊤ : SimpleGraph (Fin (a + 1)))).card ≤ M * ubAp1 := by
      have ht := card_IdistPolyFin_eq (M := M) (⊤ : SimpleGraph (Fin (a + 1))) ⟨0, by omega⟩
      exact ht ▸ Nat.mul_le_mul_left M hId_Ap1
    have h3 : ∀ w : Fin (a + 1), (IdistPolyFin M (delV (⊤ : SimpleGraph (Fin (a + 1))) w)).card ≤ M * ubA := fun w => by
      have htop : delV (⊤ : SimpleGraph (Fin (a + 1))) w = (⊤ : SimpleGraph (Fin a)) := by
        ext x y; change w.succAbove x ≠ w.succAbove y ↔ x ≠ y; exact Fin.succAbove_right_injective.ne_iff
      rw [htop, card_IdistPolyFin_eq (M := M) (⊤ : SimpleGraph (Fin a)) ⟨0, by omega⟩]
      exact Nat.mul_le_mul_left M hId_A
    calc _ ≤ M * ubAp1 + ∑ _w : Fin (a + 1), M * ubA := h1.trans (Nat.add_le_add h2 (Finset.sum_le_sum fun w _ => h3 w))
      _ = M * ubAp1 + (a + 1) * M * ubA := by simp; ring
  let Parts := Finset.univ.filter (IsBalancedCyclicPartition r m)
  have hPpos := card_balancedCyclicPartitions_pos hm1 hr1
  have hEK : (⊤ : SimpleGraph (Fin (a + 1))).edgeFinset.card = e := by
    rw [card_edges_top_fin]; dsimp [e]; simp [mul_comm]
  let BadK := Parts.filter (fun π => ∃ hπ, HasRainbow (oneFacColoring hm1 hr1 hodd π hπ) (⊤ : SimpleGraph (Fin (a + 1))))
  have hbK : BadK.card * ((a + 1).factorial * M.choose e) ≤
      Parts.card * ((M * ubAp1 + (a + 1) * M * ubA) * m.choose e * r ^ e) := by
    have hraw := card_badParts_oneFac_le hm1 hr1 hodd he_le (⊤ : SimpleGraph (Fin (a + 1))) hEK
      (Finset.univ : Finset (Equiv.Perm (Fin (a + 1)))) (fun σ _ u v => σ.injective.ne_iff)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hraw
    exact hraw.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hIdFac_K)))
  let H := graphPrism a
  have hE : H.edgeFinset.card = m := card_edges_graphPrism a
  have hdeg : ∀ u, a ≤ H.degree u := fun u => le_of_eq (degree_graphPrism_loc a u).symm
  rcases exists_aut_graphPrism (by omega : 1 ≤ a) with ⟨AutH, hAutH_c, hAutH⟩
  let BadH := Parts.filter (fun π => ∃ hπ, HasRainbow (oneFacColoring hm1 hr1 hodd π hπ) H)
  have hIdH : (IdistFac hm1 hr1 H).card ≤ (M + 1) ^ (2 * a) := by
    refine (Finset.card_le_card (Finset.subset_univ _)).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hbH : BadH.card * (2 * a.factorial * M.choose m) ≤ Parts.card * ((M + 1) ^ (2 * a) * r ^ m) := by
    have hraw := card_badParts_oneFac_le hm1 hr1 hodd (le_refl m) H hE AutH hAutH
    rw [Nat.choose_self, mul_one] at hraw
    exact (Nat.mul_le_mul_left BadH.card (Nat.mul_le_mul_right _ hAutH_c)).trans
      (hraw.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hIdH)))
  let heq0 : 2 * a = (2 * a - 1) + 1 := by omega
  let TFE := H.edgeFinset.filter (fun ed => ∀ z, ¬ (H.Adj ed.out.1 z ∧ H.Adj ed.out.2 z))
  let badE (ed : Sym2 (Fin (2 * a))) : Finset (Fin (r * m) → Fin m) :=
    if hed : ed ∈ TFE then
      have hne := H.ne_of_adj (edge_out_adj (mem_filter.mp hed).1)
      Parts.filter (fun π => ∃ hπ, HasRainbow (oneFacColoring hm1 hr1 hodd π hπ)
        (contractEdge (heq0 ▸ H) (heq0 ▸ ed.out.1) (heq0 ▸ ed.out.2) (castFin_ne' heq0 hne)))
    else ∅
  have hbE_sum : (TFE.biUnion badE).card * ((a - 1).factorial * M.choose (m - 1)) ≤
      Parts.card * (m * m * (M + 1) ^ (2 * a - 1) * r ^ (m - 1)) := by
    have hTFE_le : TFE.card ≤ m := hE ▸ Finset.card_filter_le _ _
    have hch : m.choose (m - 1) = m := by
      rw [← Nat.choose_symm (by omega : m - 1 ≤ m), show m - (m - 1) = 1 by omega, Nat.choose_one_right]
    have heach : ∀ ed ∈ TFE, (badE ed).card * ((a - 1).factorial * M.choose (m - 1)) ≤
        Parts.card * (m * (M + 1) ^ (2 * a - 1) * r ^ (m - 1)) := by
      intro ed hed; dsimp only [badE]; rw [dif_pos hed]
      have hadj := edge_out_adj (mem_filter.mp hed).1; have hne := H.ne_of_adj hadj; have htf := (mem_filter.mp hed).2
      let Hc := contractEdge (heq0 ▸ H) (heq0 ▸ ed.out.1) (heq0 ▸ ed.out.2) (castFin_ne' heq0 hne)
      have hE_c : Hc.edgeFinset.card = m - 1 := by
        have hgen : ∀ (n k : ℕ) (hk : n = k + 1) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
            (u v : Fin n) (huv : u ≠ v) (had : G.Adj u v) (ht : ∀ z, ¬ (G.Adj u z ∧ G.Adj v z)),
            (@SimpleGraph.edgeFinset _ (contractEdge (hk ▸ G) (hk ▸ u) (hk ▸ v) (castFin_ne' hk huv)) (Fintype.ofFinite _)).card =
              G.edgeFinset.card - 1 := by
          intro n k hk G _ u v huv had ht; subst hk; convert card_edges_contractEdge_tf G huv had ht
        rw [← hE]; convert hgen (2 * a) (2 * a - 1) heq0 H ed.out.1 ed.out.2 hne hadj htf
      rcases exists_aut_graphPrism_contract ha3 hne hadj htf heq0 with ⟨AutC, hAutC_c, hAutC⟩
      have hraw := card_badParts_oneFac_le hm1 hr1 hodd (by omega : m - 1 ≤ m) Hc hE_c AutC hAutC
      have hIdC : (IdistFac hm1 hr1 Hc).card ≤ (M + 1) ^ (2 * a - 1) := by
        refine (Finset.card_le_card (Finset.subset_univ _)).trans_eq ?_
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rw [hch] at hraw
      have hmul := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hAutC_c) |>.trans hraw
      refine hmul.trans (Nat.mul_le_mul_left _ ?_)
      calc (IdistFac hm1 hr1 Hc).card * m * r ^ (m - 1)
          ≤ (M + 1) ^ (2 * a - 1) * m * r ^ (m - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hIdC)
        _ = m * (M + 1) ^ (2 * a - 1) * r ^ (m - 1) := by ring
    have hu := Finset.card_biUnion_le (s := TFE) (t := badE)
    calc (TFE.biUnion badE).card * ((a - 1).factorial * M.choose (m - 1))
        ≤ ∑ ed ∈ TFE, (badE ed).card * ((a - 1).factorial * M.choose (m - 1)) := by
            rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hu
      _ ≤ ∑ _ed ∈ TFE, Parts.card * (m * (M + 1) ^ (2 * a - 1) * r ^ (m - 1)) := Finset.sum_le_sum heach
      _ = TFE.card * (Parts.card * (m * (M + 1) ^ (2 * a - 1) * r ^ (m - 1))) := by simp
      _ ≤ m * (Parts.card * (m * (M + 1) ^ (2 * a - 1) * r ^ (m - 1))) := Nat.mul_le_mul_right _ hTFE_le
      _ = _ := by ring
  set dK := (a + 1).factorial * M.choose e
  set dH := 2 * a.factorial * M.choose m
  set dHs := (a - 1).factorial * M.choose (m - 1)
  set nK := (M * ubAp1 + (a + 1) * M * ubA) * m.choose e * r ^ e
  set nH := (M + 1) ^ (2 * a) * r ^ m
  set nHs := m * m * (M + 1) ^ (2 * a - 1) * r ^ (m - 1)
  have hlt : (BadK ∪ BadH ∪ TFE.biUnion badE).card < Parts.card := by
    have hk_ch := lt_choose_of_descProd_e he_le hr1 hk_ok
    have hh_ch := lt_choose_of_descProd_m hr1 hh_ok
    have hhs_ch := lt_choose_of_descProd_m1 hm1 hr1 hhs_ok
    have hK_lt : 2 * BadK.card < Parts.card := by
      have h1 : (2 * BadK.card) * dK ≤ Parts.card * (2 * nK) := by
        calc (2 * BadK.card) * dK = (BadK.card * dK) * 2 := by ring
          _ ≤ (Parts.card * nK) * 2 := Nat.mul_le_mul_right 2 hbK
          _ = Parts.card * (2 * nK) := by ring
      have h2_val : 2 * nK < dK := by
        rw [show 2 * nK = 2 * (M * ubAp1 + (a + 1) * M * ubA) * m.choose e * r ^ e by dsimp [nK]; ring]
        exact hk_ch
      exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left h2_val hPpos))
    have hH_lt : 4 * BadH.card < Parts.card := by
      have h1 : (4 * BadH.card) * dH ≤ Parts.card * (4 * nH) := by
        calc (4 * BadH.card) * dH = (BadH.card * dH) * 4 := by ring
          _ ≤ (Parts.card * nH) * 4 := Nat.mul_le_mul_right 4 hbH
          _ = Parts.card * (4 * nH) := by ring
      have h2_val : 4 * nH < dH := by
        rw [show 4 * nH = 4 * (M + 1) ^ (2 * a) * r ^ m by dsimp [nH]; ring]
        exact hh_ch
      exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left h2_val hPpos))
    have hHs_lt : 4 * (TFE.biUnion badE).card < Parts.card := by
      have h1 : (4 * (TFE.biUnion badE).card) * dHs ≤ Parts.card * (4 * nHs) := by
        calc (4 * (TFE.biUnion badE).card) * dHs = ((TFE.biUnion badE).card * dHs) * 4 := by ring
          _ ≤ (Parts.card * nHs) * 4 := Nat.mul_le_mul_right 4 hbE_sum
          _ = Parts.card * (4 * nHs) := by ring
      have h2_val : 4 * nHs < dHs := by
        rw [show 4 * nHs = 4 * m * (M + 1) ^ (2 * a - 1) * m * r ^ (m - 1) by dsimp [nHs]; ring]
        exact hhs_ch
      exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left h2_val hPpos))
    have hu := (Finset.card_union_le (BadK ∪ BadH) (TFE.biUnion badE)).trans
      (Nat.add_le_add_right (Finset.card_union_le BadK BadH) _)
    omega
  have hpos : 0 < (Parts \ (BadK ∪ BadH ∪ TFE.biUnion badE)).card := by
    have hs : BadK ∪ BadH ∪ TFE.biUnion badE ⊆ Parts :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.biUnion_subset.mpr fun ed _ => by
          dsimp only [badE]; by_cases hed : ed ∈ TFE
          · rw [dif_pos hed]; exact Finset.filter_subset _ _
          · rw [dif_neg hed]; exact Finset.empty_subset _)
    have := Finset.card_sdiff_add_card_eq_card hs; omega
  rcases Finset.card_pos.mp hpos with ⟨π, hπ⟩
  rcases mem_sdiff.mp hπ with ⟨hπP, hπnB⟩
  have hπb := (mem_filter.mp hπP).2
  let c0 := oneFacColoring hm1 hr1 hodd π hπb
  have hn_eq : r * m + 1 = H.edgeFinset.card * r + 1 := by rw [hE, mul_comm]
  rcases castBalancedColoring' hn_eq hE.symm rfl c0 with ⟨c0', hc0'⟩
  refine not_hasBalancedRainbowProperty_of_prism_base_loc (a := a) (t := r) (by omega) hr1 c0'
    (fun hr => hπnB (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hπP, hπb, (hc0' H).mp hr⟩))))
    (fun hr => hπnB (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hπP, hπb, (hc0' (⊤ : SimpleGraph (Fin (a + 1)))).mp hr⟩)))) ?_
  · intro u₀ v₀ hne hadj htf heq hr'
    have hr := (hc0' _).mp hr'
    have hed : s(u₀, v₀) ∈ TFE := mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, triFree_out H htf⟩
    apply hπnB (mem_union_right _ (mem_biUnion.mpr ⟨s(u₀, v₀), hed, ?_⟩))
    dsimp only [badE]; rw [dif_pos hed]
    refine mem_filter.mpr ⟨hπP, hπb, ?_⟩
    exact hasRainbow_contractEdge_cast_eq c0 H hne (H.ne_of_adj (edge_out_adj (mem_filter.mp hed).1)) heq heq0 (Quot.out_eq s(u₀, v₀)).symm hr

private lemma prismPoly47_ok : checkPrismPoly 47 5 prismPolyR_47 = true := by decide +kernel
private lemma prismPoly49_ok : checkPrismPoly 49 5 prismPolyR_49 = true := by decide +kernel
private lemma prismPoly51_ok : checkPrismPoly 51 7 prismPolyR_51 = true := by decide +kernel

/-- **Polygon Odd Prism Disproof `K_{47} □ K_2`** (`v = 94, m = 2209, r = 5, M = 11045`). -/
theorem not_hasBalancedRainbowProperty_prism_47 :
    ¬ HasBalancedRainbowProperty (graphPrism 47) :=
  not_hasBalancedRainbowProperty_prism_poly_of_check prismPoly47_ok

/-- **Polygon Odd Prism Disproof `K_{49} □ K_2`** (`v = 98, m = 2401, r = 5, M = 12005`). -/
theorem not_hasBalancedRainbowProperty_prism_49 :
    ¬ HasBalancedRainbowProperty (graphPrism 49) :=
  not_hasBalancedRainbowProperty_prism_poly_of_check prismPoly49_ok

/-- **Polygon Odd Prism Disproof `K_{51} □ K_2`** (`v = 102, m = 2601, r = 7, M = 18207`). -/
theorem not_hasBalancedRainbowProperty_prism_51 :
    ¬ HasBalancedRainbowProperty (graphPrism 51) :=
  not_hasBalancedRainbowProperty_prism_poly_of_check prismPoly51_ok

/-- **Universal Dirac-Boundary Disproof (`v ≥ 104`, zero exceptions!)**. -/
private lemma hasBalancedRainbowProperty_of_iso' {v : ℕ}
    {H₁ H₂ : SimpleGraph (Fin v)} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (e : Fin v ≃ Fin v) (hiso : ∀ u w, H₁.Adj u w ↔ H₂.Adj (e u) (e w)) :
    HasBalancedRainbowProperty H₁ → HasBalancedRainbowProperty H₂ := by
  rintro ⟨t₀, hall⟩
  have hE : H₁.edgeFinset.card = H₂.edgeFinset.card :=
    Finset.card_bij (fun ed _ => ed.map e)
      (fun ed hed => by induction ed using Sym2.ind with | _ u w =>
        exact SimpleGraph.mem_edgeFinset.mpr ((hiso u w).mp (SimpleGraph.mem_edgeFinset.mp hed)))
      (fun _ _ _ _ h => Sym2.map.injective e.injective h)
      (fun ed hed => by induction ed using Sym2.ind with | _ u w =>
        exact ⟨s(e.symm u, e.symm w), SimpleGraph.mem_edgeFinset.mpr ((hiso _ _).mpr (by
          simpa using SimpleGraph.mem_edgeFinset.mp hed)), by simp⟩)
  refine ⟨t₀, fun t ht c => ?_⟩
  have hn_eq : H₂.edgeFinset.card * t + 1 = H₁.edgeFinset.card * t + 1 := by rw [hE]
  rcases castBalancedColoring' hn_eq hE.symm rfl c with ⟨c1, hc1⟩
  rcases hall t ht c1 with ⟨f, hf⟩
  have hr1 : HasRainbow c1 H₁ := ⟨f, hf⟩
  rcases (hc1 H₁).mp hr1 with ⟨g, hg⟩
  refine ⟨e.symm.toEmbedding.trans g, fun u₁ v₁ u₂ v₂ h1 h2 hc => ?_⟩
  have hs := hg ((hiso _ _).mpr (by simpa using h1)) ((hiso _ _).mpr (by simpa using h2)) hc
  rcases Sym2.eq_iff.mp hs with ⟨a, b⟩ | ⟨a, b⟩
  · rw [e.symm.injective a, e.symm.injective b]
  · rw [e.symm.injective a, e.symm.injective b, Sym2.eq_swap]

theorem not_hasBalancedRainbowProperty_dirac_boundary_ge_104 {v : ℕ} (hv : 104 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (hdeg : ∀ u, v ≤ 2 * H.degree u) :
    ¬ HasBalancedRainbowProperty H := by
  by_cases hv106 : 106 ≤ v
  · exact not_hasBalancedRainbowProperty_dirac_boundary_ge_106 hv106 H hdeg
  · by_cases hodd : v % 2 = 1
    · exact not_hasBalancedRainbowProperty_of_dirac_ge_34 (by omega) H (fun u => by have := hdeg u; omega)
    · have hv104 : v = 104 := by omega
      subst hv104
      by_cases hp : IsPrism H
      · rcases hp with ⟨a, e, hiso⟩
        have ha : a = 52 := by have := Fintype.card_congr e; simp at this; omega
        subst ha
        exact fun h => not_hasBalancedRainbowProperty_prism_52 (hasBalancedRainbowProperty_of_iso' e hiso h)
      · exact not_hasBalancedRainbowProperty_dirac_boundary_nonprism_ge_38 (by decide) H hdeg hp

theorem fc_not_hasBalancedRainbowProperty_dirac_boundary_ge_104 {v : ℕ} (hv : 104 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (hdeg : ∀ u, v ≤ 2 * H.degree u) :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty H := fun h =>
  have hm : 1 ≤ H.edgeFinset.card := by
    have hd := hdeg ⟨0, by omega⟩
    have hs := H.sum_degrees_eq_twice_card_edges
    have hge : H.degree ⟨0, by omega⟩ ≤ ∑ u : Fin v, H.degree u :=
      Finset.single_le_sum (f := fun u => H.degree u) (fun _ _ => Nat.zero_le _) (mem_univ _)
    omega
  not_hasBalancedRainbowProperty_dirac_boundary_ge_104 hv H hdeg
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc H hm).mpr h)

/-! ### Section 5: Non-Prism Dirac Boundary `v ≥ 35` -/

private lemma quad_le_max_endpoints (A B C L R x : ℤ) (hA : 0 ≤ A) (hL : L ≤ x) (hR : x ≤ R) :
    A * x ^ 2 + B * x + C ≤ max (A * L ^ 2 + B * L + C) (A * R ^ 2 + B * R + C) := by
  by_cases hLR : L = R
  · have hxL : x = L := by omega
    subst hxL; exact le_max_left _ _
  · have hpos : 0 < R - L := by omega
    have hcomb : (R - x) * (A * L ^ 2 + B * L + C) + (x - L) * (A * R ^ 2 + B * R + C) -
        (R - L) * (A * x ^ 2 + B * x + C) = A * (R - L) * (x - L) * (R - x) := by ring
    have hrhs : 0 ≤ A * (R - L) * (x - L) * (R - x) := by positivity
    by_contra hlt; push Not at hlt
    have h1 : A * L ^ 2 + B * L + C < A * x ^ 2 + B * x + C := lt_of_le_of_lt (le_max_left _ _) hlt
    have h2 : A * R ^ 2 + B * R + C < A * x ^ 2 + B * x + C := lt_of_le_of_lt (le_max_right _ _) hlt
    nlinarith

private lemma cyc_pair_cost_mono_d {Nmod f0 d₁ d₂ : ℕ} (h4 : 4 * f0 ≤ Nmod)
    (h12 : d₁ ≤ d₂) (h2 : d₂ ≤ f0) :
    cyc_pair_cost Nmod f0 d₁ ≤ cyc_pair_cost Nmod f0 d₂ := by
  have h1 : d₁ ≤ f0 := le_trans h12 h2
  have hformula : ∀ d ≤ f0, (cyc_pair_cost Nmod f0 d : ℤ) =
      (4 * (f0 : ℤ) ^ 2 + 2 * (f0 : ℤ)) + ((Nmod : ℤ) - 4 * (f0 : ℤ)) * (d : ℤ) +
        (1 + (Nat.gcd 3 Nmod : ℤ)) * (d : ℤ) ^ 2 := by
    intro d hd
    unfold cyc_pair_cost; dsimp only
    have hsub : 2 * (f0 - d) + 1 - 1 = 2 * (f0 - d) := by omega
    rw [hsub]; push_cast [hd]; ring
  have hz : (cyc_pair_cost Nmod f0 d₁ : ℤ) ≤ (cyc_pair_cost Nmod f0 d₂ : ℤ) := by
    rw [hformula d₁ h1, hformula d₂ h2]
    have hdiff : ((4 * (f0 : ℤ) ^ 2 + 2 * (f0 : ℤ)) + ((Nmod : ℤ) - 4 * (f0 : ℤ)) * (d₂ : ℤ) +
        (1 + (Nat.gcd 3 Nmod : ℤ)) * (d₂ : ℤ) ^ 2) -
      ((4 * (f0 : ℤ) ^ 2 + 2 * (f0 : ℤ)) + ((Nmod : ℤ) - 4 * (f0 : ℤ)) * (d₁ : ℤ) +
        (1 + (Nat.gcd 3 Nmod : ℤ)) * (d₁ : ℤ) ^ 2) =
      ((d₂ : ℤ) - (d₁ : ℤ)) * (((Nmod : ℤ) - 4 * (f0 : ℤ)) +
        (1 + (Nat.gcd 3 Nmod : ℤ)) * ((d₂ : ℤ) + (d₁ : ℤ))) := by ring
    have hnn : 0 ≤ ((d₂ : ℤ) - (d₁ : ℤ)) * (((Nmod : ℤ) - 4 * (f0 : ℤ)) +
        (1 + (Nat.gcd 3 Nmod : ℤ)) * ((d₂ : ℤ) + (d₁ : ℤ))) := by
      have : (0 : ℤ) ≤ (Nmod : ℤ) - 4 * (f0 : ℤ) := by omega
      have : (0 : ℤ) ≤ (d₂ : ℤ) - (d₁ : ℤ) := by omega
      positivity
    linarith
  exact_mod_cast hz

/-- Exact O(1) worst-case `pc_max` for `f0` and degree bound `min d_max f0` (when `4 * f0 ≤ Nmod`). -/
def npPcMax (Nmod f0 d_max : ℕ) : ℕ :=
  cyc_pair_cost Nmod f0 (min d_max f0)

private lemma pc_le_npPcMax {Nmod f0 d_max d : ℕ} (h4 : 4 * f0 ≤ Nmod) (h2 : d ≤ min d_max f0) :
    cyc_pair_cost Nmod f0 d ≤ npPcMax Nmod f0 d_max :=
  cyc_pair_cost_mono_d h4 h2 (min_le_right _ _)

/-- One universal min-degree DS step bound (`dd`, `vv`, `ee`) via exact O(1) piecewise convexity. -/
def npStepUB (Nmod vv ee dd j ub_prev ub_cur r : ℕ) : ℕ :=
  let f0_min := min (ee - 1) (ceilDiv (j * (dd - (vv - j))) 2)
  let f0_max := min (ee - 1) (j * (j - 1) / 2)
  let k_j := dd - (vv - 1 - j)
  let d_max := j - 1
  if r = 0 then (if 1 ≤ k_j then Nmod - (2 * f0_min + 1) else Nmod - j) * ub_cur
  else
    let np := k_j * (k_j - 1) / 2
    let den := r * (r + 1)
    let evalFn (f0 : ℕ) : ℕ :=
      let c1 := den * (Nmod - j) + 2 * r * k_j * j - 2 * r * k_j * (2 * f0 + 1)
      c1 * ub_cur + 2 * np * cyc_pair_cost Nmod f0 (min d_max f0) * ub_prev
    let f0_mid := min (max f0_min d_max) f0_max
    let wc := max (evalFn f0_min) (max (evalFn f0_mid) (evalFn f0_max))
    ceilDiv wc den

def npRValid (Nmod vv ee dd : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | r :: rs, j =>
    let f0_min := min (ee - 1) (ceilDiv (j * (dd - (vv - j))) 2)
    let f0_max := min (ee - 1) (j * (j - 1) / 2)
    let k_j := dd - (vv - 1 - j)
    let ok := if r = 0 then true
      else decide (2 ≤ j ∧ 2 ≤ k_j ∧ 1 ≤ f0_min ∧ 4 * f0_max ≤ Nmod ∧
        2 * r * k_j * (2 * f0_max + 1) ≤ r * (r + 1) * (Nmod - j) + 2 * r * k_j * j)
    ok && npRValid Nmod vv ee dd rs (j + 1)

def npUBAux (Nmod vv ee dd : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, ub_cur => ub_cur
  | r :: rs, j, ub_prev, ub_cur =>
    npUBAux Nmod vv ee dd rs (j + 1) ub_cur (npStepUB Nmod vv ee dd j ub_prev ub_cur r)

/-- Induced-subgraph `Idist0` on vertex subset `S ⊆ Fin vv` (`f` zeroed outside `S` for canonical counting). -/
noncomputable def Idist0Sub {vv r m : ℕ} (H : SimpleGraph (Fin vv)) [DecidableRel H.Adj]
    (S : Finset (Fin vv)) (v₀ : Fin vv) : Finset (Fin vv → ZMod (2 * r * m + 1)) := by
  classical
  exact Finset.univ.filter (fun f =>
    f v₀ = 0 ∧ (∀ x ∉ S, f x = 0) ∧
    (∀ u ∈ S, ∀ v ∈ S, f u = f v → u = v) ∧
    (∀ u₁ ∈ S, ∀ v₁ ∈ S, ∀ u₂ ∈ S, ∀ v₂ ∈ S, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
      absDist r m (f u₁) (f v₁) = absDist r m (f u₂) (f v₂) → s(u₁, v₁) = s(u₂, v₂)))

private lemma card_Idist0Sub_eq_Idist0 {vv r m : ℕ} (H : SimpleGraph (Fin vv)) [DecidableRel H.Adj]
    (v₀ : Fin vv) :
    (Idist0Sub (r := r) (m := m) H Finset.univ v₀).card = (Idist0 (r := r) (m := m) H v₀).card := by
  classical
  refine Finset.card_bij (fun f _ => f) ?_ (fun _ _ _ _ h => h) ?_
  · intro f hf; rcases (mem_filter.mp hf).2 with ⟨h0, _, hinj, hd⟩
    exact mem_filter.mpr ⟨mem_univ _, h0, fun u v h => hinj u (mem_univ _) v (mem_univ _) h,
      fun u₁ v₁ u₂ v₂ h1 h2 ha => hd u₁ (mem_univ _) v₁ (mem_univ _) u₂ (mem_univ _) v₂ (mem_univ _) h1 h2 ha⟩
  · intro f hf; rcases (mem_filter.mp hf).2 with ⟨h0, hinj, hd⟩
    exact ⟨f, mem_filter.mpr ⟨mem_univ _, h0, fun _ h => absurd (mem_univ _) h,
      fun u _ v _ h => hinj h, fun u₁ _ v₁ _ u₂ _ v₂ _ h1 h2 ha => hd u₁ v₁ u₂ v₂ h1 h2 ha⟩, rfl⟩

/-- Induced-subgraph `Idist0Sub` upper bound matching `npStepUB`. -/
private lemma card_Idist0Sub_step {vv r_col m_col ee dd j ub_prev ub_cur : ℕ}
    (hm : 1 ≤ m_col) (hr : 1 ≤ r_col) (hj : 1 ≤ j) (hjv : j + 1 ≤ vv)
    (H : SimpleGraph (Fin vv)) [DecidableRel H.Adj]
    (hE : H.edgeFinset.card = ee) (hdeg : ∀ u, dd ≤ H.degree u)
    (hprev : 2 ≤ j → ∀ S' : Finset (Fin vv), S'.card = j - 1 → ∀ v₀ ∈ S',
      (Idist0Sub (r := r_col) (m := m_col) H S' v₀).card ≤ ub_prev)
    (hcur : ∀ S₀ : Finset (Fin vv), S₀.card = j → ∀ v₀ ∈ S₀,
      (Idist0Sub (r := r_col) (m := m_col) H S₀ v₀).card ≤ ub_cur)
    (r : ℕ) (hvalid : (if r = 0 then true else
      decide (2 ≤ j ∧ 2 ≤ dd - (vv - 1 - j) ∧ 1 ≤ min (ee - 1) (ceilDiv (j * (dd - (vv - j))) 2) ∧
        4 * min (ee - 1) (j * (j - 1) / 2) ≤ 2 * r_col * m_col + 1 ∧
        2 * r * (dd - (vv - 1 - j)) * (2 * min (ee - 1) (j * (j - 1) / 2) + 1) ≤
        r * (r + 1) * (2 * r_col * m_col + 1 - j) + 2 * r * (dd - (vv - 1 - j)) * j)) = true)
    (S : Finset (Fin vv)) (hSc : S.card = j + 1) (v₀ : Fin vv) (hv₀ : v₀ ∈ S) :
    (Idist0Sub (r := r_col) (m := m_col) H S v₀).card ≤
      npStepUB (2 * r_col * m_col + 1) vv ee dd j ub_prev ub_cur r := by
  classical
  let Nmod := 2 * r_col * m_col + 1
  have : NeZero Nmod := ⟨by omega⟩
  have hpick_w : ∃ w ∈ S, w ≠ v₀ := by
    have hpos : 0 < (S.erase v₀).card := by rw [Finset.card_erase_of_mem hv₀, hSc]; omega
    rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
    exact ⟨w, (mem_erase.mp hw).2, (mem_erase.mp hw).1⟩
  rcases hpick_w with ⟨w, hwS, hwne⟩
  let S₀ := S.erase w
  have hS₀_c : S₀.card = j := by rw [Finset.card_erase_of_mem hwS, hSc]; omega
  have hv₀' : v₀ ∈ S₀ := mem_erase.mpr ⟨hwne.symm, hv₀⟩
  let eS : Fin j ≃ S₀ := (Fintype.equivFinOfCardEq (by simp [hS₀_c])).symm
  let H₀ : SimpleGraph (Fin j) :=
    { Adj := fun x y => H.Adj (eS x).val (eS y).val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => H.loopless.irrefl (eS x).val h⟩ }
  let : DecidableRel H₀.Adj := fun x y => inferInstanceAs (Decidable (H.Adj (eS x).val (eS y).val))
  let v0_idx : Fin j := eS.symm ⟨v₀, hv₀'⟩
  have hv0_eq : (eS v0_idx).val = v₀ := congrArg Subtype.val (eS.apply_symm_apply ⟨v₀, hv₀'⟩)
  let N : Finset (Fin j) := Finset.univ.filter (fun i => H.Adj w (eS i).val)
  let I0 := Idist0 (r := r_col) (m := m_col) H₀ v0_idx
  have hI0_eq : I0.card = (Idist0Sub (r := r_col) (m := m_col) H S₀ v₀).card := by
    refine Finset.card_bij (fun f _ x => if hx : x ∈ S₀ then f (eS.symm ⟨x, hx⟩) else 0) ?_ ?_ ?_
    · intro f hf; rcases (mem_filter.mp hf).2 with ⟨hf0, hfd⟩
      refine mem_filter.mpr ⟨mem_univ _, by simp [hv₀', show eS.symm ⟨v₀, hv₀'⟩ = v0_idx from rfl, hf0],
        fun x hx => by simp [hx], fun u hu v hv heq => by
          simp only [hu, hv, ↓reduceDIte] at heq
          have := eS.symm.injective (hfd.1 heq); exact congrArg Subtype.val this,
        fun u₁ h1 v₁ h1' u₂ h2 v₂ h2' ha1 ha2 hd => by
          simp only [h1, h1', h2, h2', ↓reduceDIte] at hd
          have ha1' : H₀.Adj (eS.symm ⟨u₁, h1⟩) (eS.symm ⟨v₁, h1'⟩) := by
            change H.Adj _ _; simpa using ha1
          have ha2' : H₀.Adj (eS.symm ⟨u₂, h2⟩) (eS.symm ⟨v₂, h2'⟩) := by
            change H.Adj _ _; simpa using ha2
          have hs := hfd.2 _ _ _ _ ha1' ha2' hd
          rcases Sym2.eq_iff.mp hs with ⟨p, q⟩ | ⟨p, q⟩
          · rw [show u₁ = u₂ from congrArg Subtype.val (eS.symm.injective p),
                show v₁ = v₂ from congrArg Subtype.val (eS.symm.injective q)]
          · rw [show u₁ = v₂ from congrArg Subtype.val (eS.symm.injective p),
                show v₁ = u₂ from congrArg Subtype.val (eS.symm.injective q), Sym2.eq_swap]⟩
    · intro f₁ _ f₂ _ heq; funext i
      have := congrFun heq (eS i).val
      simp only [(eS i).property, ↓reduceDIte] at this
      simpa using this
    · intro g hg; rcases (mem_filter.mp hg).2 with ⟨hg0, _, hginj, hgd⟩
      refine ⟨fun i => g (eS i).val, mem_filter.mpr ⟨mem_univ _, by change g (eS v0_idx).val = 0; rw [hv0_eq, hg0],
        fun i₁ i₂ h => eS.injective (Subtype.ext (hginj _ (eS i₁).property _ (eS i₂).property h)),
        fun u₁ v₁ u₂ v₂ h1 h2 hd => by
          have hs := hgd _ (eS u₁).property _ (eS v₁).property _ (eS u₂).property _ (eS v₂).property h1 h2 hd
          rcases Sym2.eq_iff.mp hs with ⟨p, q⟩ | ⟨p, q⟩
          · rw [eS.injective (Subtype.ext p), eS.injective (Subtype.ext q)]
          · rw [eS.injective (Subtype.ext p), eS.injective (Subtype.ext q), Sym2.eq_swap]⟩, ?_⟩
      funext x; by_cases hx : x ∈ S₀
      · simp [hx]
      · simp [hx, (mem_filter.mp hg).2.2.1 x hx]
  have hI0_le : I0.card ≤ ub_cur := hI0_eq ▸ hcur S₀ hS₀_c v₀ hv₀'
  have hdeg_in_S₀ : ∀ u ∈ S₀, dd - (vv - j) ≤ (S₀.filter (H.Adj u)).card := fun u hu => by
    have hsplit : H.neighborFinset u ⊆ (S₀.filter (H.Adj u)) ∪ (Finset.univ \ S₀) := fun z hz => by
      by_cases hzs : z ∈ S₀
      · exact mem_union_left _ (mem_filter.mpr ⟨hzs, (SimpleGraph.mem_neighborFinset _ _ _).mp hz⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hzs⟩)
    have h1 := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS₀_c] at h1
    have hdu : dd ≤ (H.neighborFinset u).card := hdeg u
    omega
  have hk_le : dd - (vv - 1 - j) ≤ N.card := by
    have hsplit : H.neighborFinset w ⊆ (S₀.filter (H.Adj w)) ∪ (Finset.univ \ S) := fun z hz => by
      by_cases hzs : z ∈ S₀
      · exact mem_union_left _ (mem_filter.mpr ⟨hzs, (SimpleGraph.mem_neighborFinset _ _ _).mp hz⟩)
      · have hzw : z ≠ w := (H.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hz)).symm
        exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, fun h => hzs (mem_erase.mpr ⟨hzw, h⟩)⟩)
    have h1 := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hSc] at h1
    have hdw : dd ≤ (H.neighborFinset w).card := hdeg w
    have hN_eq : N.card = (S₀.filter (H.Adj w)).card :=
      Finset.card_bij (fun i _ => (eS i).val)
        (fun i hi => mem_filter.mpr ⟨(eS i).property, (mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => eS.injective (Subtype.ext h))
        (fun z hz => ⟨eS.symm ⟨z, (mem_filter.mp hz).1⟩,
          mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hz).2⟩, by simp⟩)
    omega
  let f0 := H₀.edgeFinset.card
  have hf0_min : min (ee - 1) (ceilDiv (j * (dd - (vv - j))) 2) ≤ f0 := by
    have hhand := H₀.sum_degrees_eq_twice_card_edges
    have hdeg_i : ∀ i : Fin j, dd - (vv - j) ≤ H₀.degree i := fun i => by
      have heq : H₀.degree i = (S₀.filter (H.Adj (eS i).val)).card :=
        Finset.card_bij (fun y _ => (eS y).val)
          (fun y hy => mem_filter.mpr ⟨(eS y).property, (SimpleGraph.mem_neighborFinset H₀ i y).mp hy⟩)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
          (fun z hz => ⟨eS.symm ⟨z, (mem_filter.mp hz).1⟩,
            (SimpleGraph.mem_neighborFinset _ _ _).mpr (by change H.Adj _ _; simpa using (mem_filter.mp hz).2), by simp⟩)
      rw [heq]; exact hdeg_in_S₀ (eS i).val (eS i).property
    have hsum : j * (dd - (vv - j)) ≤ 2 * f0 := by
      calc j * (dd - (vv - j)) = ∑ _i : Fin j, (dd - (vv - j)) := by simp
        _ ≤ ∑ i : Fin j, H₀.degree i := Finset.sum_le_sum fun i _ => hdeg_i i
        _ = 2 * f0 := hhand
    have hc_le : ceilDiv (j * (dd - (vv - j))) 2 ≤ f0 := by
      unfold ceilDiv; omega
    exact (min_le_right _ _).trans hc_le
  have hf0_max_gen : f0 ≤ j * (j - 1) / 2 := by
    have hh := H₀.sum_degrees_eq_twice_card_edges
    have hsub : ∀ i : Fin j, H₀.degree i ≤ j - 1 := fun i => by
      rw [SimpleGraph.degree]
      have := Finset.card_le_card (show H₀.neighborFinset i ⊆ Finset.univ.erase i from
        fun y hy => mem_erase.mpr ⟨(H₀.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)).symm, mem_univ _⟩)
      simpa [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin] using this
    have hsum : 2 * f0 ≤ j * (j - 1) := by
      calc 2 * f0 = ∑ i : Fin j, H₀.degree i := hh.symm
        _ ≤ ∑ _i : Fin j, (j - 1) := Finset.sum_le_sum fun i _ => hsub i
        _ = j * (j - 1) := by simp
    omega
  have hmap : (Idist0Sub (r := r_col) (m := m_col) H S v₀).card ≤
      ∑ g ∈ I0, ((Finset.univ \ Finset.univ.image g).filter (fun x => ∀ i ∈ N, x ∉ cyclicForbSet H₀ g i)).card := by
    let Ext := I0.biUnion (fun g =>
      ((Finset.univ \ Finset.univ.image g).filter (fun x => ∀ i ∈ N, x ∉ cyclicForbSet H₀ g i)).image (fun x => (g, x)))
    have hExt : Ext.card = ∑ g ∈ I0, ((Finset.univ \ Finset.univ.image g).filter
        (fun x => ∀ i ∈ N, x ∉ cyclicForbSet H₀ g i)).card := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun _ _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro f₁ _ f₂ _ hne; exact Finset.disjoint_left.mpr fun ⟨_, _⟩ ha hb => by
          rcases mem_image.mp ha with ⟨_, _, ea⟩; rcases mem_image.mp hb with ⟨_, _, eb⟩
          exact hne ((Prod.mk.inj ea).1.trans (Prod.mk.inj eb).1.symm)
    rw [← hExt]
    refine Finset.card_le_card_of_injOn (fun f => (fun i => f (eS i).val, f w)) ?_ ?_
    · intro f hf; rcases (mem_filter.mp hf).2 with ⟨hf0, _, hfinj, hfd⟩
      have hsubS : ∀ i : Fin j, (eS i).val ∈ S := fun i => (mem_erase.mp (eS i).property).2
      have hg_in : (fun i => f (eS i).val) ∈ I0 :=
        mem_filter.mpr ⟨mem_univ _, by change f (eS v0_idx).val = 0; rw [hv0_eq, hf0],
          fun i₁ i₂ h => eS.injective (Subtype.ext (hfinj _ (hsubS i₁) _ (hsubS i₂) h)),
          fun u₁ v₁ u₂ v₂ h1 h2 hd => by
            have hs := hfd _ (hsubS u₁) _ (hsubS v₁) _ (hsubS u₂) _ (hsubS v₂) h1 h2 hd
            rcases Sym2.eq_iff.mp hs with ⟨p, q⟩ | ⟨p, q⟩
            · rw [eS.injective (Subtype.ext p), eS.injective (Subtype.ext q)]
            · rw [eS.injective (Subtype.ext p), eS.injective (Subtype.ext q), Sym2.eq_swap]⟩
      refine Finset.mem_coe.mpr (mem_biUnion.mpr ⟨_, hg_in, mem_image.mpr ⟨f w,
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hm' => by
          rcases mem_image.mp hm' with ⟨i, _, hi⟩
          exact (mem_erase.mp (eS i).property).1 (hfinj _ (hsubS i) w hwS hi)⟩,
        fun i hi hforb => by
          have hadj_wi := (mem_filter.mp hi).2
          have hne_i : f w ≠ f (eS i).val := fun h =>
            (mem_erase.mp (eS i).property).1 (hfinj w hwS _ (hsubS i) h).symm
          unfold cyclicForbSet at hforb
          rcases mem_image.mp ((mem_insert.mp hforb).resolve_left hne_i) with ⟨s, hs, hsub⟩
          have hd : ∃ ed ∈ H₀.edgeFinset, absDist r_col m_col (f w) (f (eS i).val) =
              absDist r_col m_col (f (eS ed.out.1).val) (f (eS ed.out.2).val) := by
            unfold cyclicDiffSet at hs
            rcases mem_union.mp hs with h | h <;> rcases mem_image.mp h with ⟨ed, hed, rfl⟩
            · exact ⟨ed, hed, (absDist_eq_iff _ _ _ _).mpr (Or.inl (by linear_combination -hsub))⟩
            · exact ⟨ed, hed, (absDist_eq_iff _ _ _ _).mpr (Or.inr (by linear_combination -hsub))⟩
          rcases hd with ⟨ed, hed, had⟩
          have hs_eq := hfd _ (hsubS ed.out.1) _ (hsubS ed.out.2) w hwS _ (hsubS i) (edge_out_adj hed) hadj_wi had.symm
          rcases Sym2.eq_iff.mp hs_eq with ⟨p, _⟩ | ⟨_, q⟩
          · exact (mem_erase.mp (eS ed.out.1).property).1 p
          · exact (mem_erase.mp (eS ed.out.2).property).1 q⟩, rfl⟩⟩)
    · intro f₁ hf₁ f₂ hf₂ heq; rcases Prod.mk.inj heq with ⟨hg, hw⟩
      funext x; by_cases hxs : x ∈ S
      · by_cases hxw : x = w
        · subst hxw; exact hw
        · have hx0 : x ∈ S₀ := mem_erase.mpr ⟨hxw, hxs⟩
          have := congrFun hg (eS.symm ⟨x, hx0⟩); simpa using this
      · exact ((mem_filter.mp hf₁).2.2.1 x hxs).trans ((mem_filter.mp hf₂).2.2.1 x hxs).symm
  by_cases hr0 : r = 0
  · subst hr0; dsimp only [npStepUB]; rw [if_pos rfl]
    by_cases hk1 : 1 ≤ dd - (vv - 1 - j)
    · rw [if_pos hk1]
      rcases Finset.card_pos.mp (by omega : 0 < N.card) with ⟨i0, hi0⟩
      refine hmap.trans ?_
      calc _ ≤ ∑ g ∈ I0, (Finset.univ \ cyclicForbSet H₀ g i0).card :=
              Finset.sum_le_sum fun g _ => Finset.card_le_card fun x hx => by
                simp only [mem_filter, mem_sdiff, mem_univ, true_and] at hx ⊢; exact hx.2 i0 hi0
        _ = ∑ _g ∈ I0, (Nmod - (2 * f0 + 1)) := Finset.sum_congr rfl fun g hg => by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
                  card_cyclicForbSet_eq H₀ (mem_filter.mp hg).2.2 i0]
        _ = (Nmod - (2 * f0 + 1)) * I0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Nat.mul_le_mul (by omega) hI0_le
    · rw [if_neg hk1]
      refine hmap.trans ?_
      calc _ ≤ ∑ g ∈ I0, (Finset.univ \ Finset.univ.image g).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)
        _ = ∑ _g ∈ I0, (Nmod - j) := Finset.sum_congr rfl fun g hg => by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
                  Finset.card_image_of_injective _ (mem_filter.mp hg).2.2.1, Finset.card_univ, Fintype.card_fin]
        _ = (Nmod - j) * I0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ hI0_le
  · rw [if_neg hr0, decide_eq_true_eq] at hvalid
    rcases hvalid with ⟨hj2, hk2, hf0m1, h4max, hlin_ok⟩
    have hf0_max : f0 ≤ min (ee - 1) (j * (j - 1) / 2) := by
      refine le_min ?_ hf0_max_gen
      rcases Finset.card_pos.mp (by omega : 0 < N.card) with ⟨i0, hi0⟩
      have hnot : s(w, (eS i0).val) ∉ H₀.edgeFinset.image (Sym2.map (fun i => (eS i).val)) := by
        intro hmem; rcases mem_image.mp hmem with ⟨ed, _, heq⟩
        induction ed using Sym2.ind with | _ x y =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨p, _⟩ | ⟨_, q⟩
          · exact (mem_erase.mp (eS x).property).1 p
          · exact (mem_erase.mp (eS y).property).1 q
      have hin_H : insert s(w, (eS i0).val) (H₀.edgeFinset.image (Sym2.map (fun i => (eS i).val))) ⊆ H.edgeFinset := by
        intro ed hed; rcases mem_insert.mp hed with rfl | hed
        · exact SimpleGraph.mem_edgeFinset.mpr (mem_filter.mp hi0).2
        · rcases mem_image.mp hed with ⟨ed', hed', rfl⟩
          induction ed' using Sym2.ind with | _ x y =>
            exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeFinset (G := H₀)).mp hed')
      have hc := Finset.card_le_card hin_H
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn (fun e₁ _ e₂ _ heq => by
        induction e₁ using Sym2.ind with | _ a1 b1 =>
        induction e₂ using Sym2.ind with | _ a2 b2 =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq ⊢
          rcases heq with ⟨p, q⟩ | ⟨p, q⟩
          · exact Or.inl ⟨eS.injective (Subtype.ext p), eS.injective (Subtype.ext q)⟩
          · exact Or.inr ⟨eS.injective (Subtype.ext p), eS.injective (Subtype.ext q)⟩), hE] at hc
      omega
    let k_j := dd - (vv - 1 - j)
    let d_max := j - 1
    let pc_max := npPcMax Nmod f0 d_max
    let np := k_j * (k_j - 1) / 2
    -- Shrink `N` to a subset `N'` of exact size `k_j` (monotone in avoiding fewer sets!)
    rcases Finset.exists_subset_card_eq hk_le with ⟨N', hN'sub, hN'c⟩
    have hmap' : (Idist0Sub (r := r_col) (m := m_col) H S v₀).card ≤
        ∑ g ∈ I0, ((Finset.univ \ Finset.univ.image g).filter (fun x => ∀ i ∈ N', x ∉ cyclicForbSet H₀ g i)).card :=
      hmap.trans (Finset.sum_le_sum fun g _ => Finset.card_le_card fun x hx =>
        mem_filter.mpr ⟨(mem_filter.mp hx).1, fun i hi => (mem_filter.mp hx).2 i (hN'sub hi)⟩)
    have hpair_total : ∑ g ∈ I0, ∑ p ∈ N'.offDiag,
        ((cyclicForbSet H₀ g p.1 ∩ cyclicForbSet H₀ g p.2) \ Finset.univ.image g).card ≤
        2 * np * pc_max * ub_prev := by
      rw [Finset.sum_comm]
      have hoff_c : N'.offDiag.card = 2 * np := by
        rw [Finset.offDiag_card, hN'c]
        exact two_mul_div_two_mul_pred k_j
      have hterm : ∀ p ∈ N'.offDiag,
          ∑ g ∈ I0, ((cyclicForbSet H₀ g p.1 ∩ cyclicForbSet H₀ g p.2) \ Finset.univ.image g).card ≤
          pc_max * ub_prev := by
        intro p hp; rcases mem_offDiag.mp hp with ⟨_, _, hne⟩
        have hpick : ∃ (px qx : Fin j), px ≠ v0_idx ∧ px ≠ qx ∧ s(px, qx) = s(p.1, p.2) := by
          by_cases h1 : p.1 = v0_idx
          · exact ⟨p.2, p.1, h1 ▸ hne.symm, hne.symm, Sym2.eq_swap⟩
          · exact ⟨p.1, p.2, h1, hne, rfl⟩
        rcases hpick with ⟨px, qx, hpx0, hpxq, hseq⟩
        have heq_s : ∀ (g : Fin j → ZMod Nmod), cyclicForbSet H₀ g p.1 ∩ cyclicForbSet H₀ g p.2 =
            cyclicForbSet H₀ g px ∩ cyclicForbSet H₀ g qx := fun g => by
          rcases Sym2.eq_iff.mp hseq with ⟨a, b⟩ | ⟨a, b⟩
          · rw [a, b]
          · rw [a, b, Finset.inter_comm]
        simp_rw [heq_s]
        have hj_eq : j = (j - 1) + 1 := by omega
        have hcp : ∀ (n k : ℕ) (hn : n = k + 1) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
            (v0x px' qx' : Fin n) (h0 : px' ≠ v0x) (hq : px' ≠ qx'),
            ∑ g ∈ Idist0 (r := r_col) (m := m_col) G v0x,
              ((cyclicForbSet G g px' ∩ cyclicForbSet G g qx') \ Finset.univ.image g).card ≤
            cyc_pair_cost Nmod G.edgeFinset.card (G.degree px') *
              (Idist0 (r := r_col) (m := m_col) (delV (hn ▸ G) (hn ▸ px'))
                (Classical.choose (Fin.exists_succAbove_eq (castFin_ne' hn h0).symm))).card := by
          intro n k hn G _ v0x px' qx' h0 hq; subst hn
          exact cyclic_restricted_pair_out_le hm hr G v0x px' qx' h0 hq
        have hraw := hcp j (j - 1) hj_eq H₀ v0_idx px qx hpx0 hpxq
        have hdp_max : H₀.degree px ≤ min d_max f0 := by
          refine le_min ?_ ?_
          · rw [SimpleGraph.degree]
            have := Finset.card_le_card (show H₀.neighborFinset px ⊆ Finset.univ.erase px from
              fun y hy => mem_erase.mpr ⟨(H₀.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)).symm, mem_univ _⟩)
            simpa [Finset.card_erase_of_mem (mem_univ px), Finset.card_univ, Fintype.card_fin] using this
          · rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_le_card_of_injOn (fun y => s(px, y))
              (fun y hy => by
                have hadj : H₀.Adj px y := (SimpleGraph.mem_neighborFinset H₀ px y).mp (Finset.mem_coe.mp hy)
                exact Finset.mem_coe.mpr (SimpleGraph.mem_edgeFinset.mpr hadj))
              (fun y₁ hy₁ _ _ h => by
                rcases Sym2.eq_iff.mp h with ⟨_, e⟩ | ⟨_, e2⟩
                · exact e
                · exact absurd e2.symm (H₀.ne_of_adj ((SimpleGraph.mem_neighborFinset H₀ px y₁).mp (Finset.mem_coe.mp hy₁))))
        have hId_del : (Idist0 (r := r_col) (m := m_col) (delV (hj_eq ▸ H₀) (hj_eq ▸ px))
            (Classical.choose (Fin.exists_succAbove_eq (castFin_ne' hj_eq hpx0).symm))).card ≤ ub_prev := by
          let S' := S₀.erase (eS px).val
          have hS'c : S'.card = j - 1 := by rw [Finset.card_erase_of_mem (eS px).property, hS₀_c]
          have hv0S' : v₀ ∈ S' := mem_erase.mpr ⟨fun h => hpx0 (eS.injective (Subtype.ext (h.symm.trans hv0_eq.symm))), hv₀'⟩
          have hle_sub : (Idist0 (r := r_col) (m := m_col) (delV (hj_eq ▸ H₀) (hj_eq ▸ px))
              (Classical.choose (Fin.exists_succAbove_eq (castFin_ne' hj_eq hpx0).symm))).card ≤
              (Idist0Sub (r := r_col) (m := m_col) H S' v₀).card := by
            let v0' := Classical.choose (Fin.exists_succAbove_eq (castFin_ne' hj_eq hpx0).symm)
            have hv0' : (hj_eq ▸ px).succAbove v0' = hj_eq ▸ v0_idx :=
              Classical.choose_spec (Fin.exists_succAbove_eq (castFin_ne' hj_eq hpx0).symm)
            let ι (x : Fin (j - 1)) : Fin j := hj_eq.symm ▸ (hj_eq ▸ px).succAbove x
            have hι_mem : ∀ x : Fin (j - 1), (eS (ι x)).val ∈ S' := fun x =>
              mem_erase.mpr ⟨fun h => Fin.succAbove_ne (hj_eq ▸ px) x
                ((castFin_symm_eq hj_eq _ _).mp (eS.injective (Subtype.ext h))), (eS (ι x)).property⟩
            have hι_inj : Function.Injective ι := fun _ _ h =>
              Fin.succAbove_right_injective ((castFin_eq_iff hj_eq.symm _ _).mp h)
            have hι_v0 : ι v0' = v0_idx := (castFin_symm_eq hj_eq _ _).mpr hv0'
            let emb (g : Fin (j - 1) → ZMod Nmod) (z : Fin vv) : ZMod Nmod :=
              if hz : ∃ x : Fin (j - 1), (eS (ι x)).val = z then g (Classical.choose hz) else 0
            refine Finset.card_le_card_of_injOn emb ?_ ?_
            · intro g hg; rcases (mem_filter.mp hg).2 with ⟨hg0, hgd⟩
              have heval : ∀ x, emb g (eS (ι x)).val = g x := fun x => by
                have hex : ∃ y : Fin (j - 1), (eS (ι y)).val = (eS (ι x)).val := ⟨x, rfl⟩
                dsimp [emb]; rw [dif_pos hex]
                congr 1; exact hι_inj (eS.injective (Subtype.ext (Classical.choose_spec hex)))
              have hS'_eq : ∀ z ∈ S', ∃ x : Fin (j - 1), (eS (ι x)).val = z := fun z hz => by
                rcases mem_erase.mp hz with ⟨hne', hz0⟩
                let i := eS.symm ⟨z, hz0⟩
                have hip : i ≠ px := fun h => hne' (by simpa [i] using congrArg (fun t => (eS t).val) h)
                rcases Fin.exists_succAbove_eq (castFin_ne' hj_eq hip) with ⟨x, hx⟩
                exact ⟨x, by change (eS (hj_eq.symm ▸ (hj_eq ▸ px).succAbove x)).val = z
                             rw [hx, castFin_right_left hj_eq i]
                             exact congrArg Subtype.val (eS.apply_symm_apply ⟨z, hz0⟩)⟩
              refine Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
                by rw [← hv0_eq, ← hι_v0, heval, hg0],
                fun z hz => by dsimp [emb]; rw [dif_neg fun ⟨x, hx⟩ => hz (hx ▸ hι_mem x)],
                fun u hu v hv heq => by
                  rcases hS'_eq u hu with ⟨x, rfl⟩; rcases hS'_eq v hv with ⟨y, rfl⟩
                  rw [heval, heval] at heq; rw [hgd.1 heq],
                fun u₁ h1 v₁ h1' u₂ h2 v₂ h2' ha1 ha2 hd => by
                  rcases hS'_eq u₁ h1 with ⟨x₁, rfl⟩; rcases hS'_eq v₁ h1' with ⟨y₁, rfl⟩
                  rcases hS'_eq u₂ h2 with ⟨x₂, rfl⟩; rcases hS'_eq v₂ h2' with ⟨y₂, rfl⟩
                  rw [heval, heval, heval, heval] at hd
                  have ha1' : (delV (hj_eq ▸ H₀) (hj_eq ▸ px)).Adj x₁ y₁ := by
                    change (hj_eq ▸ H₀).Adj ((hj_eq ▸ px).succAbove x₁) ((hj_eq ▸ px).succAbove y₁)
                    rw [adj_castGraph hj_eq H₀]; exact ha1
                  have ha2' : (delV (hj_eq ▸ H₀) (hj_eq ▸ px)).Adj x₂ y₂ := by
                    change (hj_eq ▸ H₀).Adj ((hj_eq ▸ px).succAbove x₂) ((hj_eq ▸ px).succAbove y₂)
                    rw [adj_castGraph hj_eq H₀]; exact ha2
                  rcases Sym2.eq_iff.mp (hgd.2 _ _ _ _ ha1' ha2' hd) with ⟨p, q⟩ | ⟨p, q⟩
                  · rw [p, q]
                  · rw [p, q, Sym2.eq_swap]⟩)
            · intro g₁ _ g₂ _ heq; funext x
              have := congrFun heq (eS (ι x)).val
              have he1 : emb g₁ (eS (ι x)).val = g₁ x := by
                have hex : ∃ y, (eS (ι y)).val = (eS (ι x)).val := ⟨x, rfl⟩
                dsimp [emb]; rw [dif_pos hex]; congr 1; exact hι_inj (eS.injective (Subtype.ext (Classical.choose_spec hex)))
              have he2 : emb g₂ (eS (ι x)).val = g₂ x := by
                have hex : ∃ y, (eS (ι y)).val = (eS (ι x)).val := ⟨x, rfl⟩
                dsimp [emb]; rw [dif_pos hex]; congr 1; exact hι_inj (eS.injective (Subtype.ext (Classical.choose_spec hex)))
              rw [he1, he2] at this; exact this
          exact hle_sub.trans (hprev hj2 S' hS'c v₀ hv0S')
        exact hraw.trans (Nat.mul_le_mul (pc_le_npPcMax (by omega : 4 * f0 ≤ Nmod) hdp_max) hId_del)
      calc _ ≤ ∑ _p ∈ N'.offDiag, (pc_max * ub_prev) := Finset.sum_le_sum hterm
        _ = 2 * np * pc_max * ub_prev := by rw [Finset.sum_const, smul_eq_mul, hoff_c]; ring
    let den := r * (r + 1)
    have hden_pos : 0 < den := Nat.mul_pos (Nat.pos_of_ne_zero hr0) (Nat.succ_pos r)
    have hds_sum := Finset.sum_le_sum (s := I0) fun g _ =>
      card_avoid_restricted_ds (Finset.univ \ Finset.univ.image g) N' (cyclicForbSet H₀ g) r
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hds_sum
    have hU_sum : ∑ g ∈ I0, (Finset.univ \ Finset.univ.image g).card = (Nmod - j) * I0.card := by
      rw [Finset.sum_congr rfl fun g hg => by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
            Finset.card_image_of_injective _ (mem_filter.mp hg).2.2.1, Finset.card_univ, Fintype.card_fin],
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hpe : ∀ g ∈ I0, ∑ p ∈ N'.offDiag,
        ((cyclicForbSet H₀ g p.1 ∩ cyclicForbSet H₀ g p.2) ∩ (Finset.univ \ Finset.univ.image g)).card =
        ∑ p ∈ N'.offDiag, ((cyclicForbSet H₀ g p.1 ∩ cyclicForbSet H₀ g p.2) \ Finset.univ.image g).card :=
      fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1; ext x; simp [mem_sdiff, mem_inter, and_assoc]
    rw [hU_sum, Finset.sum_congr rfl hpe, ← mul_assoc (r * (r + 1)) (Nmod - j) I0.card] at hds_sum
    have hV0_total : ∑ g ∈ I0, ∑ i ∈ N', (cyclicForbSet H₀ g i ∩ Finset.univ.image g).card ≤ k_j * j * I0.card := by
      calc _ ≤ ∑ _g ∈ I0, ∑ _i ∈ N', j := Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun i _ =>
              (Finset.card_le_card Finset.inter_subset_right).trans
                (Finset.card_image_le.trans_eq (by simp [Fintype.card_fin]))
        _ = k_j * j * I0.card := by simp [hN'c]; ring
    have hpart_forb : (∑ g ∈ I0, ∑ i ∈ N', (cyclicForbSet H₀ g i ∩ (Finset.univ \ Finset.univ.image g)).card) +
        (∑ g ∈ I0, ∑ i ∈ N', (cyclicForbSet H₀ g i ∩ Finset.univ.image g).card) = k_j * (2 * f0 + 1) * I0.card := by
      rw [← Finset.sum_add_distrib]
      calc _ = ∑ g ∈ I0, ∑ i ∈ N', ((cyclicForbSet H₀ g i ∩ (Finset.univ \ Finset.univ.image g)).card +
              (cyclicForbSet H₀ g i ∩ Finset.univ.image g).card) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib.symm
        _ = ∑ _g ∈ I0, ∑ _i ∈ N', (2 * f0 + 1) := Finset.sum_congr rfl fun g hg =>
              Finset.sum_congr rfl fun i _ => by
                rw [card_inter_compl_add_card_inter, card_cyclicForbSet_eq H₀ (mem_filter.mp hg).2.2 i]
        _ = k_j * (2 * f0 + 1) * I0.card := by simp [hN'c]; ring
    have hf0_lin : 2 * r * k_j * (2 * f0 + 1) ≤ den * (Nmod - j) + 2 * r * k_j * j := by
      have hf0_le_max : f0 ≤ min (ee - 1) (j * (j - 1) / 2) := hf0_max
      exact (Nat.mul_le_mul_left (2 * r * k_j) (by omega)).trans hlin_ok
    have hwc_ge :
        let f0m := min (ee - 1) (ceilDiv (j * (dd - (vv - j))) 2)
        let f0M := min (ee - 1) (j * (j - 1) / 2)
        let evalFn (x : ℕ) :=
          (den * (Nmod - j) + 2 * r * k_j * j - 2 * r * k_j * (2 * x + 1)) * ub_cur +
            2 * np * cyc_pair_cost Nmod x (min d_max x) * ub_prev
        let f0_mid := min (max f0m d_max) f0M
        evalFn f0 ≤ max (evalFn f0m) (max (evalFn f0_mid) (evalFn f0M)) := by
      intro f0m f0M evalFn f0_mid
      have hlin_x : ∀ x ≤ f0M, 2 * r * k_j * (2 * x + 1) ≤ den * (Nmod - j) + 2 * r * k_j * j :=
        fun x hx => (Nat.mul_le_mul_left (2 * r * k_j) (by omega)).trans hlin_ok
      have hpc_eq : ∀ x d, d ≤ x → (cyc_pair_cost Nmod x d : ℤ) =
          (4 * (x : ℤ) ^ 2 + 2 * (x : ℤ)) + ((Nmod : ℤ) - 4 * (x : ℤ)) * (d : ℤ) +
            (1 + (Nat.gcd 3 Nmod : ℤ)) * (d : ℤ) ^ 2 := fun x d hd => by
        unfold cyc_pair_cost; dsimp only
        have hsub : 2 * (x - d) + 1 - 1 = 2 * (x - d) := by omega
        rw [hsub]; push_cast [hd]; ring
      let B0 : ℤ := ((den : ℤ) * ((Nmod - j : ℕ) : ℤ) + 2 * (r : ℤ) * (k_j : ℤ) * (j : ℤ) - 2 * (r : ℤ) * (k_j : ℤ)) * (ub_cur : ℤ)
      let linC : ℤ := -(4 * (r : ℤ) * (k_j : ℤ) * (ub_cur : ℤ))
      by_cases hfd : f0 ≤ d_max
      · have hlo : f0m ≤ f0 := hf0_min
        have hhi : f0 ≤ f0_mid := le_min (le_max_of_le_right hfd) hf0_max
        have hmid_le_d : f0_mid ≤ d_max := le_trans (min_le_left _ _) (max_le (hf0_min.trans hfd) le_rfl)
        have hmid_le_M : f0_mid ≤ f0M := min_le_right _ _
        have hq : ∀ x, x ≤ f0M → x ≤ d_max → (evalFn x : ℤ) =
            (2 * (np : ℤ) * (ub_prev : ℤ) * (1 + (Nat.gcd 3 Nmod : ℤ))) * (x : ℤ) ^ 2 +
            (linC + 2 * (np : ℤ) * (ub_prev : ℤ) * ((Nmod : ℤ) + 2)) * (x : ℤ) + B0 := fun x hx hxd => by
          have hl := hlin_x x hx
          dsimp only [evalFn]; rw [min_eq_right hxd]
          push_cast [hl]; rw [hpc_eq x x (le_refl x)]; dsimp only [linC, B0]; ring
        have hz : (evalFn f0 : ℤ) ≤ max (evalFn f0m : ℤ) (evalFn f0_mid : ℤ) := by
          rw [hq f0 hf0_max hfd, hq f0m (hf0_min.trans hf0_max) (hf0_min.trans hfd), hq f0_mid hmid_le_M hmid_le_d]
          exact quad_le_max_endpoints _ _ _ (f0m : ℤ) (f0_mid : ℤ) (f0 : ℤ) (by positivity)
            (by exact_mod_cast hlo) (by exact_mod_cast hhi)
        have hnat : evalFn f0 ≤ max (evalFn f0m) (evalFn f0_mid) := by exact_mod_cast hz
        exact hnat.trans (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
      · have hlo : f0_mid ≤ f0 := le_trans (min_le_left _ _) (max_le hf0_min (le_of_not_ge hfd))
        have hhi : f0 ≤ f0M := hf0_max
        have hd_le_mid : d_max ≤ f0_mid := le_min (le_max_right _ _) (le_trans (le_of_not_ge hfd) hf0_max)
        have hmid_le_M : f0_mid ≤ f0M := min_le_right _ _
        have hq : ∀ x, x ≤ f0M → d_max ≤ x → (evalFn x : ℤ) =
            (8 * (np : ℤ) * (ub_prev : ℤ)) * (x : ℤ) ^ 2 +
            (linC + 2 * (np : ℤ) * (ub_prev : ℤ) * (2 - 4 * (d_max : ℤ))) * (x : ℤ) +
            (B0 + 2 * (np : ℤ) * (ub_prev : ℤ) * ((d_max : ℤ) * (Nmod : ℤ) + (1 + (Nat.gcd 3 Nmod : ℤ)) * (d_max : ℤ) ^ 2)) :=
          fun x hx hdx => by
            have hl := hlin_x x hx
            dsimp only [evalFn]; rw [min_eq_left hdx]
            push_cast [hl]; rw [hpc_eq x d_max hdx]; dsimp only [linC, B0]; ring
        have hz : (evalFn f0 : ℤ) ≤ max (evalFn f0_mid : ℤ) (evalFn f0M : ℤ) := by
          rw [hq f0 hf0_max (le_of_not_ge hfd), hq f0_mid hmid_le_M hd_le_mid, hq f0M le_rfl (le_trans (le_of_not_ge hfd) hf0_max)]
          exact quad_le_max_endpoints _ _ _ (f0_mid : ℤ) (f0M : ℤ) (f0 : ℤ) (by positivity)
            (by exact_mod_cast hlo) (by exact_mod_cast hhi)
        have hnat : evalFn f0 ≤ max (evalFn f0_mid) (evalFn f0M) := by exact_mod_cast hz
        exact hnat.trans (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))
    have hcomb : den * (Idist0Sub (r := r_col) (m := m_col) H S v₀).card ≤
        (den * (Nmod - j) + 2 * r * k_j * j - 2 * r * k_j * (2 * f0 + 1)) * I0.card + 2 * np * pc_max * ub_prev := by
      have hres := ds_lin_cancel hf0_lin hds_sum hpart_forb hV0_total hpair_total
      exact (Nat.mul_le_mul_left den (hmap'.trans_eq (Finset.sum_congr rfl fun g _ =>
        congrArg (fun d => (@Finset.filter _ (fun x => ∀ i ∈ N', x ∉ cyclicForbSet H₀ g i) d
          (Finset.univ \ Finset.univ.image g)).card) (Subsingleton.elim _ _)))).trans hres
    dsimp only [npStepUB]; rw [if_neg hr0]
    exact le_ceilDiv_of_mul_le hden_pos
      (hcomb.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ hI0_le) _).trans hwc_ge))

private lemma card_Idist0_le_npUBAux {vv r_col m_col ee dd : ℕ}
    (hm : 1 ≤ m_col) (hr : 1 ≤ r_col)
    (H : SimpleGraph (Fin vv)) [DecidableRel H.Adj]
    (hE : H.edgeFinset.card = ee) (hdeg : ∀ u, dd ≤ H.degree u)
    (rlist : List ℕ) (hlen : 1 + rlist.length = vv)
    (hvalid : npRValid (2 * r_col * m_col + 1) vv ee dd rlist 1 = true)
    (v₀ : Fin vv) :
    (Idist0 (r := r_col) (m := m_col) H v₀).card ≤
      npUBAux (2 * r_col * m_col + 1) vv ee dd rlist 1 0 1 := by
  have hind : ∀ (rs : List ℕ) (j ub_prev ub_cur : ℕ),
      1 ≤ j → j + rs.length = vv →
      npRValid (2 * r_col * m_col + 1) vv ee dd rs j = true →
      (2 ≤ j → ∀ S' : Finset (Fin vv), S'.card = j - 1 → ∀ v ∈ S',
        (Idist0Sub (r := r_col) (m := m_col) H S' v).card ≤ ub_prev) →
      (∀ S₀ : Finset (Fin vv), S₀.card = j → ∀ v ∈ S₀,
        (Idist0Sub (r := r_col) (m := m_col) H S₀ v).card ≤ ub_cur) →
      ∀ S : Finset (Fin vv), S.card = vv → ∀ v ∈ S,
        (Idist0Sub (r := r_col) (m := m_col) H S v).card ≤
          npUBAux (2 * r_col * m_col + 1) vv ee dd rs j ub_prev ub_cur := by
    intro rs; induction rs with
    | nil =>
      intro j _ ub_cur _ hjlen _ _ hcur S hSc v hv
      simp only [List.length_nil, add_zero] at hjlen
      simpa [npUBAux] using hcur S (hjlen.symm ▸ hSc) v hv
    | cons r rs ih =>
      intro j ub_prev ub_cur hj hjlen hval hprev hcur S hSc v hv
      simp only [npRValid, Bool.and_eq_true] at hval
      simp only [List.length_cons] at hjlen
      exact ih (j + 1) ub_cur (npStepUB (2 * r_col * m_col + 1) vv ee dd j ub_prev ub_cur r)
        (by omega) (by omega) hval.2 (fun _ => hcur)
        (fun S1 hS1 v1 hv1 => card_Idist0Sub_step hm hr hj (by omega) H hE hdeg hprev hcur r hval.1 S1 hS1 v1 hv1)
        S hSc v hv
  have hbase : ∀ S₀ : Finset (Fin vv), S₀.card = 1 → ∀ v ∈ S₀,
      (Idist0Sub (r := r_col) (m := m_col) H S₀ v).card ≤ 1 := fun S₀ hS₀ v hv => by
    classical
    have heq : S₀ = {v} := by
      rcases Finset.card_eq_one.mp hS₀ with ⟨x, rfl⟩
      rw [mem_singleton.mp hv]
    have hsub : Idist0Sub (r := r_col) (m := m_col) H S₀ v ⊆ {fun _ => 0} := fun f hf => by
      rw [mem_singleton]; funext u
      by_cases huv : u = v
      · subst huv; exact (mem_filter.mp hf).2.1
      · exact (mem_filter.mp hf).2.2.1 u (by rw [heq]; simp [huv])
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  rw [← card_Idist0Sub_eq_Idist0 H v₀]
  exact hind rlist 1 0 1 (by decide) hlen hvalid (fun h => by omega) hbase Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin]) v₀ (mem_univ _)

/-- Sound `np36` DS verifier using `descProd` per-term budgets `rH < 1/2` and `m^2 * rHs < 1/2`. -/
def checkNp36DSSound (m : ℕ) (rH rHs : List ℕ) : Bool :=
  let Nmod := 2 * 5 * m + 1
  let ubH := npUBAux Nmod 36 m 18 rH 1 0 1
  let ubHs := npUBAux Nmod 35 (m - 1) 18 rHs 1 0 1
  decide (rH.length = 35 ∧ rHs.length = 34 ∧ 324 ≤ m) &&
  npRValid Nmod 36 m 18 rH 1 &&
  npRValid Nmod 35 (m - 1) 18 rHs 1 &&
  decide (2 * ubH * 5 ^ m * descProd m m < 2 * descProd (5 * m) m) &&
  decide (2 * m * ubHs * m * 5 ^ (m - 1) * descProd (m - 1) (m - 1) < 2 * descProd (5 * m) (m - 1))

private lemma np36_324_ok : checkNp36DSSound 324 np36R_324_H np36R_324_Hs = true := by decide +kernel
private lemma np36_325_ok : checkNp36DSSound 325 np36R_325_H np36R_325_Hs = true := by decide +kernel
private lemma np36_326_ok : checkNp36DSSound 326 np36R_326_H np36R_326_Hs = true := by decide +kernel
private lemma np36_327_ok : checkNp36DSSound 327 np36R_327_H np36R_327_Hs = true := by decide +kernel

private lemma not_hasBalancedRainbowProperty_np36_of_check {m : ℕ} {rH rHs : List ℕ}
    (H : SimpleGraph (Fin 36)) [DecidableRel H.Adj]
    (hdeg : ∀ u, 18 ≤ H.degree u) (hnp : ¬ IsPrism H) (hE : H.edgeFinset.card = m)
    (hchk : checkNp36DSSound m rH rHs = true) :
    ¬ HasBalancedRainbowProperty H := by
  classical
  unfold checkNp36DSSound at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hlH, hlHs, hm324⟩, hvH⟩, hvHs⟩, hh_ok⟩, hhs_ok⟩
  have hm1 : 1 ≤ m := by omega
  have hr1 : 1 ≤ 5 := by decide
  let Parts := Finset.univ.filter (IsBalancedCyclicPartition 5 m)
  have hPpos := card_balancedCyclicPartitions_pos hm1 hr1
  let v0 : Fin 36 := ⟨0, by decide⟩
  let BadH := Parts.filter (fun π => ∃ hπ, HasRainbow (cyclicColoring hm1 π hπ) H)
  let ubH := npUBAux (2 * 5 * m + 1) 36 m 18 rH 1 0 1
  let ubHs := npUBAux (2 * 5 * m + 1) 35 (m - 1) 18 rHs 1 0 1
  have hIdH : (Idist0 (r := 5) (m := m) H v0).card ≤ ubH :=
    card_Idist0_le_npUBAux hm1 hr1 H hE hdeg rH (by omega) hvH v0
  have hΔH : ∃ u, 2 ≤ (H.neighborFinset u).card := ⟨v0, by change 2 ≤ H.degree v0; have := hdeg v0; omega⟩
  have hbH : BadH.card * (2 * (5 * m).choose m) ≤ Parts.card * (ubH * 5 ^ m) := by
    have hraw := card_badParts_cyclic_le' hm1 hr1 hm1 (le_refl m) H v0 hE hΔH
      ({1} : Finset (Equiv.Perm (Fin 36))) (fun σ hσ u w => by rw [mem_singleton.mp hσ]; simp)
    simp only [Finset.card_singleton, Nat.choose_self, mul_one] at hraw
    exact hraw.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hIdH))
  let heq0 : 36 = 35 + 1 := rfl
  let TFE := H.edgeFinset.filter (fun ed => ∀ z, ¬ (H.Adj ed.out.1 z ∧ H.Adj ed.out.2 z))
  let badE (ed : Sym2 (Fin 36)) : Finset (Fin (5 * m) → Fin m) :=
    if hed : ed ∈ TFE then
      have hne := H.ne_of_adj (edge_out_adj (mem_filter.mp hed).1)
      Parts.filter (fun π => ∃ hπ, HasRainbow (cyclicColoring hm1 π hπ)
        (contractEdge H ed.out.1 ed.out.2 hne))
    else ∅
  have hch : m.choose (m - 1) = m := by
    rw [← Nat.choose_symm (by omega : m - 1 ≤ m), show m - (m - 1) = 1 by omega, Nat.choose_one_right]
  have hbE : (TFE.biUnion badE).card * (2 * (5 * m).choose (m - 1)) ≤ Parts.card * (m * m * ubHs * 5 ^ (m - 1)) := by
    have hTFE_le : TFE.card ≤ m := hE ▸ Finset.card_filter_le _ _
    have heach : ∀ ed ∈ TFE, (badE ed).card * (2 * (5 * m).choose (m - 1)) ≤
        Parts.card * (m * ubHs * 5 ^ (m - 1)) := by
      intro ed hed; dsimp only [badE]; rw [dif_pos hed]
      have hadj := edge_out_adj (mem_filter.mp hed).1; have hne := H.ne_of_adj hadj; have htf := (mem_filter.mp hed).2
      let Hc := contractEdge H ed.out.1 ed.out.2 hne
      have hEc : Hc.edgeFinset.card = m - 1 := by rw [card_edges_contractEdge_tf H hne hadj htf, hE]
      have hdegC : ∀ x : Fin 35, 18 ≤ Hc.degree x := degree_contractEdge_ge (by decide : 2 ≤ 18) H hdeg hne hadj htf
      have hIdC : (Idist0 (r := 5) (m := m) Hc ⟨0, by decide⟩).card ≤ ubHs :=
        card_Idist0_le_npUBAux hm1 hr1 Hc hEc hdegC rHs (by omega) hvHs ⟨0, by decide⟩
      have hΔC : ∃ u : Fin 35, 2 ≤ (Hc.neighborFinset u).card := ⟨⟨0, by decide⟩, by change 2 ≤ Hc.degree _; have := hdegC ⟨0, by decide⟩; omega⟩
      have hraw := card_badParts_cyclic_le' hm1 hr1 (by omega : 1 ≤ m - 1) (by omega : m - 1 ≤ m) Hc ⟨0, by decide⟩ hEc hΔC
        ({1} : Finset (Equiv.Perm (Fin 35))) (fun σ hσ u w => by rw [mem_singleton.mp hσ]; simp)
      simp only [Finset.card_singleton, mul_one, hch] at hraw
      exact hraw.trans (Nat.mul_le_mul_left _ (by
        calc (Idist0 (r := 5) (m := m) Hc ⟨0, by decide⟩).card * m * 5 ^ (m - 1)
            ≤ ubHs * m * 5 ^ (m - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hIdC)
          _ = m * ubHs * 5 ^ (m - 1) := by ring))
    have hu := Finset.card_biUnion_le (s := TFE) (t := badE)
    calc (TFE.biUnion badE).card * (2 * (5 * m).choose (m - 1))
        ≤ ∑ ed ∈ TFE, (badE ed).card * (2 * (5 * m).choose (m - 1)) := by
            rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hu
      _ ≤ ∑ _ed ∈ TFE, Parts.card * (m * ubHs * 5 ^ (m - 1)) := Finset.sum_le_sum heach
      _ = TFE.card * (Parts.card * (m * ubHs * 5 ^ (m - 1))) := by simp
      _ ≤ m * (Parts.card * (m * ubHs * 5 ^ (m - 1))) := Nat.mul_le_mul_right _ hTFE_le
      _ = _ := by ring
  set dH := 2 * (5 * m).choose m
  set dHs := 2 * (5 * m).choose (m - 1)
  set nH := ubH * 5 ^ m
  set nHs := m * m * ubHs * 5 ^ (m - 1)
  have hlt : (BadH ∪ TFE.biUnion badE).card < Parts.card := by
    have hh_ch := lt_choose_of_descProd_m hr1 hh_ok
    have hhs_ch := lt_choose_of_descProd_m1 hm1 hr1 hhs_ok
    have hH_lt : 2 * BadH.card < Parts.card := by
      have h1 : (2 * BadH.card) * dH ≤ Parts.card * (2 * nH) := by
        calc (2 * BadH.card) * dH = (BadH.card * dH) * 2 := by ring
          _ ≤ (Parts.card * nH) * 2 := Nat.mul_le_mul_right 2 hbH
          _ = Parts.card * (2 * nH) := by ring
      have h2_val : 2 * nH < dH := by
        rw [show 2 * nH = 2 * ubH * 5 ^ m by dsimp [nH]; ring]; exact hh_ch
      exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left h2_val hPpos))
    have hHs_lt : 2 * (TFE.biUnion badE).card < Parts.card := by
      have h1 : (2 * (TFE.biUnion badE).card) * dHs ≤ Parts.card * (2 * nHs) := by
        calc (2 * (TFE.biUnion badE).card) * dHs = ((TFE.biUnion badE).card * dHs) * 2 := by ring
          _ ≤ (Parts.card * nHs) * 2 := Nat.mul_le_mul_right 2 hbE
          _ = Parts.card * (2 * nHs) := by ring
      have h2_val : 2 * nHs < dHs := by
        rw [show 2 * nHs = 2 * m * ubHs * m * 5 ^ (m - 1) by dsimp [nHs]; ring]; exact hhs_ch
      exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left h2_val hPpos))
    have hu := Finset.card_union_le BadH (TFE.biUnion badE)
    omega
  have hpos : 0 < (Parts \ (BadH ∪ TFE.biUnion badE)).card := by
    have hs : BadH ∪ TFE.biUnion badE ⊆ Parts := Finset.union_subset (Finset.filter_subset _ _)
      (Finset.biUnion_subset.mpr fun ed _ => by
        dsimp only [badE]; by_cases hed : ed ∈ TFE
        · rw [dif_pos hed]; exact Finset.filter_subset _ _
        · rw [dif_neg hed]; exact Finset.empty_subset _)
    have := Finset.card_sdiff_add_card_eq_card hs; omega
  rcases Finset.card_pos.mp hpos with ⟨π, hπ⟩
  rcases mem_sdiff.mp hπ with ⟨hπP, hπnB⟩
  have hπb := (mem_filter.mp hπP).2
  let c0 := cyclicColoring hm1 π hπb
  have hn_eq : 2 * 5 * m + 1 = H.edgeFinset.card * 10 + 1 := by rw [hE]; ring
  rcases castBalancedColoring' hn_eq hE.symm (by decide : 2 * 5 = 10) c0 with ⟨c0', hc0'⟩
  refine not_hasBalancedRainbowProperty_of_dirac_np_base (a := 18) (t := 10) (by decide) (by decide)
    H hdeg hnp c0' (fun hr => hπnB (mem_union_left _ (mem_filter.mpr ⟨hπP, hπb, (hc0' H).mp hr⟩))) ?_
  · intro u₀ v₀ hne hadj htf heq hr'
    have hr := (hc0' _).mp hr'
    have hed : s(u₀, v₀) ∈ TFE := mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, triFree_out H htf⟩
    apply hπnB (mem_union_right _ (mem_biUnion.mpr ⟨s(u₀, v₀), hed, ?_⟩))
    dsimp only [badE]; rw [dif_pos hed]
    refine mem_filter.mpr ⟨hπP, hπb, ?_⟩
    exact hasRainbow_contractEdge_cast_eq c0 H hne (H.ne_of_adj (edge_out_adj (mem_filter.mp hed).1)) heq rfl
      (Quot.out_eq s(u₀, v₀)).symm hr

private lemma np36_triv_base :
    (328 + 1) * (2 * 5 * 328) ^ 35 * 5 ^ 328 < 2 * (5 * 328).choose 328 :=
  lt_choose_of_descProd_m (by decide : 1 ≤ 5) (by decide +kernel)

private lemma np36_triv_all (m : ℕ) (hm : 328 ≤ m) :
    (m + 1) * (2 * 5 * m) ^ 35 * 5 ^ m < 2 * (5 * m).choose m := by
  induction m, hm using Nat.le_induction with
  | base => exact np36_triv_base
  | succ m hm ih =>
    -- Show `(m+2)/(m+1) * ((m+1)/m)^35 * 5 * C(5m, m) / C(5(m+1), m+1) ≤ 1`
    have hch : (5 * (m + 1)).choose (m + 1) * ((m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) =
        (5 * m).choose m * ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) := by
      have hfac1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 5 * (m + 1) by omega)
      have hfac0 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 5 * m by omega)
      rw [show 5 * (m + 1) - (m + 1) = 4 * m + 4 by omega] at hfac1
      rw [show 5 * m - m = 4 * m by omega] at hfac0
      have hA : (5 * (m + 1)).factorial = (5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1) * (5 * m).factorial := by
        simp [show 5 * (m + 1) = 5 * m + 5 by omega, Nat.factorial_succ]; ring
      have hB : (4 * m + 4).factorial = (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * (4 * m).factorial := by
        simp [Nat.factorial_succ]; ring
      have hC : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
      have hpos : 0 < m.factorial * (4 * m).factorial := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      have hL : (5 * (m + 1)).choose (m + 1) * ((m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) * (m.factorial * (4 * m).factorial) = (5 * (m + 1)).factorial := by
        calc _ = (5 * (m + 1)).choose (m + 1) * ((m + 1) * m.factorial) * ((4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * (4 * m).factorial) := by ring
          _ = (5 * (m + 1)).choose (m + 1) * (m + 1).factorial * (4 * m + 4).factorial := by rw [← hC, ← hB]
          _ = _ := hfac1
      rw [hL, hA, ← hfac0]; ring
    have hpow : (m + 1) ^ 35 ≤ 2 * m ^ 35 := by
      -- Direct step bound: `328 * (m + 1) ≤ 329 * m`, so `((m+1)/m)^35 ≤ (329/328)^35 < 2`!
      have hlin : 328 * (m + 1) ≤ 329 * m := by omega
      have hp35 : 328 ^ 35 * (m + 1) ^ 35 ≤ 329 ^ 35 * m ^ 35 := by
        rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left hlin 35
      have hc35 : 329 ^ 35 ≤ 2 * 328 ^ 35 := by decide +kernel
      exact Nat.le_of_mul_le_mul_left (hp35.trans (by
        have := Nat.mul_le_mul_right (m ^ 35) hc35; linarith)) (pow_pos (by decide : 0 < 328) 35)
    have hratio : (m + 2) * 2 * 5 * ((m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) ≤
        (m + 1) * ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) := by
      have hnum_le : (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) ≤ 256 * (m + 1) ^ 4 := by
        calc _ ≤ (4 * m + 4) * (4 * m + 4) * (4 * m + 4) * (4 * m + 4) := by gcongr <;> omega
          _ = 256 * (m + 1) ^ 4 := by ring
      have hden_ge : 625 * m ^ 4 ≤ (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1) := by
        calc 625 * m ^ 4 = (5 * m) * (5 * m) * (5 * m) * (5 * m) := by ring
          _ ≤ _ := by gcongr <;> omega
      have hcore : 512 * (m + 2) * (m + 1) ^ 3 ≤ 625 * m ^ 4 := by
        have h1 : 328 * (m + 2) ≤ 330 * m := by omega
        have h2 : 328 * (m + 1) ≤ 329 * m := by omega
        have h2p : 328 ^ 3 * (m + 1) ^ 3 ≤ 329 ^ 3 * m ^ 3 := by
          rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left h2 3
        have hc : 512 * 330 * 329 ^ 3 ≤ 625 * 328 ^ 4 := by decide +kernel
        have hmul : 328 ^ 4 * (512 * (m + 2) * (m + 1) ^ 3) ≤ 328 ^ 4 * (625 * m ^ 4) := by
          calc 328 ^ 4 * (512 * (m + 2) * (m + 1) ^ 3)
              = 512 * (328 * (m + 2)) * (328 ^ 3 * (m + 1) ^ 3) := by ring
            _ ≤ 512 * (330 * m) * (329 ^ 3 * m ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 512 h1) h2p
            _ = (512 * 330 * 329 ^ 3) * m ^ 4 := by ring
            _ ≤ (625 * 328 ^ 4) * m ^ 4 := Nat.mul_le_mul_right _ hc
            _ = 328 ^ 4 * (625 * m ^ 4) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by decide : 0 < 328) 4)
      calc (m + 2) * 2 * 5 * ((m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1))
          = 5 * (m + 1) * (2 * (m + 2) * ((4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1))) := by ring
        _ ≤ 5 * (m + 1) * (2 * (m + 2) * (256 * (m + 1) ^ 4)) := by gcongr
        _ = 5 * (m + 1) * ((m + 1) * (512 * (m + 2) * (m + 1) ^ 3)) := by ring
        _ ≤ 5 * (m + 1) * ((m + 1) * (625 * m ^ 4)) := by gcongr
        _ ≤ 5 * (m + 1) * ((m + 1) * ((5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1))) := by gcongr
        _ = (m + 1) * ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) := by ring
    have hLHS_le : ((m + 2) * (2 * 5 * (m + 1)) ^ 35 * 5 ^ (m + 1)) *
        ((m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) ≤
        ((m + 1) * (2 * 5 * m) ^ 35 * 5 ^ m) *
        ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) := by
      have hp : (2 * 5 * (m + 1)) ^ 35 ≤ 2 * (2 * 5 * m) ^ 35 := by
        rw [show 2 * 5 * (m + 1) = 10 * (m + 1) by ring, show 2 * 5 * m = 10 * m by ring, mul_pow, mul_pow]
        have := Nat.mul_le_mul_left (10 ^ 35) hpow; linarith
      calc _ = ((m + 2) * 5 * ((m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1))) * ((2 * 5 * (m + 1)) ^ 35 * 5 ^ m) := by rw [pow_succ]; ring
        _ ≤ ((m + 2) * 5 * ((m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1))) * (2 * (2 * 5 * m) ^ 35 * 5 ^ m) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
        _ = ((m + 2) * 2 * 5 * ((m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1))) * ((2 * 5 * m) ^ 35 * 5 ^ m) := by ring
        _ ≤ ((m + 1) * ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1))) * ((2 * 5 * m) ^ 35 * 5 ^ m) :=
              Nat.mul_le_mul_right _ hratio
        _ = _ := by ring
    have hmul_lt := lt_of_le_of_lt hLHS_le (Nat.mul_lt_mul_of_pos_right ih (by positivity))
    rw [show 2 * (5 * m).choose m * ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) =
        2 * (5 * (m + 1)).choose (m + 1) * ((m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) by
          rw [mul_assoc, ← hch, ← mul_assoc]] at hmul_lt
    exact Nat.lt_of_mul_lt_mul_right hmul_lt

/-- **Universal Non-Prism Dirac-Boundary Disproof (`v ≥ 35`, zero exceptions!)**. -/
theorem not_hasBalancedRainbowProperty_dirac_boundary_nonprism_ge_35 {v : ℕ} (hv : 35 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hdeg : ∀ u, v ≤ 2 * H.degree u) (hnp : ¬ IsPrism H) :
    ¬ HasBalancedRainbowProperty H := by
  by_cases hv38 : 38 ≤ v
  · exact not_hasBalancedRainbowProperty_dirac_boundary_nonprism_ge_38 hv38 H hdeg hnp
  · by_cases hodd : v % 2 = 1
    · exact not_hasBalancedRainbowProperty_of_dirac_ge_34 (by omega) H (fun u => by have := hdeg u; omega)
    · have hv36 : v = 36 := by omega
      subst hv36
      have hdeg18 : ∀ u : Fin 36, 18 ≤ H.degree u := fun u => by have := hdeg u; omega
      let m := H.edgeFinset.card
      have hm_ge : 324 ≤ m := by
        have hh := H.sum_degrees_eq_twice_card_edges
        have hs : 36 * 18 ≤ ∑ u : Fin 36, H.degree u := by
          calc 36 * 18 = ∑ _u : Fin 36, 18 := by simp
            _ ≤ _ := Finset.sum_le_sum fun u _ => hdeg18 u
        omega
      by_cases h324 : m = 324
      · exact not_hasBalancedRainbowProperty_np36_of_check H hdeg18 hnp h324 np36_324_ok
      · by_cases h325 : m = 325
        · exact not_hasBalancedRainbowProperty_np36_of_check H hdeg18 hnp h325 np36_325_ok
        · by_cases h326 : m = 326
          · exact not_hasBalancedRainbowProperty_np36_of_check H hdeg18 hnp h326 np36_326_ok
          · by_cases h327 : m = 327
            · exact not_hasBalancedRainbowProperty_np36_of_check H hdeg18 hnp h327 np36_327_ok
            · have hm328 : 328 ≤ m := by omega
              classical
              let Parts := Finset.univ.filter (IsBalancedCyclicPartition 5 m)
              have hPpos := card_balancedCyclicPartitions_pos (by omega : 1 ≤ m) (by decide : 1 ≤ 5)
              rcases exists_badRest_cyclic_loc (a := 18) (r := 5) (m := m) (by decide) (by decide) (by omega) H hdeg18 rfl with
                ⟨BadRest, hBR_sub, hbR, hBR_H, hBR_E⟩
              have hlt := np36_triv_all m hm328
              have hbad_lt : BadRest.card < Parts.card := by
                rw [show 2 * 18 - 1 = 35 by decide] at hbR
                by_contra hge; push Not at hge
                have := Nat.mul_le_mul_right (2 * (5 * m).choose m) hge
                have h2 := this.trans hbR
                have h3 : 2 * (5 * m).choose m ≤ (m + 1) * (2 * 5 * m) ^ 35 * 5 ^ m :=
                  Nat.le_of_mul_le_mul_left h2 hPpos
                exact Nat.not_le_of_lt hlt h3
              have hpos : 0 < (Parts \ BadRest).card := by
                have hs : BadRest ⊆ Parts := hBR_sub
                have := Finset.card_sdiff_add_card_eq_card hs; omega
              rcases Finset.card_pos.mp hpos with ⟨π, hπ⟩
              rcases mem_sdiff.mp hπ with ⟨hπP, hπnB⟩
              have hπb := (mem_filter.mp hπP).2
              let c0 := cyclicColoring (by omega : 1 ≤ m) π hπb
              have hn_eq : 2 * 5 * m + 1 = H.edgeFinset.card * 10 + 1 := by dsimp [m]; ring
              rcases castBalancedColoring' hn_eq rfl (by decide : 2 * 5 = 10) c0 with ⟨c0', hc0'⟩
              refine not_hasBalancedRainbowProperty_of_dirac_np_base (a := 18) (t := 10) (by decide) (by decide)
                H hdeg18 hnp c0' (fun hr => hπnB (hBR_H π hπb ((hc0' H).mp hr))) ?_
              intro u₀ v₀ hne hadj htf heq hr'
              exact hπnB (hBR_E π hπb u₀ v₀ hne hadj htf heq ((hc0' _).mp hr'))

theorem fc_not_hasBalancedRainbowProperty_dirac_boundary_nonprism_ge_35 {v : ℕ} (hv : 35 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hdeg : ∀ u, v ≤ 2 * H.degree u) (hnp : ¬ IsPrism H) :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty H := fun h =>
  have hm : 1 ≤ H.edgeFinset.card := by
    have hd := hdeg ⟨0, by omega⟩
    have hs := H.sum_degrees_eq_twice_card_edges
    have hge : H.degree ⟨0, by omega⟩ ≤ ∑ u : Fin v, H.degree u :=
      Finset.single_le_sum (f := fun u => H.degree u) (fun _ _ => Nat.zero_le _) (mem_univ _)
    omega
  not_hasBalancedRainbowProperty_dirac_boundary_nonprism_ge_35 hv H hdeg hnp
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc H hm).mpr h)

end Erdos811.CantelliCyclicWave78
