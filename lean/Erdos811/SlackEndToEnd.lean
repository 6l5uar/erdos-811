import Erdos811.Core
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.NormNum

/-!
# Hypothesis-Free End-to-End Pure-Kernel Theorems for Erdős Problem #811

Integrated pure-kernel `Erdos811` module, zero `sorry`, zero `native_decide`, zero custom axioms.
Three complete end-to-end pillars:

1. **Tutte–Berge via Mathlib `SimpleGraph.tutte` + Berge universal-vertex trick**:
   - `tutte_berge_of_no_large_matching` (hypothesis-free Tutte–Berge decomposition)
   - `hasRainbow_K2r_zero_exc` (all `r ≥ 2, m ≥ 3r - 1, t ≥ 1`, zero exceptions)
   - `hasRainbow_Book_Br_zero_exc` (all `r ≥ 1, m ≥ 3r, t ≥ 1`, zero exceptions)
   - `hasRainbow_rK2q_sparse` (hypothesis-free Sparse-`C_0` theorem for `r K_{2,q}`)

2. **Self-Contained Finite-`Finset` Asymmetric Lovász Local Lemma + Independent Maps**:
   - `finset_asymmetric_lll` (pure-kernel finite-space asymmetric LLL)
   - `finPr_inter_of_disjoint_supp` (exact product-space independence)
   - `hasRainbow_of_lll` (all finite graphs with `m ≥ e * (4Δ - 2) * e(C), t ≥ max 1 (16k)`)
   - `hasRainbow_clique_lll` (`K_k` corollary, `O(k^3)`)

3. **Google DeepMind `formal-conjectures` (`ErdosProblems/811.lean`) Official Bridge**:
   - `FCIsRainbow`, `FCIsBalanced`, `FCHasRainbowProperty` (verbatim mirrors)
   - `hasBalancedRainbowProperty_iff_fc` (exact equivalence)
   - `fc_hasRainbow_K2r_zero_exc`, `fc_hasRainbow_Book_Br_zero_exc`, `fc_hasRainbow_of_lll`
-/

namespace Erdos811.EndToEnd

open Finset SimpleGraph Erdos811

/-! ### 0. Small `Sym2` Helpers -/

private lemma out_fst_mem {α : Type*} (e : Sym2 α) : e.out.1 ∈ e :=
  Eq.mp (congrArg (fun x => e.out.1 ∈ x) (Quot.out_eq e : s(e.out.1, e.out.2) = e))
    (Sym2.mem_mk_left e.out.1 e.out.2)

private lemma out_snd_mem {α : Type*} (e : Sym2 α) : e.out.2 ∈ e :=
  Eq.mp (congrArg (fun x => e.out.2 ∈ x) (Quot.out_eq e : s(e.out.1, e.out.2) = e))
    (Sym2.mem_mk_right e.out.1 e.out.2)

/-! ### 1. Pillar 1: Hypothesis-Free Tutte–Berge End-to-End -/

/-- Weighted Tutte–Berge upper bound (self-contained copy of `Erdos811.Slack.tutte_berge_weighted_le`). -/
private lemma tutte_berge_weighted_le {m k t : ℕ}
    (w : Fin m → Fin m → ℕ)
    (hsym : ∀ a b, w a b = w b a)
    (hdeg : ∀ a : Fin m, ∑ b ∈ Finset.univ.erase a, w a b ≤ 2 * t)
    (S : Finset (Fin m))
    (comps : Finset (Finset (Fin m)))
    (hdisj : (comps : Set (Finset (Fin m))).PairwiseDisjoint id)
    (hno_cross : ∀ a b : Fin m, a ≠ b → a ∉ S → b ∉ S → w a b ≠ 0 →
      ∃ C ∈ comps, a ∈ C ∧ b ∈ C)
    (htb : S.card + ∑ C ∈ comps, C.card / 2 ≤ k) :
    ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w a b ≤ 6 * k * t := by
  have hsplit : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w a b ≤
      2 * ∑ a ∈ S, ∑ b ∈ Finset.univ.erase a, w a b +
      ∑ C ∈ comps, ∑ a ∈ C, ∑ b ∈ C.erase a, w a b := by
    have h2 : ∑ a ∈ Finset.univ \ S, ∑ b ∈ Finset.univ.erase a, w a b ≤
        ∑ a ∈ S, ∑ b ∈ Finset.univ.erase a, w a b +
        ∑ C ∈ comps, ∑ a ∈ C, ∑ b ∈ C.erase a, w a b := by
      have hterm : ∀ a ∈ Finset.univ \ S, ∑ b ∈ Finset.univ.erase a, w a b =
          ∑ b ∈ S, w a b + ∑ b ∈ (Finset.univ \ S).erase a, w a b := by
        intro a ha
        have haS : a ∉ S := (Finset.mem_sdiff.mp ha).2
        have hun : Finset.univ.erase a = S ∪ (Finset.univ \ S).erase a := by
          ext b; simp only [mem_union, mem_erase, mem_univ, and_true, mem_sdiff, true_and]
          by_cases hba : b = a
          · subst hba; simp [haS]
          · by_cases hbS : b ∈ S <;> simp [hba, hbS]
        have hd : Disjoint S ((Finset.univ \ S).erase a) := by
          rw [Finset.disjoint_left]; intro b hb1 hb2
          exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb2).2).2 hb1
        rw [hun, Finset.sum_union hd]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      refine Nat.add_le_add ?_ ?_
      · rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun b hb => ?_
        calc ∑ a ∈ Finset.univ \ S, w a b
            = ∑ a ∈ Finset.univ \ S, w b a := Finset.sum_congr rfl fun a _ => hsym a b
          _ ≤ ∑ a ∈ Finset.univ.erase b, w b a := Finset.sum_le_sum_of_subset fun a ha =>
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ hb), Finset.mem_univ a⟩
      · calc ∑ a ∈ Finset.univ \ S, ∑ b ∈ (Finset.univ \ S).erase a, w a b
            ≤ ∑ a ∈ Finset.univ \ S, ∑ C ∈ comps, if a ∈ C then ∑ b ∈ C.erase a, w a b else 0 := by
                refine Finset.sum_le_sum fun a ha => ?_
                by_cases hex : ∃ C0 ∈ comps, a ∈ C0
                · rcases hex with ⟨C0, hC0, haC0⟩
                  have huniq : ∀ C ∈ comps, C ≠ C0 → a ∉ C := fun C hC hne haC =>
                    Finset.disjoint_left.mp (hdisj hC hC0 hne) haC haC0
                  have hsum_eq : ∑ C ∈ comps, (if a ∈ C then ∑ b ∈ C.erase a, w a b else 0) =
                      ∑ b ∈ C0.erase a, w a b := by
                    rw [Finset.sum_eq_single C0]
                    · simp [haC0]
                    · intro C hC hne; simp [huniq C hC hne]
                    · intro h; exact (h hC0).elim
                  rw [hsum_eq]
                  have hsub_b : ((Finset.univ \ S).erase a).filter (fun b => w a b ≠ 0) ⊆ C0.erase a := by
                    intro b hb
                    have hba := (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).1
                    have hbS := (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).2).2
                    have hne0 := (Finset.mem_filter.mp hb).2
                    rcases hno_cross a b hba.symm (Finset.mem_sdiff.mp ha).2 hbS hne0 with ⟨C1, hC1, haC1, hbC1⟩
                    have hCeq : C1 = C0 := by by_contra hne; exact huniq C1 hC1 hne haC1
                    exact Finset.mem_erase.mpr ⟨hba, hCeq ▸ hbC1⟩
                  calc ∑ b ∈ (Finset.univ \ S).erase a, w a b
                      = ∑ b ∈ ((Finset.univ \ S).erase a).filter (fun b => w a b ≠ 0), w a b := by
                          symm; exact Finset.sum_subset (Finset.filter_subset _ _) (fun b hb1 hb2 => by
                            simp only [mem_filter, hb1, true_and, not_not] at hb2; exact hb2)
                    _ ≤ ∑ b ∈ C0.erase a, w a b := Finset.sum_le_sum_of_subset hsub_b
                · push Not at hex
                  have hz : ∀ b ∈ (Finset.univ \ S).erase a, w a b = 0 := fun b hb => by
                    by_contra hne0
                    rcases hno_cross a b (Finset.mem_erase.mp hb).1.symm
                      (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb).2).2 hne0
                      with ⟨C1, hC1, haC1, _⟩
                    exact hex C1 hC1 haC1
                  rw [Finset.sum_eq_zero hz]; exact Nat.zero_le _
          _ = ∑ C ∈ comps, ∑ a ∈ Finset.univ \ S, if a ∈ C then ∑ b ∈ C.erase a, w a b else 0 :=
                Finset.sum_comm
          _ ≤ ∑ C ∈ comps, ∑ a ∈ C, ∑ b ∈ C.erase a, w a b := by
                refine Finset.sum_le_sum fun C _ => ?_
                rw [← Finset.sum_filter]
                exact Finset.sum_le_sum_of_subset fun a ha => (Finset.mem_filter.mp ha).2
    have hsplit_all : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w a b =
        ∑ a ∈ S, ∑ b ∈ Finset.univ.erase a, w a b +
        ∑ a ∈ Finset.univ \ S, ∑ b ∈ Finset.univ.erase a, w a b := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    omega
  have hS_ub : ∑ a ∈ S, ∑ b ∈ Finset.univ.erase a, w a b ≤ S.card * (2 * t) := by
    calc _ ≤ ∑ _a ∈ S, (2 * t) := Finset.sum_le_sum fun a _ => hdeg a
      _ = S.card * (2 * t) := by simp
  have hC_ub : ∀ C ∈ comps, ∑ a ∈ C, ∑ b ∈ C.erase a, w a b ≤ 6 * (C.card / 2) * t := by
    intro C _
    have hcard_le : C.card ≤ 3 * (C.card / 2) ∨ C.card ≤ 1 := by omega
    rcases hcard_le with h3 | h1
    · calc _ ≤ ∑ a ∈ C, ∑ b ∈ Finset.univ.erase a, w a b :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset
              (fun b hb => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1, Finset.mem_univ b⟩)
        _ ≤ ∑ _a ∈ C, (2 * t) := Finset.sum_le_sum fun a _ => hdeg a
        _ = C.card * (2 * t) := by simp
        _ ≤ (3 * (C.card / 2)) * (2 * t) := Nat.mul_le_mul_right _ h3
        _ = 6 * (C.card / 2) * t := by ring
    · have hz : ∀ a ∈ C, ∑ b ∈ C.erase a, w a b = 0 := fun a ha => by
        have hemp : C.erase a = ∅ := Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem ha]; omega)
        simp [hemp]
      rw [Finset.sum_eq_zero hz]; exact Nat.zero_le _
  calc _ ≤ 2 * (S.card * (2 * t)) + ∑ C ∈ comps, (6 * (C.card / 2) * t) :=
        le_trans hsplit (Nat.add_le_add (Nat.mul_le_mul_left 2 hS_ub) (Finset.sum_le_sum hC_ub))
    _ ≤ 6 * S.card * t + 6 * (∑ C ∈ comps, C.card / 2) * t := by
        have h1 : 2 * (S.card * (2 * t)) ≤ 6 * S.card * t := by nlinarith
        have h2 : ∑ C ∈ comps, 6 * (C.card / 2) * t = 6 * (∑ C ∈ comps, C.card / 2) * t := by
          rw [Finset.mul_sum, Finset.sum_mul]
        omega
    _ = 6 * (S.card + ∑ C ∈ comps, C.card / 2) * t := by ring
    _ ≤ 6 * k * t := by nlinarith

/-- Exact monochromatic-cherry pair sum: `∑ u, ∑ v ≠ u, same c u v = n*(n-1)*(t-1)`. -/
private lemma sum_mono_cherries_eq {n m t : ℕ} (c : BalancedColoring n m t) :
    ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
      (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w)).card =
    n * (n - 1) * (t - 1) := by
  have h1 : ∀ u : Fin n, ∑ v ∈ Finset.univ.erase u,
      (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w)).card =
      ∑ w ∈ Finset.univ.erase u, ((c.colorNeighbors w (c.color w u)).erase u).card := by
    intro u
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hsplit : ∑ w : Fin n, ∑ v ∈ Finset.univ.erase u,
        (if w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w then 1 else 0) =
      ∑ w ∈ Finset.univ.erase u, ∑ v ∈ Finset.univ.erase u,
        (if w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w then 1 else 0) := by
      symm
      refine Finset.sum_subset (Finset.erase_subset u _) fun w _ hw => ?_
      have hwu : w = u := by simpa using hw
      subst hwu; simp
    rw [hsplit]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
    rw [← Finset.card_filter]
    congr 1; ext v
    simp only [mem_filter, mem_erase, mem_univ, and_true,
      BalancedColoring.mem_colorNeighbors, c.symm u w, c.symm v w]
    constructor
    · rintro ⟨hvu, _, hvw, heq⟩; exact ⟨hvu, hvw.symm, heq.symm⟩
    · rintro ⟨hvu, hvw, heq⟩; exact ⟨hvu, hwu, hvw.symm, heq.symm⟩
  simp_rw [h1]
  have h2 : ∑ u : Fin n, ∑ w ∈ Finset.univ.erase u,
      ((c.colorNeighbors w (c.color w u)).erase u).card =
    ∑ w : Fin n, ∑ _u ∈ Finset.univ.erase w, (t - 1) := by
    have hswap : ∀ (p : Fin n → Fin n → ℕ),
        ∑ u : Fin n, ∑ w ∈ Finset.univ.erase u, p u w =
        ∑ w : Fin n, ∑ u ∈ Finset.univ.erase w, p u w := by
      intro p
      trans ∑ u : Fin n, ∑ w : Fin n, if w ≠ u then p u w else 0
      · refine Finset.sum_congr rfl fun u _ => ?_; rw [← Finset.sum_filter]; congr 1; ext w; simp
      trans ∑ w : Fin n, ∑ u : Fin n, if w ≠ u then p u w else 0
      · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun w _ => ?_; rw [← Finset.sum_filter]; congr 1; ext u; simp [ne_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u hu => ?_
    have huw : u ≠ w := (Finset.mem_erase.mp hu).1
    have hmem : u ∈ c.colorNeighbors w (c.color w u) := by
      simp [BalancedColoring.mem_colorNeighbors, huw]
    rw [Finset.card_erase_of_mem hmem, c.card_colorNeighbors]
  rw [h2]
  simp [Finset.sum_const, Finset.card_erase_of_mem, mul_assoc]

/-- Exact non-loop (bichromatic) cherry sum:
`∑ u, ∑ v ≠ u, #{w ∉ {u,v} | c(uw) ≠ c(vw)} = n * (n - 1) * (m - 1) * t`. -/
private lemma sum_nonloop_cherries_eq {n m t : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1) :
    ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
      (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)).card =
    n * (n - 1) * (m - 1) * t := by
  have htot : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
      (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)).card +
      (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w)).card =
      n - 2 := by
    intro u v hv
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    rw [← Finset.card_union_of_disjoint]
    · have : Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w) ∪
          Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w) =
          (Finset.univ.erase u).erase v := by
        ext w; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
        by_cases h1 : c.color u w = c.color v w <;> simp [h1] <;> tauto
      rw [this, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      omega
    · rw [Finset.disjoint_left]; intro w h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact h1.2.2 h2.2.2
  have hsum : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
        (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)).card +
      ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
        (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w)).card =
      n * (n - 1) * (n - 2) := by
    simp_rw [← Finset.sum_add_distrib]
    calc ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
          ((Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)).card +
           (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w)).card)
        = ∑ u : Fin n, ∑ _v ∈ Finset.univ.erase u, (n - 2) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl (htot u)
      _ = n * (n - 1) * (n - 2) := by simp [Finset.sum_const, Finset.card_erase_of_mem, mul_assoc]
  rw [sum_mono_cherries_eq c] at hsum
  have hsub : (n - 2) - (t - 1) = (m - 1) * t := by
    by_cases ht0 : t = 0
    · subst ht0; subst hn; simp
    · by_cases hm0 : m = 0
      · subst hm0; subst hn; simp at ht0 ⊢
      · have h1 : 1 ≤ m := by omega
        have h2 : 1 ≤ t := by omega
        have hmt : t ≤ m * t := Nat.le_mul_of_pos_left t h1
        have hle_sub : t - 1 ≤ n - 2 := by omega
        have hn2 : 2 ≤ n := by omega
        zify [h1, h2, hn2, hle_sub]
        have hnZ : (n : ℤ) = (m : ℤ) * t + 1 := by exact_mod_cast hn
        rw [hnZ]; ring
  calc _ = n * (n - 1) * (n - 2) - n * (n - 1) * (t - 1) := by omega
    _ = n * (n - 1) * ((n - 2) - (t - 1)) := by rw [← mul_tsub]
    _ = n * (n - 1) * ((m - 1) * t) := by rw [hsub]
    _ = n * (n - 1) * (m - 1) * t := by ring

/-- **Tutte–Berge Formula (Hypothesis-Free, via Mathlib `SimpleGraph.tutte` + Berge Universal Vertices)**:
Every finite simple graph `H` on `Fin m` with no matching covering more than `2 * k` vertices
admits a Tutte–Berge witness `(S, comps)` with `S.card + ∑ C ∈ comps, C.card / 2 ≤ k`. -/
theorem tutte_berge_of_no_large_matching {m k : ℕ} (H : SimpleGraph (Fin m))
    (hno : ∀ M : H.Subgraph, M.IsMatching → M.verts.ncard ≤ 2 * k) :
    ∃ (S : Finset (Fin m)) (comps : Finset (Finset (Fin m))),
      (comps : Set (Finset (Fin m))).PairwiseDisjoint id ∧
      (∀ a b : Fin m, a ≠ b → a ∉ S → b ∉ S → H.Adj a b → ∃ C ∈ comps, a ∈ C ∧ b ∈ C) ∧
      S.card + ∑ C ∈ comps, C.card / 2 ≤ k := by
  classical
  by_cases hsmall : m ≤ 2 * k + 1
  · refine ⟨∅, {Finset.univ}, ?_, ?_, ?_⟩
    · simp
    · intro a b _ _ _ _; exact ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ a, Finset.mem_univ b⟩
    · simp only [Finset.card_empty, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin, zero_add]
      omega
  · -- Berge's universal-vertex join with `d = m - 2*k - 2` dummy vertices
    let d : ℕ := m - 2 * k - 2
    have hm_eq : m = 2 * k + 2 + d := by omega
    let V' := Fin m ⊕ Fin d
    have hV'_even : Even (Nat.card V') := by
      have : Nat.card V' = m + d := by
        rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      exact ⟨k + 1 + d, by omega⟩
    let H' : SimpleGraph V' := {
      Adj := fun x y => match x, y with
        | Sum.inl a, Sum.inl b => H.Adj a b
        | Sum.inl _, Sum.inr _ => True
        | Sum.inr _, Sum.inl _ => True
        | Sum.inr i, Sum.inr j => i ≠ j
      symm := ⟨fun x y h => by
        cases x <;> cases y
        · exact h.symm
        · trivial
        · trivial
        · exact h.symm⟩
      loopless := ⟨fun x h => by
        cases x
        · exact H.loopless.irrefl _ h
        · exact h rfl⟩
    }
    -- No perfect matching in H'
    have hno_pm : ¬ ∃ M' : H'.Subgraph, M'.IsPerfectMatching := by
      rintro ⟨M', hM'⟩
      have hM'_iff : ∀ v : V', ∃! w : V', M'.Adj v w :=
        (Subgraph.isPerfectMatching_iff.mp hM')
      let M : H.Subgraph := {
        verts := {a : Fin m | ∃ b : Fin m, M'.Adj (Sum.inl a) (Sum.inl b)}
        Adj := fun a b => M'.Adj (Sum.inl a) (Sum.inl b)
        adj_sub := fun {a b} hab => M'.adj_sub hab
        edge_vert := fun {a b} hab => ⟨b, hab⟩
        symm := ⟨fun {a b} hab => M'.symm.symm _ _ hab⟩
      }
      have hM_match : M.IsMatching := by
        intro a ha
        rcases ha with ⟨b, hab⟩
        refine ⟨b, hab, fun b' hab' => ?_⟩
        rcases hM'_iff (Sum.inl a) with ⟨w, _, hw_uniq⟩
        have h1 := hw_uniq (Sum.inl b) hab
        have h2 := hw_uniq (Sum.inl b') hab'
        exact Sum.inl.inj (h2.trans h1.symm)
      have hM_le : M.verts.ncard ≤ 2 * k := hno M hM_match
      -- Every unmatched vertex a ∉ M.verts is paired with a unique dummy vertex i : Fin d
      let Unm : Finset (Fin m) := Finset.univ.filter (fun a => a ∉ M.verts)
      have hUnm_le : Unm.card ≤ d := by
        by_cases hd0 : d = 0
        · rw [hd0, Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro a ha
          rcases hM'_iff (Sum.inl a) with ⟨w, hw, _⟩
          cases w with
          | inl b => exact ((Finset.mem_filter.mp ha).2 ⟨b, hw⟩).elim
          | inr i => exact absurd i.isLt (by omega)
        · have hpair : ∀ a ∈ Unm, ∃ i : Fin d, M'.Adj (Sum.inl a) (Sum.inr i) := by
            intro a ha
            rcases hM'_iff (Sum.inl a) with ⟨w, hw, _⟩
            cases w with
            | inl b => exact ((Finset.mem_filter.mp ha).2 ⟨b, hw⟩).elim
            | inr i => exact ⟨i, hw⟩
          choose g hg using hpair
          have hginj : Set.InjOn (fun a : Fin m => if h : a ∈ Unm then g a h else ⟨0, by omega⟩) (Unm : Set (Fin m)) := by
            intro a₁ h₁ a₂ h₂ heq
            have h1 : a₁ ∈ Unm := h₁; have h2 : a₂ ∈ Unm := h₂
            simp only [h1, h2, ↓reduceDIte] at heq
            have ha1 := hg a₁ h1
            have ha2 := heq ▸ hg a₂ h2
            rcases hM'_iff (Sum.inr (g a₁ h1)) with ⟨w, _, hw_uniq⟩
            have e1 := hw_uniq (Sum.inl a₁) (M'.symm.symm _ _ ha1)
            have e2 := hw_uniq (Sum.inl a₂) (M'.symm.symm _ _ ha2)
            exact Sum.inl.inj (e1.trans e2.symm)
          have hcard := Finset.card_le_card_of_injOn (s := Unm) (t := (Finset.univ : Finset (Fin d)))
            (fun a => if h : a ∈ Unm then g a h else ⟨0, by omega⟩)
            (fun _ _ => Finset.mem_univ _) hginj
          simpa using hcard
      have hpart : M.verts.ncard + Unm.card = m := by
        have hM_fin : M.verts.ncard = (Finset.univ.filter (fun a : Fin m => a ∈ M.verts)).card := by
          rw [Set.ncard_eq_toFinset_card']
          congr 1; ext a; simp
        rw [hM_fin]
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun a => a ∈ M.verts)
        simpa [Unm] using this
      omega
    -- Apply Mathlib's `SimpleGraph.tutte`!
    have hex_viol : ∃ U' : Set V', H'.IsTutteViolator U' := by
      by_contra h
      push Not at h
      exact hno_pm (SimpleGraph.tutte.mpr h)
    rcases hex_viol with ⟨U', hviol⟩
    -- Every dummy vertex must belong to U'
    let G_del := ((⊤ : H'.Subgraph).deleteVerts U').coe
    have hD_sub : ∀ i : Fin d, Sum.inr i ∈ U' := by
      intro i
      by_contra hi
      have hreach : ∀ x y : ((⊤ : H'.Subgraph).deleteVerts U').verts, G_del.Reachable x y := by
        have hv0 : Sum.inr i ∈ ((⊤ : H'.Subgraph).deleteVerts U').verts := by
          simp [Subgraph.deleteVerts, hi]
        have hto0 : ∀ x : ((⊤ : H'.Subgraph).deleteVerts U').verts,
            G_del.Reachable x ⟨Sum.inr i, hv0⟩ := by
          intro x
          by_cases hxeq : x = ⟨Sum.inr i, hv0⟩
          · rw [hxeq]
          · have hadj : G_del.Adj x ⟨Sum.inr i, hv0⟩ := by
              have hne : x.1 ≠ Sum.inr i := fun h => hxeq (Subtype.ext h)
              have hx_nU : x.1 ∉ U' := by simpa [Subgraph.deleteVerts] using x.2
              have hadj' : H'.Adj x.1 (Sum.inr i) := by
                cases hx1 : x.1 with
                | inl _ => trivial
                | inr j => exact fun hji => hne (by rw [hx1, hji])
              exact ⟨⟨trivial, hx_nU⟩, ⟨trivial, hi⟩, hadj'⟩
            exact hadj.reachable
        intro x y
        exact (hto0 x).trans (hto0 y).symm
      have hsub_cc : Subsingleton G_del.ConnectedComponent := by
        refine ⟨fun c₁ c₂ => ?_⟩
        refine ConnectedComponent.ind (fun x => ConnectedComponent.ind (fun y => ?_) c₂) c₁
        exact ConnectedComponent.sound (hreach x y)
      have hodd_le1 : G_del.oddComponents.ncard ≤ 1 := by
        calc G_del.oddComponents.ncard
            ≤ (Set.univ : Set G_del.ConnectedComponent).ncard := Set.ncard_le_ncard (Set.subset_univ _)
          _ = Nat.card G_del.ConnectedComponent := Set.ncard_univ _
          _ ≤ 1 := by
              rw [Nat.card_eq_fintype_card]
              exact Fintype.card_le_one_iff_subsingleton.mpr hsub_cc
      by_cases hUne : U'.Nonempty
      · have h1 : 1 ≤ U'.ncard := hUne.ncard_pos (Set.toFinite U')
        have : U'.ncard < G_del.oddComponents.ncard := hviol
        omega
      · have hUempty : U' = ∅ := Set.not_nonempty_iff_eq_empty.mp hUne
        have hGd_even : Even (Nat.card ((⊤ : H'.Subgraph).deleteVerts U').verts) := by
          have : Nat.card ((⊤ : H'.Subgraph).deleteVerts U').verts = Nat.card V' := by
            rw [hUempty]
            refine Nat.card_congr ⟨Subtype.val, fun v => ⟨v, by simp [Subgraph.deleteVerts]⟩,
              fun _ => rfl, fun _ => rfl⟩
          rw [this]; exact hV'_even
        have hodd_even : Even G_del.oddComponents.ncard := by
          rw [← Nat.not_odd_iff_even]
          rw [SimpleGraph.odd_ncard_oddComponents]
          exact Nat.not_odd_iff_even.mpr hGd_even
        have h0 : G_del.oddComponents.ncard = 0 := by
          rcases hodd_even with ⟨r, hr⟩; omega
        have : U'.ncard < G_del.oddComponents.ncard := hviol
        omega
    -- Extract S ⊆ Fin m and connected components of H - S
    let S : Finset (Fin m) := Finset.univ.filter (fun a : Fin m => Sum.inl a ∈ U')
    have hU_card : U'.ncard = S.card + d := by
      let Uf : Finset V' :=
        S.image Sum.inl ∪ (Finset.univ : Finset (Fin d)).image Sum.inr
      have hUeq : U' = (Uf : Set V') := by
        ext x; cases x with
        | inl a =>
          simp only [Uf, S, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and,
            reduceCtorEq, and_false, exists_false, or_false]
          exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨x, hx, hxa⟩ => hxa ▸ hx⟩
        | inr i => simp [Uf, hD_sub i]
      have hd : Disjoint (S.image (Sum.inl : Fin m → V')) ((Finset.univ : Finset (Fin d)).image Sum.inr) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
        cases h
      rw [hUeq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective,
        Finset.card_univ, Fintype.card_fin]
    let H_del := ((⊤ : H.Subgraph).deleteVerts (S : Set (Fin m))).coe
    -- Graph isomorphism H_del ≃g G_del
    have hmem_inl : ∀ a : Fin m,
        a ∈ ((⊤ : H.Subgraph).deleteVerts (S : Set (Fin m))).verts ↔
        Sum.inl a ∈ ((⊤ : H'.Subgraph).deleteVerts U').verts := fun a => by
      simp [Subgraph.deleteVerts, S]
    let invV : ((⊤ : H'.Subgraph).deleteVerts U').verts → ((⊤ : H.Subgraph).deleteVerts (S : Set (Fin m))).verts :=
      fun ⟨y, hy⟩ => match y, hy with
        | Sum.inl a, ha => ⟨a, (hmem_inl a).mpr ha⟩
        | Sum.inr i, hi => absurd (hD_sub i) ((Set.mem_sdiff _).mp hi).2
    let iso : H_del ≃g G_del := {
      toFun := fun x => ⟨Sum.inl x.1, (hmem_inl x.1).mp x.2⟩
      invFun := invV
      left_inv := fun ⟨a, ha⟩ => rfl
      right_inv := fun ⟨y, hy⟩ => by
        cases y with
        | inl a => exact Subtype.ext (by rfl)
        | inr i =>
          exfalso; apply (show Sum.inr i ∉ U' by
            simpa [Subgraph.deleteVerts] using hy) (hD_sub i)
      map_rel_iff' := fun {x y} => by
        simp only [G_del, H_del, Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj,
          Subgraph.verts_top, Set.mem_univ, true_and]
        exact ⟨fun ⟨hx, hy, hadj⟩ => ⟨by simpa [S] using hx, by simpa [S] using hy, hadj⟩,
               fun ⟨hx, hy, hadj⟩ => ⟨by simp [S] at hx; exact hx, by simp [S] at hy; exact hy, hadj⟩⟩
    }
    -- Odd component count of H_del equals that of G_del
    have hodd_eq : H_del.oddComponents.ncard = G_del.oddComponents.ncard := by
      let fCC : H_del.ConnectedComponent → G_del.ConnectedComponent := ConnectedComponent.map iso.toHom
      have hbij : Function.Bijective fCC := by
        constructor
        · intro c₁ c₂ heq
          refine ConnectedComponent.ind (fun x => ConnectedComponent.ind (fun y => ?_) c₂) c₁ heq
          intro h
          have hr : G_del.Reachable (iso x) (iso y) := ConnectedComponent.exact (by simpa [fCC] using h)
          exact ConnectedComponent.sound (by simpa using hr.map iso.symm.toHom)
        · intro c
          refine ConnectedComponent.ind (fun y => ?_) c
          exact ⟨H_del.connectedComponentMk (iso.symm y), by simp [fCC]⟩
      have hsupp_eq : ∀ K : H_del.ConnectedComponent, (fCC K).supp.ncard = K.supp.ncard := by
        intro K
        refine ConnectedComponent.ind (fun x => ?_) K
        have : (fCC (H_del.connectedComponentMk x)).supp = iso '' (H_del.connectedComponentMk x).supp := by
          ext y; simp only [ConnectedComponent.mem_supp_iff, Set.mem_image]
          constructor
          · intro hy
            refine ⟨iso.symm y, ?_, by simp⟩
            have hr : G_del.Reachable (iso x) y := ConnectedComponent.exact (by simpa [fCC] using hy.symm)
            exact ConnectedComponent.sound (by simpa using (hr.map iso.symm.toHom).symm)
          · rintro ⟨z, hz, rfl⟩
            have hr : H_del.Reachable z x := ConnectedComponent.exact hz
            exact ConnectedComponent.sound (by simpa [fCC] using hr.map iso.toHom)
        rw [this, Set.ncard_image_of_injective _ iso.injective]
      have himg : G_del.oddComponents = fCC '' H_del.oddComponents := by
        ext c; constructor
        · intro hc
          rcases hbij.2 c with ⟨K, hK⟩
          refine ⟨K, ?_, hK⟩
          change Odd K.supp.ncard
          rw [← hsupp_eq K, hK]
          exact hc
        · rintro ⟨K, hK, rfl⟩
          change Odd (fCC K).supp.ncard
          rw [hsupp_eq K]
          exact hK
      rw [himg, Set.ncard_image_of_injective _ hbij.1]
    have hodd_gt : S.card + d < H_del.oddComponents.ncard := by
      rw [hodd_eq, ← hU_card]; exact hviol
    -- Build comps : Finset (Finset (Fin m)) from connected components of H_del
    let compSet (K : H_del.ConnectedComponent) : Finset (Fin m) :=
      Finset.univ.filter (fun a : Fin m => ∃ ha : a ∉ S, H_del.connectedComponentMk ⟨a, by simp [Subgraph.deleteVerts, ha]⟩ = K)
    let comps : Finset (Finset (Fin m)) := Finset.univ.image compSet
    have hcomp_inj : Function.Injective compSet := by
      intro K₁ K₂
      revert K₂
      refine ConnectedComponent.ind (fun x K₂ heq => ?_) K₁
      have hx_in : x.1 ∈ compSet (H_del.connectedComponentMk x) := by
        have hxS : x.1 ∉ S := by simpa [Subgraph.deleteVerts] using x.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS, rfl⟩
      rw [heq] at hx_in
      rcases (Finset.mem_filter.mp hx_in).2 with ⟨_, hK⟩
      exact hK
    have hcomp_card : ∀ K : H_del.ConnectedComponent, (compSet K).card = K.supp.ncard := by
      intro K
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_congr (fun a ha => ⟨a, by
        rcases (Finset.mem_filter.mp ha).2 with ⟨haS, _⟩
        simp [Subgraph.deleteVerts, haS]⟩) ?_ ?_ ?_
      · intro a ha
        rcases (Finset.mem_filter.mp ha).2 with ⟨haS, hK⟩
        simpa [ConnectedComponent.mem_supp_iff] using hK
      · intro a₁ a₂ _ _ h; exact congrArg Subtype.val h
      · intro x hx
        have hxS : x.1 ∉ S := by simpa [Subgraph.deleteVerts] using x.2
        refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS, by
          simpa [ConnectedComponent.mem_supp_iff] using hx⟩, rfl⟩
    have hdisj : (comps : Set (Finset (Fin m))).PairwiseDisjoint id := by
      intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_image.mp hC₁ with ⟨K₁, _, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨K₂, _, rfl⟩
      have hK_ne : K₁ ≠ K₂ := fun h => hne (by rw [h])
      dsimp [Function.onFun, id]
      rw [Finset.disjoint_left]; intro a h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨_, e1⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨_, e2⟩
      exact hK_ne (e1.symm.trans e2)
    have hcov : ∀ a b : Fin m, a ≠ b → a ∉ S → b ∉ S → H.Adj a b → ∃ C ∈ comps, a ∈ C ∧ b ∈ C := by
      intro a b _ haS hbS hab
      let xa : ((⊤ : H.Subgraph).deleteVerts (S : Set (Fin m))).verts := ⟨a, by simp [Subgraph.deleteVerts, haS]⟩
      let xb : ((⊤ : H.Subgraph).deleteVerts (S : Set (Fin m))).verts := ⟨b, by simp [Subgraph.deleteVerts, hbS]⟩
      let K := H_del.connectedComponentMk xa
      have hKb : H_del.connectedComponentMk xb = K :=
        ConnectedComponent.sound (SimpleGraph.Adj.reachable (show H_del.Adj xb xa from ⟨⟨trivial, hbS⟩, ⟨trivial, haS⟩, hab.symm⟩))
      exact ⟨compSet K, Finset.mem_image_of_mem _ (Finset.mem_univ K),
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, haS, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbS, hKb⟩⟩
    have hsum_card : ∑ C ∈ comps, C.card = m - S.card := by
      have hun : comps.biUnion id = Finset.univ \ S := by
        ext a; simp only [comps, mem_biUnion, mem_image, mem_univ, true_and, id, mem_sdiff]
        constructor
        · rintro ⟨_, ⟨K, rfl⟩, ha⟩
          exact (Finset.mem_filter.mp ha).2.1
        · intro haS
          let xa : ((⊤ : H.Subgraph).deleteVerts (S : Set (Fin m))).verts := ⟨a, by simp [Subgraph.deleteVerts, haS]⟩
          exact ⟨compSet (H_del.connectedComponentMk xa), ⟨_, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ a, haS, rfl⟩⟩
      have := Finset.card_biUnion hdisj
      rw [hun] at this
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [Finset.card_univ, Fintype.card_fin] at hsd
      simp only [id] at this
      omega
    have hparity : ∑ C ∈ comps, C.card =
        2 * (∑ C ∈ comps, C.card / 2) + H_del.oddComponents.ncard := by
      have hpt : ∀ C ∈ comps, C.card = 2 * (C.card / 2) + (if Odd C.card then 1 else 0) := by
        intro C _; by_cases ho : Odd C.card
        · rw [if_pos ho]; rcases ho with ⟨r, hr⟩; omega
        · rw [if_neg ho]; rcases Nat.not_odd_iff_even.mp ho with ⟨r, hr⟩; omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter]
      congr 1
      have hodd_card_eq : (comps.filter (fun C => Odd C.card)).card = H_del.oddComponents.ncard := by
        rw [← Set.ncard_coe_finset]
        have hset : ((comps.filter (fun C => Odd C.card)) : Set (Finset (Fin m))) =
            compSet '' H_del.oddComponents := by
          ext C; simp only [Finset.mem_coe, mem_filter, comps, mem_image, mem_univ, true_and, Set.mem_image]
          constructor
          · rintro ⟨⟨K, rfl⟩, hodd⟩
            refine ⟨K, ?_, rfl⟩
            change Odd K.supp.ncard; rwa [← hcomp_card K]
          · rintro ⟨K, hodd, rfl⟩
            refine ⟨⟨K, rfl⟩, ?_⟩
            rw [hcomp_card K]; exact hodd
        rw [hset, Set.ncard_image_of_injective _ hcomp_inj]
      exact hodd_card_eq
    refine ⟨S, comps, hdisj, hcov, by omega⟩

/-- Complete bipartite graph `K_{2,r}` on `Fin (2 + r)`. -/
def graphK2r (r : ℕ) : SimpleGraph (Fin (2 + r)) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)
  symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inr ⟨h1.2, h1.1⟩) (fun h2 => Or.inl ⟨h2.2, h2.1⟩)⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

instance instDecidableRelK2r (r : ℕ) : DecidableRel (graphK2r r).Adj :=
  fun u v => inferInstanceAs (Decidable ((u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)))

/-- Book graph `B_r = K_2 + \overline{K_r}` on `Fin (2 + r)` (spine `0 ~ 1`, `r` triangles). -/
def graphBook (r : ℕ) : SimpleGraph (Fin (2 + r)) where
  Adj u v := u ≠ v ∧ (u.val < 2 ∨ v.val < 2)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelBook (r : ℕ) : DecidableRel (graphBook r).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (u.val < 2 ∨ v.val < 2)))

/-- Disjoint union `r K_{2,q}` on `Fin (r * (2 + q))`. -/
def graphDisjointK2q (r q : ℕ) : SimpleGraph (Fin (r * (2 + q))) where
  Adj u v := u.val / (2 + q) = v.val / (2 + q) ∧
    ((u.val % (2 + q) < 2 ∧ 2 ≤ v.val % (2 + q)) ∨ (2 ≤ u.val % (2 + q) ∧ v.val % (2 + q) < 2))
  symm := ⟨fun _ _ ⟨hq, h⟩ => ⟨hq.symm, h.elim (fun h1 => Or.inr ⟨h1.2, h1.1⟩) (fun h2 => Or.inl ⟨h2.2, h2.1⟩)⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

instance instDecidableRelDisjointK2q (r q : ℕ) : DecidableRel (graphDisjointK2q r q).Adj :=
  fun u v => inferInstanceAs (Decidable (u.val / (2 + q) = v.val / (2 + q) ∧
    ((u.val % (2 + q) < 2 ∧ 2 ≤ v.val % (2 + q)) ∨ (2 ≤ u.val % (2 + q) ∧ v.val % (2 + q) < 2))))

/-- Extract `r` pairwise distinct rainbow `K_{2,r}` leaves from a matching of size `≥ r`
in the bichromatic cherry graph on `AllowedC` witnessed by vertices in `AllowedV`. -/
private lemma matching_to_rainbow_K2r {n m t r : ℕ} (c : BalancedColoring n m t)
    {u v : Fin n} (_huv : u ≠ v)
    (AllowedV : Finset (Fin n)) (_hAV : u ∉ AllowedV ∧ v ∉ AllowedV)
    (AllowedC : Finset (Fin m))
    (H : SimpleGraph (Fin m))
    (hH_iff : ∀ a b : Fin m, H.Adj a b ↔
      a ≠ b ∧ a ∈ AllowedC ∧ b ∈ AllowedC ∧
      ∃ x ∈ AllowedV, (c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a))
    (M : H.Subgraph) (hM : M.IsMatching) (hcard : 2 * (r - 1) < M.verts.ncard) :
    ∃ (xs : Fin r ↪ Fin n),
      (∀ i : Fin r, xs i ∈ AllowedV) ∧
      (∀ i : Fin r, c.color u (xs i) ∈ AllowedC ∧ c.color v (xs i) ∈ AllowedC) ∧
      (∀ i : Fin r, c.color u (xs i) ≠ c.color v (xs i)) ∧
      (∀ i j : Fin r, i ≠ j →
        c.color u (xs i) ≠ c.color u (xs j) ∧
        c.color u (xs i) ≠ c.color v (xs j) ∧
        c.color v (xs i) ≠ c.color v (xs j)) := by
  classical
  -- M.verts has card 2 * M.edgeFinset.card
  let Efin : Finset (Sym2 (Fin m)) := M.edgeSet.toFinset
  have hE_card : 2 * Efin.card = M.verts.ncard := by
    have hbij : ∀ e ∈ Efin, (Finset.univ.filter (fun a : Fin m => a ∈ e ∧ a ∈ M.verts)).card = 2 := by
      intro e he
      have hme : e ∈ M.edgeSet := Set.mem_toFinset.mp he
      have ha1 : e.out.1 ∈ M.verts := M.edge_vert (by
        have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
        exact (M.mem_edgeSet).mp (ho.symm ▸ hme))
      have ha2 : e.out.2 ∈ M.verts := M.edge_vert (M.symm.symm _ _ (by
        have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
        exact (M.mem_edgeSet).mp (ho.symm ▸ hme)))
      have hadj : M.Adj e.out.1 e.out.2 := by
        have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
        exact (M.mem_edgeSet).mp (ho.symm ▸ hme)
      have hne12 : e.out.1 ≠ e.out.2 := H.ne_of_adj (M.adj_sub hadj)
      have hset : Finset.univ.filter (fun a : Fin m => a ∈ e ∧ a ∈ M.verts) = {e.out.1, e.out.2} := by
        ext a; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hae, _⟩
          have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
          have hae' : a ∈ s(e.out.1, e.out.2) := by rwa [ho]
          exact Sym2.mem_iff.mp hae'
        · rintro (rfl | rfl)
          · exact ⟨out_fst_mem e, ha1⟩
          · exact ⟨out_snd_mem e, ha2⟩
      rw [hset, Finset.card_pair hne12]
    have hVfin : M.verts.toFinset = Efin.biUnion (fun e => Finset.univ.filter (fun a : Fin m => a ∈ e ∧ a ∈ M.verts)) := by
      ext a; simp only [Set.mem_toFinset, mem_biUnion, mem_filter, mem_univ, true_and]
      constructor
      · intro ha
        rcases hM ha with ⟨b, hab, _⟩
        exact ⟨s(a, b), Set.mem_toFinset.mpr ((M.mem_edgeSet).mpr hab), Sym2.mem_mk_left a b, ha⟩
      · rintro ⟨_, _, _, ha⟩; exact ha
    have hdisj : (Efin : Set (Sym2 (Fin m))).PairwiseDisjoint
        (fun e => Finset.univ.filter (fun a : Fin m => a ∈ e ∧ a ∈ M.verts)) := by
      intro e₁ h₁ e₂ h₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro a ha1 ha2
      have h1e := Set.mem_toFinset.mp h₁
      have h2e := Set.mem_toFinset.mp h₂
      have hpair : ∀ (e : Sym2 (Fin m)), e ∈ M.edgeSet → a ∈ e → ∃ b, M.Adj a b ∧ e = s(a, b) := by
        intro e he hae
        have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
        have hadj : M.Adj e.out.1 e.out.2 := (M.mem_edgeSet).mp (ho.symm ▸ he)
        have hae' : a ∈ s(e.out.1, e.out.2) := by rwa [ho]
        rcases Sym2.mem_iff.mp hae' with h | h
        · exact ⟨e.out.2, h ▸ hadj, ho.symm.trans (by rw [h])⟩
        · exact ⟨e.out.1, M.symm.symm _ _ (h ▸ hadj), ho.symm.trans (by rw [h, Sym2.eq_swap])⟩
      rcases hpair e₁ h1e (Finset.mem_filter.mp ha1).2.1 with ⟨b₁, hb₁, he₁⟩
      rcases hpair e₂ h2e (Finset.mem_filter.mp ha2).2.1 with ⟨b₂, hb₂, he₂⟩
      have hbeq : b₁ = b₂ := hM.eq_of_adj_left hb₁ hb₂
      exact hne (by rw [he₁, he₂, hbeq])
    rw [Set.ncard_eq_toFinset_card', hVfin, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl hbij, Finset.sum_const, smul_eq_mul, mul_comm]
  have hr_le : r ≤ Efin.card := by omega
  rcases Finset.exists_subset_card_eq hr_le with ⟨Es, hEs_sub, hEs_card⟩
  let eqv : Fin r ≃ Es := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hEs_card])).symm
  -- For each selected edge, choose a witnessing vertex x i ∈ AllowedV
  have hwit : ∀ i : Fin r, ∃ x ∈ AllowedV,
      c.color u x ∈ AllowedC ∧ c.color v x ∈ AllowedC ∧ c.color u x ≠ c.color v x ∧
      (eqv i).1 = s(c.color u x, c.color v x) := by
    intro i
    let e : Sym2 (Fin m) := (eqv i).1
    have he_M : e ∈ M.edgeSet := Set.mem_toFinset.mp (hEs_sub (eqv i).2)
    have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
    have hadj_M : M.Adj e.out.1 e.out.2 := (M.mem_edgeSet).mp (ho.symm ▸ he_M)
    rcases (hH_iff e.out.1 e.out.2).mp (M.adj_sub hadj_M) with ⟨hab, haC, hbC, x, hxAV, hor⟩
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨x, hxAV, h1 ▸ haC, h2 ▸ hbC, by rw [h1, h2]; exact hab, by rw [h1, h2, ho]⟩
    · exact ⟨x, hxAV, h1 ▸ hbC, h2 ▸ haC, by rw [h1, h2]; exact hab.symm, by rw [h1, h2, Sym2.eq_swap, ho]⟩
  choose xfun hxAV hxCu hxCv hxCne hxedge using hwit
  -- Endpoints of distinct edges in M are completely disjoint!
  have hcol_disj : ∀ i j : Fin r, i ≠ j →
      c.color u (xfun i) ≠ c.color u (xfun j) ∧
      c.color u (xfun i) ≠ c.color v (xfun j) ∧
      c.color v (xfun i) ≠ c.color v (xfun j) := by
    intro i j hij
    have he_ne : (eqv i).1 ≠ (eqv j).1 := fun h => hij (eqv.injective (Subtype.ext h))
    have hM_i : M.Adj (c.color u (xfun i)) (c.color v (xfun i)) := by
      have hmem : s(c.color u (xfun i), c.color v (xfun i)) ∈ M.edgeSet :=
        (hxedge i) ▸ Set.mem_toFinset.mp (hEs_sub (eqv i).2)
      exact (M.mem_edgeSet).mp hmem
    have hM_j : M.Adj (c.color u (xfun j)) (c.color v (xfun j)) := by
      have hmem : s(c.color u (xfun j), c.color v (xfun j)) ∈ M.edgeSet :=
        (hxedge j) ▸ Set.mem_toFinset.mp (hEs_sub (eqv j).2)
      exact (M.mem_edgeSet).mp hmem
    refine ⟨?_, ?_, ?_⟩
    · intro h; apply he_ne
      have hv_eq := hM.eq_of_adj_left (h ▸ hM_i) hM_j
      rw [hxedge i, hxedge j, h, hv_eq]
    · intro h; apply he_ne
      have hv_eq := hM.eq_of_adj_left (h ▸ hM_i) (M.symm.symm _ _ hM_j)
      rw [hxedge i, hxedge j, h, hv_eq, Sym2.eq_swap]
    · intro h; apply he_ne
      have hv_eq := hM.eq_of_adj_left (h ▸ M.symm.symm _ _ hM_i) (M.symm.symm _ _ hM_j)
      rw [hxedge i, hxedge j, h, hv_eq, Sym2.eq_swap]
  have hxinj : Function.Injective xfun := by
    intro i j heq
    by_contra hne
    exact (hcol_disj i j hne).1 (by rw [heq])
  exact ⟨⟨xfun, hxinj⟩, hxAV, fun i => ⟨hxCu i, hxCv i⟩, hxCne, hcol_disj⟩

/-- **Hypothesis-Free Theorem (`K_{2,r}`, zero exceptions)**:
For ALL `r ≥ 2`, `m ≥ 3r - 1`, and ALL `t ≥ 1`, every balanced `m`-coloring of `K_{mt+1}`
contains a rainbow `K_{2,r}`. -/
theorem hasRainbow_K2r_zero_exc {n m t r : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hr : 2 ≤ r) (hm : 3 * r - 1 ≤ m) (ht : 1 ≤ t) :
    HasRainbow c (graphK2r r) := by
  classical
  by_contra hno_rain
  -- For every ordered pair (u, v) with u ≠ v, define the bichromatic cherry graph H_{u,v}
  have hpair_ub : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
      (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)).card ≤
      3 * (r - 1) * t := by
    intro u v hv
    have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
    let AV := (Finset.univ.erase u).erase v
    let w (a b : Fin m) : ℕ :=
      (Finset.univ.filter (fun x : Fin n => x ∈ AV ∧
        ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)))).card
    let H : SimpleGraph (Fin m) := {
      Adj := fun a b => a ≠ b ∧ w a b ≠ 0
      symm := ⟨fun a b ⟨hne, hw⟩ => ⟨hne.symm, by
        have : w a b = w b a := by unfold w; congr 1; ext x; simp only [mem_filter, mem_univ, true_and]; tauto
        rwa [← this]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
    }
    have hH_iff : ∀ a b : Fin m, H.Adj a b ↔
        a ≠ b ∧ a ∈ (Finset.univ : Finset (Fin m)) ∧ b ∈ (Finset.univ : Finset (Fin m)) ∧
        ∃ x ∈ AV, (c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a) := by
      intro a b; simp only [H, Finset.mem_univ, true_and, w, ne_eq, Finset.card_eq_zero,
        ← Finset.nonempty_iff_ne_empty, Finset.Nonempty, mem_filter]
    have hno_match : ∀ M : H.Subgraph, M.IsMatching → M.verts.ncard ≤ 2 * (r - 1) := by
      intro M hM
      by_contra hbig
      have h2r : 2 * (r - 1) < M.verts.ncard := Nat.lt_of_not_ge hbig
      rcases matching_to_rainbow_K2r c huv AV
          ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl,
           fun h => (Finset.mem_erase.mp h).1 rfl⟩
          Finset.univ H hH_iff M hM h2r with ⟨xs, hxsAV, _, hne_i, hdisj_ij⟩
      let f : Fin (2 + r) → Fin n := fun p =>
        if p.val = 0 then u else if p.val = 1 then v else xs ⟨p.val - 2, by omega⟩
      have hfinj : Function.Injective f := by
        intro p q hpq
        have hp_ne : ∀ i : Fin r, xs i ≠ u ∧ xs i ≠ v := fun i =>
          ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (hxsAV i)).2).1, (Finset.mem_erase.mp (hxsAV i)).1⟩
        by_cases hp0 : p.val = 0 <;> by_cases hq0 : q.val = 0
        · exact Fin.ext (hp0.trans hq0.symm)
        · by_cases hq1 : q.val = 1
          · dsimp only [f] at hpq; rw [if_pos hp0, if_neg hq0, if_pos hq1] at hpq; exact (huv hpq).elim
          · dsimp only [f] at hpq; rw [if_pos hp0, if_neg hq0, if_neg hq1] at hpq; exact ((hp_ne _).1 hpq.symm).elim
        · by_cases hp1 : p.val = 1
          · dsimp only [f] at hpq; rw [if_neg hp0, if_pos hp1, if_pos hq0] at hpq; exact (huv hpq.symm).elim
          · dsimp only [f] at hpq; rw [if_neg hp0, if_neg hp1, if_pos hq0] at hpq; exact ((hp_ne _).1 hpq).elim
        · by_cases hp1 : p.val = 1 <;> by_cases hq1 : q.val = 1
          · exact Fin.ext (hp1.trans hq1.symm)
          · dsimp only [f] at hpq; rw [if_neg hp0, if_pos hp1, if_neg hq0, if_neg hq1] at hpq; exact ((hp_ne _).2 hpq.symm).elim
          · dsimp only [f] at hpq; rw [if_neg hp0, if_neg hp1, if_neg hq0, if_pos hq1] at hpq; exact ((hp_ne _).2 hpq).elim
          · dsimp only [f] at hpq; rw [if_neg hp0, if_neg hp1, if_neg hq0, if_neg hq1] at hpq
            have hi := congrArg Fin.val (xs.injective hpq)
            dsimp at hi; exact Fin.ext (by omega)
      apply hno_rain
      refine ⟨⟨f, hfinj⟩, ?_⟩
      intro a b a' b' hab hab' hcol
      -- Normalize each edge (a, b) to (0 or 1, leaf i)
      have hnorm : ∀ (p q : Fin (2 + r)), (graphK2r r).Adj p q →
          ∃ (s : Fin 2) (i : Fin r), s(p, q) = s(⟨s.val, by omega⟩, ⟨2 + i.val, by omega⟩) ∧
            c.color (f p) (f q) = if s.val = 0 then c.color u (xs i) else c.color v (xs i) := by
        intro p q hpq
        rcases hpq with ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩
        · refine ⟨⟨p.val, hp2⟩, ⟨q.val - 2, by omega⟩,
            by apply Sym2.eq_iff.mpr; left; exact ⟨rfl, Fin.ext (by dsimp; omega)⟩, ?_⟩
          by_cases hp0 : p.val = 0
          · dsimp only [f]; rw [if_pos hp0, if_neg (show q.val ≠ 0 by omega), if_neg (show q.val ≠ 1 by omega), if_pos hp0]
          · have hp1 : p.val = 1 := by omega
            dsimp only [f]; rw [if_neg hp0, if_pos hp1, if_neg (show q.val ≠ 0 by omega), if_neg (show q.val ≠ 1 by omega), if_neg hp0]
        · refine ⟨⟨q.val, hq2⟩, ⟨p.val - 2, by omega⟩,
            by apply Sym2.eq_iff.mpr; right; exact ⟨Fin.ext (by dsimp; omega), rfl⟩, ?_⟩
          rw [c.symm]
          by_cases hq0 : q.val = 0
          · dsimp only [f]; rw [if_pos hq0, if_neg (show p.val ≠ 0 by omega), if_neg (show p.val ≠ 1 by omega), if_pos hq0]
          · have hq1 : q.val = 1 := by omega
            dsimp only [f]; rw [if_neg hq0, if_pos hq1, if_neg (show p.val ≠ 0 by omega), if_neg (show p.val ≠ 1 by omega), if_neg hq0]
      rcases hnorm a b hab with ⟨s1, i1, he1, hc1⟩
      rcases hnorm a' b' hab' with ⟨s2, i2, he2, hc2⟩
      change c.color (f a) (f b) = c.color (f a') (f b') at hcol
      rw [hc1, hc2] at hcol
      have hij : i1 = i2 := by
        by_contra hne
        have hd := hdisj_ij i1 i2 hne
        fin_cases s1 <;> fin_cases s2 <;> simp at hcol
        · exact hd.1 hcol
        · exact hd.2.1 hcol
        · exact (hdisj_ij i2 i1 (Ne.symm hne)).2.1 hcol.symm
        · exact hd.2.2 hcol
      subst hij
      have hss : s1 = s2 := by
        fin_cases s1 <;> fin_cases s2 <;> simp at hcol ⊢
        · exact (hne_i i1 hcol).elim
        · exact (hne_i i1 hcol.symm).elim
      subst hss
      exact he1.trans he2.symm
    rcases tutte_berge_of_no_large_matching H hno_match with ⟨S, comps, hdisj, hcov, htb⟩
    have hw_sym : ∀ a b, w a b = w b a := fun a b => by
      unfold w; congr 1; ext x; simp only [mem_filter, mem_univ, true_and]; tauto
    have hw_deg : ∀ a, ∑ b ∈ Finset.univ.erase a, w a b ≤ 2 * t := by
      intro a
      let S1 (b : Fin m) := Finset.univ.filter (fun x : Fin n => x ≠ u ∧ c.color u x = a ∧ c.color v x = b)
      let S2 (b : Fin m) := Finset.univ.filter (fun x : Fin n => x ≠ v ∧ c.color v x = a ∧ c.color u x = b)
      have hpt : ∀ b ∈ Finset.univ.erase a, w a b ≤ (S1 b).card + (S2 b).card := fun b _ => by
        refine le_trans (Finset.card_le_card fun x hx => ?_) (Finset.card_union_le _ _)
        rcases (Finset.mem_filter.mp hx).2 with ⟨hxAV, hor⟩
        have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hxAV).2).1
        have hxv : x ≠ v := (Finset.mem_erase.mp hxAV).1
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxu, h1, h2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv, h2, h1⟩)
      have hs1 : ∑ b ∈ Finset.univ.erase a, (S1 b).card ≤ t := by
        have hd : Set.PairwiseDisjoint ((Finset.univ.erase a) : Set (Fin m)) S1 := by
          intro b₁ _ b₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
        rw [← Finset.card_biUnion hd]
        calc _ ≤ (c.colorNeighbors u a).card := Finset.card_le_card fun x hx => by
              rcases Finset.mem_biUnion.mp hx with ⟨_, _, h⟩
              exact BalancedColoring.mem_colorNeighbors.mpr ⟨(Finset.mem_filter.mp h).2.1, (Finset.mem_filter.mp h).2.2.1⟩
          _ = t := c.card_colorNeighbors u a
      have hs2 : ∑ b ∈ Finset.univ.erase a, (S2 b).card ≤ t := by
        have hd : Set.PairwiseDisjoint ((Finset.univ.erase a) : Set (Fin m)) S2 := by
          intro b₁ _ b₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
        rw [← Finset.card_biUnion hd]
        calc _ ≤ (c.colorNeighbors v a).card := Finset.card_le_card fun x hx => by
              rcases Finset.mem_biUnion.mp hx with ⟨_, _, h⟩
              exact BalancedColoring.mem_colorNeighbors.mpr ⟨(Finset.mem_filter.mp h).2.1, (Finset.mem_filter.mp h).2.2.1⟩
          _ = t := c.card_colorNeighbors v a
      calc ∑ b ∈ Finset.univ.erase a, w a b
          ≤ ∑ b ∈ Finset.univ.erase a, ((S1 b).card + (S2 b).card) := Finset.sum_le_sum hpt
        _ = ∑ b ∈ Finset.univ.erase a, (S1 b).card + ∑ b ∈ Finset.univ.erase a, (S2 b).card := Finset.sum_add_distrib
        _ ≤ 2 * t := by omega
    have hTB_le := tutte_berge_weighted_le w hw_sym hw_deg S comps hdisj
      (fun a b hab haS hbS hw0 => hcov a b hab haS hbS ⟨hab, hw0⟩) htb
    have hsum_w : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w a b =
        2 * (Finset.univ.filter (fun x : Fin n => x ≠ u ∧ x ≠ v ∧ c.color u x ≠ c.color v x)).card := by
      unfold w; simp_rw [Finset.card_filter]
      have hswap : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, ∑ x : Fin n,
          (if x ∈ AV ∧ ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)) then 1 else 0) =
          ∑ x : Fin n, ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
            (if x ∈ AV ∧ ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)) then 1 else 0) := by
        calc _ = ∑ a : Fin m, ∑ x : Fin n, ∑ b ∈ Finset.univ.erase a, _ :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap]
      have hfix : ∀ x : Fin n,
          ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
            (if x ∈ AV ∧ ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)) then 1 else 0) =
          2 * (if x ≠ u ∧ x ≠ v ∧ c.color u x ≠ c.color v x then 1 else 0) := by
        intro x
        by_cases hx : x ≠ u ∧ x ≠ v ∧ c.color u x ≠ c.color v x
        · rcases hx with ⟨hxu, hxv, hne⟩
          have hxAV : x ∈ AV := Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩
          rw [if_pos ⟨hxu, hxv, hne⟩, mul_one]
          let c1 := c.color u x; let c2 := c.color v x
          have hsub : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
              (if x ∈ AV ∧ ((c1 = a ∧ c2 = b) ∨ (c1 = b ∧ c2 = a)) then 1 else 0) =
              ∑ a ∈ ({c1, c2} : Finset (Fin m)), ∑ b ∈ Finset.univ.erase a,
                (if x ∈ AV ∧ ((c1 = a ∧ c2 = b) ∨ (c1 = b ∧ c2 = a)) then 1 else 0) := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
            simp only [mem_insert, mem_singleton, not_or] at ha
            exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha.1, Ne.symm ha.2]
          rw [hsub, Finset.sum_pair hne]
          have ht1 : ∑ b ∈ Finset.univ.erase c1,
              (if x ∈ AV ∧ ((c1 = c1 ∧ c2 = b) ∨ (c1 = b ∧ c2 = c1)) then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single c2]
            · exact if_pos ⟨hxAV, Or.inl ⟨rfl, rfl⟩⟩
            · intro b hb hbc2; simp [Ne.symm hbc2, Ne.symm (Finset.mem_erase.mp hb).1]
            · intro h; exact (h (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c2⟩)).elim
          have ht2 : ∑ b ∈ Finset.univ.erase c2,
              (if x ∈ AV ∧ ((c1 = c2 ∧ c2 = b) ∨ (c1 = b ∧ c2 = c2)) then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single c1]
            · exact if_pos ⟨hxAV, Or.inr ⟨rfl, rfl⟩⟩
            · intro b hb hbc1; simp [Ne.symm hbc1, Ne.symm (Finset.mem_erase.mp hb).1]
            · intro h; exact (h (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c1⟩)).elim
          rw [ht1, ht2]
        · rw [if_neg hx, mul_zero]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => ?_
          have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
          have hf : ¬ (x ∈ AV ∧ ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a))) := by
            rintro ⟨hxAV, hor⟩
            have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hxAV).2).1
            have hxv : x ≠ v := (Finset.mem_erase.mp hxAV).1
            rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hx ⟨hxu, hxv, by rw [h1, h2]; exact hab⟩
            · exact hx ⟨hxu, hxv, by rw [h1, h2]; exact hab.symm⟩
          simp [hf]
      exact (Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun x _ => hfix x).trans
        (Finset.mul_sum Finset.univ _ 2).symm
    have h6eq : 6 * (r - 1) * t = 2 * (3 * (r - 1) * t) := by ring
    omega
  have hsum_le : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
      (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)).card ≤
      n * (n - 1) * (3 * (r - 1) * t) := by
    calc _ ≤ ∑ u : Fin n, ∑ _v ∈ Finset.univ.erase u, (3 * (r - 1) * t) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum (hpair_ub u)
      _ = n * (n - 1) * (3 * (r - 1) * t) := by simp [Finset.sum_const, Finset.card_erase_of_mem, mul_assoc]
  rw [sum_nonloop_cherries_eq c hn] at hsum_le
  have hpos : 0 < n * (n - 1) * t := by
    have hm1 : 1 ≤ m := by omega
    have hn2 : 2 ≤ n := by rw [hn]; nlinarith
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) ht
  have hcancel : m - 1 ≤ 3 * (r - 1) := by
    have h1 : n * (n - 1) * t * (m - 1) ≤ n * (n - 1) * t * (3 * (r - 1)) := by
      calc _ = n * (n - 1) * (m - 1) * t := by ring
        _ ≤ n * (n - 1) * (3 * (r - 1) * t) := hsum_le
        _ = n * (n - 1) * t * (3 * (r - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left h1 hpos
  omega

/-- **Hypothesis-Free Theorem (Book `B_r`, zero exceptions)**:
For ALL `r ≥ 1`, `m ≥ 3r`, and ALL `t ≥ 1`, every balanced `m`-coloring of `K_{mt+1}`
contains a rainbow Book `B_r` (in particular `B_3` for ALL `m ≥ 9, t ≥ 1`). -/
theorem hasRainbow_Book_Br_zero_exc {n m t r : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hr : 1 ≤ r) (hm : 3 * r ≤ m) (ht : 1 ≤ t) :
    HasRainbow c (graphBook r) := by
  classical
  by_contra hno_rain
  have hpair_ub : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
      (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧
        c.color u w ≠ c.color v w ∧ c.color u w ≠ c.color u v ∧ c.color v w ≠ c.color u v)).card ≤
      3 * (r - 1) * t := by
    intro u v hv
    have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
    let AV := (Finset.univ.erase u).erase v
    let AC := Finset.univ.erase (c.color u v)
    let w (a b : Fin m) : ℕ :=
      (Finset.univ.filter (fun x : Fin n => x ∈ AV ∧ a ∈ AC ∧ b ∈ AC ∧
        ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)))).card
    let H : SimpleGraph (Fin m) := {
      Adj := fun a b => a ≠ b ∧ w a b ≠ 0
      symm := ⟨fun a b ⟨hne, hw⟩ => ⟨hne.symm, by
        have : w a b = w b a := by unfold w; congr 1; ext x; simp only [mem_filter, mem_univ, true_and]; tauto
        rwa [← this]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
    }
    have hH_iff : ∀ a b : Fin m, H.Adj a b ↔
        a ≠ b ∧ a ∈ AC ∧ b ∈ AC ∧
        ∃ x ∈ AV, (c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a) := by
      intro a b; simp only [H, w, ne_eq, Finset.card_eq_zero,
        ← Finset.nonempty_iff_ne_empty, Finset.Nonempty, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hne, x, hxAV, ha, hb, hor⟩; exact ⟨hne, ha, hb, x, hxAV, hor⟩
      · rintro ⟨hne, ha, hb, x, hxAV, hor⟩; exact ⟨hne, x, hxAV, ha, hb, hor⟩
    have hno_match : ∀ M : H.Subgraph, M.IsMatching → M.verts.ncard ≤ 2 * (r - 1) := by
      intro M hM
      by_contra hbig
      have h2r : 2 * (r - 1) < M.verts.ncard := Nat.lt_of_not_ge hbig
      rcases matching_to_rainbow_K2r c huv AV
          ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl,
           fun h => (Finset.mem_erase.mp h).1 rfl⟩
          AC H hH_iff M hM h2r with ⟨xs, hxsAV, hxsAC, hne_i, hdisj_ij⟩
      let f : Fin (2 + r) → Fin n := fun p =>
        if p.val = 0 then u else if p.val = 1 then v else xs ⟨p.val - 2, by omega⟩
      have hfinj : Function.Injective f := by
        intro p q hpq
        have hp_ne : ∀ i : Fin r, xs i ≠ u ∧ xs i ≠ v := fun i =>
          ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (hxsAV i)).2).1, (Finset.mem_erase.mp (hxsAV i)).1⟩
        by_cases hp0 : p.val = 0 <;> by_cases hq0 : q.val = 0
        · exact Fin.ext (hp0.trans hq0.symm)
        · by_cases hq1 : q.val = 1
          · dsimp only [f] at hpq; rw [if_pos hp0, if_neg hq0, if_pos hq1] at hpq; exact (huv hpq).elim
          · dsimp only [f] at hpq; rw [if_pos hp0, if_neg hq0, if_neg hq1] at hpq; exact ((hp_ne _).1 hpq.symm).elim
        · by_cases hp1 : p.val = 1
          · dsimp only [f] at hpq; rw [if_neg hp0, if_pos hp1, if_pos hq0] at hpq; exact (huv hpq.symm).elim
          · dsimp only [f] at hpq; rw [if_neg hp0, if_neg hp1, if_pos hq0] at hpq; exact ((hp_ne _).1 hpq).elim
        · by_cases hp1 : p.val = 1 <;> by_cases hq1 : q.val = 1
          · exact Fin.ext (hp1.trans hq1.symm)
          · dsimp only [f] at hpq; rw [if_neg hp0, if_pos hp1, if_neg hq0, if_neg hq1] at hpq; exact ((hp_ne _).2 hpq.symm).elim
          · dsimp only [f] at hpq; rw [if_neg hp0, if_neg hp1, if_neg hq0, if_pos hq1] at hpq; exact ((hp_ne _).2 hpq).elim
          · dsimp only [f] at hpq; rw [if_neg hp0, if_neg hp1, if_neg hq0, if_neg hq1] at hpq
            have hi := congrArg Fin.val (xs.injective hpq)
            dsimp at hi; exact Fin.ext (by omega)
      apply hno_rain
      refine ⟨⟨f, hfinj⟩, ?_⟩
      intro a b a' b' hab hab' hcol
      -- Every edge of B_r is either spine (0,1) or leaf (s ∈ {0,1}, 2 + i)
      have hnorm : ∀ (p q : Fin (2 + r)), (graphBook r).Adj p q →
          (s(p, q) = s(⟨0, by omega⟩, ⟨1, by omega⟩) ∧ c.color (f p) (f q) = c.color u v) ∨
          ∃ (s : Fin 2) (i : Fin r), s(p, q) = s(⟨s.val, by omega⟩, ⟨2 + i.val, by omega⟩) ∧
            c.color (f p) (f q) = if s.val = 0 then c.color u (xs i) else c.color v (xs i) := by
        intro p q ⟨hpq_ne, hpq⟩
        by_cases hsp : p.val < 2 ∧ q.val < 2
        · left
          have hne_val : p.val ≠ q.val := fun h => hpq_ne (Fin.ext h)
          by_cases hp0 : p.val = 0
          · have hq1 : q.val = 1 := by omega
            exact ⟨Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext hp0, Fin.ext hq1⟩), by
              dsimp only [f]; rw [if_pos hp0, if_neg (show q.val ≠ 0 by omega), if_pos hq1]⟩
          · have hp1 : p.val = 1 := by omega
            have hq0 : q.val = 0 := by omega
            exact ⟨Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext hp1, Fin.ext hq0⟩), by
              dsimp only [f]; rw [if_neg hp0, if_pos hp1, if_pos hq0, c.symm]⟩
        · right
          rcases hpq with hp2 | hq2
          · have hq_ge : 2 ≤ q.val := by omega
            refine ⟨⟨p.val, hp2⟩, ⟨q.val - 2, by omega⟩,
              Sym2.eq_iff.mpr (Or.inl ⟨rfl, Fin.ext (by dsimp; omega)⟩), ?_⟩
            by_cases hp0 : p.val = 0
            · dsimp only [f]; rw [if_pos hp0, if_neg (show q.val ≠ 0 by omega), if_neg (show q.val ≠ 1 by omega), if_pos hp0]
            · have hp1 : p.val = 1 := by omega
              dsimp only [f]; rw [if_neg hp0, if_pos hp1, if_neg (show q.val ≠ 0 by omega), if_neg (show q.val ≠ 1 by omega), if_neg hp0]
          · have hp_ge : 2 ≤ p.val := by omega
            refine ⟨⟨q.val, hq2⟩, ⟨p.val - 2, by omega⟩,
              Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by dsimp; omega), rfl⟩), ?_⟩
            rw [c.symm]
            by_cases hq0 : q.val = 0
            · dsimp only [f]; rw [if_pos hq0, if_neg (show p.val ≠ 0 by omega), if_neg (show p.val ≠ 1 by omega), if_pos hq0]
            · have hq1 : q.val = 1 := by omega
              dsimp only [f]; rw [if_neg hq0, if_pos hq1, if_neg (show p.val ≠ 0 by omega), if_neg (show p.val ≠ 1 by omega), if_neg hq0]
      rcases hnorm a b hab with ⟨he1, hc1⟩ | ⟨s1, i1, he1, hc1⟩ <;>
      rcases hnorm a' b' hab' with ⟨he2, hc2⟩ | ⟨s2, i2, he2, hc2⟩
      · exact he1.trans he2.symm
      · change c.color (f a) (f b) = c.color (f a') (f b') at hcol
        rw [hc1, hc2] at hcol
        fin_cases s2 <;> simp at hcol
        · exact ((Finset.mem_erase.mp (hxsAC i2).1).1 hcol.symm).elim
        · exact ((Finset.mem_erase.mp (hxsAC i2).2).1 hcol.symm).elim
      · change c.color (f a) (f b) = c.color (f a') (f b') at hcol
        rw [hc1, hc2] at hcol
        fin_cases s1 <;> simp at hcol
        · exact ((Finset.mem_erase.mp (hxsAC i1).1).1 hcol).elim
        · exact ((Finset.mem_erase.mp (hxsAC i1).2).1 hcol).elim
      · change c.color (f a) (f b) = c.color (f a') (f b') at hcol
        rw [hc1, hc2] at hcol
        have hij : i1 = i2 := by
          by_contra hne
          have hd := hdisj_ij i1 i2 hne
          fin_cases s1 <;> fin_cases s2 <;> simp at hcol
          · exact hd.1 hcol
          · exact hd.2.1 hcol
          · exact (hdisj_ij i2 i1 (Ne.symm hne)).2.1 hcol.symm
          · exact hd.2.2 hcol
        subst hij
        have hss : s1 = s2 := by
          fin_cases s1 <;> fin_cases s2 <;> simp at hcol ⊢
          · exact (hne_i i1 hcol).elim
          · exact (hne_i i1 hcol.symm).elim
        subst hss
        exact he1.trans he2.symm
    rcases tutte_berge_of_no_large_matching H hno_match with ⟨S, comps, hdisj, hcov, htb⟩
    have hw_sym : ∀ a b, w a b = w b a := fun a b => by
      unfold w; congr 1; ext x; simp only [mem_filter, mem_univ, true_and]; tauto
    have hw_deg : ∀ a, ∑ b ∈ Finset.univ.erase a, w a b ≤ 2 * t := by
      intro a
      let S1 (b : Fin m) := Finset.univ.filter (fun x : Fin n => x ≠ u ∧ c.color u x = a ∧ c.color v x = b)
      let S2 (b : Fin m) := Finset.univ.filter (fun x : Fin n => x ≠ v ∧ c.color v x = a ∧ c.color u x = b)
      have hpt : ∀ b ∈ Finset.univ.erase a, w a b ≤ (S1 b).card + (S2 b).card := fun b _ => by
        refine le_trans (Finset.card_le_card fun x hx => ?_) (Finset.card_union_le _ _)
        rcases (Finset.mem_filter.mp hx).2 with ⟨hxAV, _, _, hor⟩
        have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hxAV).2).1
        have hxv : x ≠ v := (Finset.mem_erase.mp hxAV).1
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxu, h1, h2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv, h2, h1⟩)
      have hs1 : ∑ b ∈ Finset.univ.erase a, (S1 b).card ≤ t := by
        have hd : Set.PairwiseDisjoint ((Finset.univ.erase a) : Set (Fin m)) S1 := by
          intro b₁ _ b₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
        rw [← Finset.card_biUnion hd]
        calc _ ≤ (c.colorNeighbors u a).card := Finset.card_le_card fun x hx => by
              rcases Finset.mem_biUnion.mp hx with ⟨_, _, h⟩
              exact BalancedColoring.mem_colorNeighbors.mpr ⟨(Finset.mem_filter.mp h).2.1, (Finset.mem_filter.mp h).2.2.1⟩
          _ = t := c.card_colorNeighbors u a
      have hs2 : ∑ b ∈ Finset.univ.erase a, (S2 b).card ≤ t := by
        have hd : Set.PairwiseDisjoint ((Finset.univ.erase a) : Set (Fin m)) S2 := by
          intro b₁ _ b₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
        rw [← Finset.card_biUnion hd]
        calc _ ≤ (c.colorNeighbors v a).card := Finset.card_le_card fun x hx => by
              rcases Finset.mem_biUnion.mp hx with ⟨_, _, h⟩
              exact BalancedColoring.mem_colorNeighbors.mpr ⟨(Finset.mem_filter.mp h).2.1, (Finset.mem_filter.mp h).2.2.1⟩
          _ = t := c.card_colorNeighbors v a
      calc ∑ b ∈ Finset.univ.erase a, w a b
          ≤ ∑ b ∈ Finset.univ.erase a, ((S1 b).card + (S2 b).card) := Finset.sum_le_sum hpt
        _ = ∑ b ∈ Finset.univ.erase a, (S1 b).card + ∑ b ∈ Finset.univ.erase a, (S2 b).card := Finset.sum_add_distrib
        _ ≤ 2 * t := by omega
    have hTB_le := tutte_berge_weighted_le w hw_sym hw_deg S comps hdisj
      (fun a b hab haS hbS hw0 => hcov a b hab haS hbS ⟨hab, hw0⟩) htb
    have hsum_w : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w a b =
        2 * (Finset.univ.filter (fun x : Fin n => x ≠ u ∧ x ≠ v ∧
          c.color u x ≠ c.color v x ∧ c.color u x ≠ c.color u v ∧ c.color v x ≠ c.color u v)).card := by
      unfold w; simp_rw [Finset.card_filter]
      have hswap : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, ∑ x : Fin n,
          (if x ∈ AV ∧ a ∈ AC ∧ b ∈ AC ∧
            ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)) then 1 else 0) =
          ∑ x : Fin n, ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
            (if x ∈ AV ∧ a ∈ AC ∧ b ∈ AC ∧
              ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)) then 1 else 0) := by
        calc _ = ∑ a : Fin m, ∑ x : Fin n, ∑ b ∈ Finset.univ.erase a, _ :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap]
      have hfix : ∀ x : Fin n,
          ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
            (if x ∈ AV ∧ a ∈ AC ∧ b ∈ AC ∧
              ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)) then 1 else 0) =
          2 * (if x ≠ u ∧ x ≠ v ∧ c.color u x ≠ c.color v x ∧
            c.color u x ≠ c.color u v ∧ c.color v x ≠ c.color u v then 1 else 0) := by
        intro x
        by_cases hx : x ≠ u ∧ x ≠ v ∧ c.color u x ≠ c.color v x ∧
            c.color u x ≠ c.color u v ∧ c.color v x ≠ c.color u v
        · rcases hx with ⟨hxu, hxv, hne, h1c, h2c⟩
          have hxAV : x ∈ AV := Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩
          have h1AC : c.color u x ∈ AC := Finset.mem_erase.mpr ⟨h1c, Finset.mem_univ _⟩
          have h2AC : c.color v x ∈ AC := Finset.mem_erase.mpr ⟨h2c, Finset.mem_univ _⟩
          rw [if_pos ⟨hxu, hxv, hne, h1c, h2c⟩, mul_one]
          let c1 := c.color u x; let c2 := c.color v x
          have hsub : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
              (if x ∈ AV ∧ a ∈ AC ∧ b ∈ AC ∧ ((c1 = a ∧ c2 = b) ∨ (c1 = b ∧ c2 = a)) then 1 else 0) =
              ∑ a ∈ ({c1, c2} : Finset (Fin m)), ∑ b ∈ Finset.univ.erase a,
                (if x ∈ AV ∧ a ∈ AC ∧ b ∈ AC ∧ ((c1 = a ∧ c2 = b) ∨ (c1 = b ∧ c2 = a)) then 1 else 0) := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
            simp only [mem_insert, mem_singleton, not_or] at ha
            exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha.1, Ne.symm ha.2]
          rw [hsub, Finset.sum_pair hne]
          have ht1 : ∑ b ∈ Finset.univ.erase c1,
              (if x ∈ AV ∧ c1 ∈ AC ∧ b ∈ AC ∧ ((c1 = c1 ∧ c2 = b) ∨ (c1 = b ∧ c2 = c1)) then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single c2]
            · exact if_pos ⟨hxAV, h1AC, h2AC, Or.inl ⟨rfl, rfl⟩⟩
            · intro b hb hbc2; simp [Ne.symm hbc2, Ne.symm (Finset.mem_erase.mp hb).1]
            · intro h; exact (h (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c2⟩)).elim
          have ht2 : ∑ b ∈ Finset.univ.erase c2,
              (if x ∈ AV ∧ c2 ∈ AC ∧ b ∈ AC ∧ ((c1 = c2 ∧ c2 = b) ∨ (c1 = b ∧ c2 = c2)) then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single c1]
            · exact if_pos ⟨hxAV, h2AC, h1AC, Or.inr ⟨rfl, rfl⟩⟩
            · intro b hb hbc1; simp [Ne.symm hbc1, Ne.symm (Finset.mem_erase.mp hb).1]
            · intro h; exact (h (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c1⟩)).elim
          rw [ht1, ht2]
        · rw [if_neg hx, mul_zero]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => ?_
          have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
          have hf : ¬ (x ∈ AV ∧ a ∈ AC ∧ b ∈ AC ∧
              ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a))) := by
            rintro ⟨hxAV, haAC, hbAC, hor⟩
            have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hxAV).2).1
            have hxv : x ≠ v := (Finset.mem_erase.mp hxAV).1
            have ha' : a ≠ c.color u v := (Finset.mem_erase.mp haAC).1
            have hb' : b ≠ c.color u v := (Finset.mem_erase.mp hbAC).1
            rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hx ⟨hxu, hxv, by rw [h1, h2]; exact hab, h1 ▸ ha', h2 ▸ hb'⟩
            · exact hx ⟨hxu, hxv, by rw [h1, h2]; exact hab.symm, h1 ▸ hb', h2 ▸ ha'⟩
          simp [hf]
      exact (Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun x _ => hfix x).trans
        (Finset.mul_sum Finset.univ _ 2).symm
    have h6eq : 6 * (r - 1) * t = 2 * (3 * (r - 1) * t) := by ring
    omega
  -- Lower bound good non-loop cherries by subtracting at most 2*(t-1) per ordered pair (u, v)
  have hdrop : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
      (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)).card ≤
      (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧
        c.color u w ≠ c.color v w ∧ c.color u w ≠ c.color u v ∧ c.color v w ≠ c.color u v)).card +
      2 * (t - 1) := by
    intro u v hv
    have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
    let B1 := (c.colorNeighbors u (c.color u v)).erase v
    let B2 := (c.colorNeighbors v (c.color u v)).erase u
    have hB1 : B1.card = t - 1 := by
      rw [Finset.card_erase_of_mem (BalancedColoring.mem_colorNeighbors.mpr ⟨huv.symm, rfl⟩),
        c.card_colorNeighbors]
    have hB2 : B2.card = t - 1 := by
      rw [Finset.card_erase_of_mem (BalancedColoring.mem_colorNeighbors.mpr ⟨huv, c.symm v u⟩),
        c.card_colorNeighbors]
    have hsub : Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w) ⊆
        Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧
          c.color u w ≠ c.color v w ∧ c.color u w ≠ c.color u v ∧ c.color v w ≠ c.color u v) ∪
        (B1 ∪ B2) := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hwu, hwv, hne⟩
      by_cases h1 : c.color u w = c.color u v
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨hwv, BalancedColoring.mem_colorNeighbors.mpr ⟨hwu, h1⟩⟩))
      · by_cases h2 : c.color v w = c.color u v
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨hwu, BalancedColoring.mem_colorNeighbors.mpr ⟨hwv, h2⟩⟩))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu, hwv, hne, h1, h2⟩)
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le
      (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧
        c.color u w ≠ c.color v w ∧ c.color u w ≠ c.color u v ∧ c.color v w ≠ c.color u v)) (B1 ∪ B2)
    have hc3 := Finset.card_union_le B1 B2
    omega
  have hsum_le : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
      (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)).card ≤
      n * (n - 1) * (3 * (r - 1) * t + 2 * (t - 1)) := by
    calc _ ≤ ∑ u : Fin n, ∑ _v ∈ Finset.univ.erase u, (3 * (r - 1) * t + 2 * (t - 1)) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv =>
            le_trans (hdrop u v hv) (Nat.add_le_add_right (hpair_ub u v hv) _)
      _ = n * (n - 1) * (3 * (r - 1) * t + 2 * (t - 1)) := by
          simp [Finset.sum_const, Finset.card_erase_of_mem, mul_assoc]
  rw [sum_nonloop_cherries_eq c hn] at hsum_le
  have hnn_pos : 0 < n * (n - 1) := by
    have hm3 : 3 ≤ m := by omega
    have hn4 : 4 ≤ n := by rw [hn]; nlinarith
    exact Nat.mul_pos (by omega) (by omega)
  have hcancel : (m - 1) * t ≤ 3 * (r - 1) * t + 2 * (t - 1) := by
    have h1 : n * (n - 1) * ((m - 1) * t) ≤ n * (n - 1) * (3 * (r - 1) * t + 2 * (t - 1)) := by
      calc _ = n * (n - 1) * (m - 1) * t := by ring
        _ ≤ _ := hsum_le
    exact Nat.le_of_mul_le_mul_left h1 hnn_pos
  have hmt_lb : (3 * r - 1) * t ≤ (m - 1) * t := Nat.mul_le_mul_right t (by omega)
  have hgt : 3 * (r - 1) * t + 2 * (t - 1) < (3 * r - 1) * t := by
    zify [hr, ht, (show 1 ≤ 3 * r by omega)]; nlinarith
  omega

private lemma card_edgeFinset_disjointK2q_le (s q : ℕ) :
    (graphDisjointK2q s q).edgeFinset.card ≤ 2 * q * s := by
  classical
  let Sdir : Finset (Fin (s * (2 + q)) × Fin (s * (2 + q))) :=
    (Finset.univ : Finset (Fin s × Fin 2 × Fin q)).image (fun z =>
      (⟨z.1.val * (2 + q) + z.2.1.val, by
          have h1 : z.1.val + 1 ≤ s := z.1.isLt
          have h2 : z.2.1.val < 2 + q := by have := z.2.1.isLt; omega
          have hm : (z.1.val + 1) * (2 + q) ≤ s * (2 + q) := Nat.mul_le_mul_right _ h1
          have he : (z.1.val + 1) * (2 + q) = z.1.val * (2 + q) + (2 + q) := by
            rw [Nat.add_mul, one_mul]
          omega⟩,
       ⟨z.1.val * (2 + q) + (2 + z.2.2.val), by
          have h1 : z.1.val + 1 ≤ s := z.1.isLt
          have h2 : 2 + z.2.2.val < 2 + q := by have := z.2.2.isLt; omega
          have hm : (z.1.val + 1) * (2 + q) ≤ s * (2 + q) := Nat.mul_le_mul_right _ h1
          have he : (z.1.val + 1) * (2 + q) = z.1.val * (2 + q) + (2 + q) := by
            rw [Nat.add_mul, one_mul]
          omega⟩))
  have hsub : (graphDisjointK2q s q).edgeFinset ⊆ Sdir.image (fun p => s(p.1, p.2)) := by
    intro e he
    have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
    have hadj : (graphDisjointK2q s q).Adj e.out.1 e.out.2 :=
      SimpleGraph.mem_edgeFinset.mp (ho.symm ▸ he)
    rcases hadj with ⟨hdiv, hlr⟩
    have hk_lt : e.out.1.val / (2 + q) < s :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq e.out.1.isLt (mul_comm s (2 + q)))
    have hd1 : e.out.1.val / (2 + q) * (2 + q) + e.out.1.val % (2 + q) = e.out.1.val := by
      rw [mul_comm]; exact Nat.div_add_mod e.out.1.val (2 + q)
    have hd2 : e.out.2.val / (2 + q) * (2 + q) + e.out.2.val % (2 + q) = e.out.2.val := by
      rw [mul_comm]; exact Nat.div_add_mod e.out.2.val (2 + q)
    have hm1 := Nat.mod_lt e.out.1.val (by omega : 0 < 2 + q)
    have hm2 := Nat.mod_lt e.out.2.val (by omega : 0 < 2 + q)
    rcases hlr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Finset.mem_image.mpr ⟨(e.out.1, e.out.2),
        Finset.mem_image.mpr ⟨(⟨e.out.1.val / (2 + q), hk_lt⟩,
          ⟨e.out.1.val % (2 + q), h1⟩, ⟨e.out.2.val % (2 + q) - 2, by omega⟩),
          Finset.mem_univ _, Prod.ext
            (Fin.ext hd1)
            (Fin.ext (by
              show e.out.1.val / (2 + q) * (2 + q) + (2 + (e.out.2.val % (2 + q) - 2)) = e.out.2.val
              rw [hdiv, Nat.add_sub_cancel' h2]; exact hd2))⟩, ho⟩
    · refine Finset.mem_image.mpr ⟨(e.out.2, e.out.1),
        Finset.mem_image.mpr ⟨(⟨e.out.1.val / (2 + q), hk_lt⟩,
          ⟨e.out.2.val % (2 + q), h2⟩, ⟨e.out.1.val % (2 + q) - 2, by omega⟩),
          Finset.mem_univ _, Prod.ext
            (Fin.ext (by
              show e.out.1.val / (2 + q) * (2 + q) + e.out.2.val % (2 + q) = e.out.2.val
              rw [hdiv]; exact hd2))
            (Fin.ext (by
              show e.out.1.val / (2 + q) * (2 + q) + (2 + (e.out.1.val % (2 + q) - 2)) = e.out.1.val
              rw [Nat.add_sub_cancel' h1]; exact hd1))⟩,
          by rw [Sym2.eq_swap, ho]⟩
  calc (graphDisjointK2q s q).edgeFinset.card
      ≤ (Sdir.image (fun p => s(p.1, p.2))).card := Finset.card_le_card hsub
    _ ≤ Sdir.card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin s × Fin 2 × Fin q)).card := Finset.card_image_le
    _ = 2 * q * s := by simp; ring

/-- **Hypothesis-Free Sparse-`C_0` Theorem for `r K_{2,q}`**:
Removes ALL Tutte–Berge assumptions! Whenever `3*(q-1)*n*m < (n - 3*(q+2)*(r-1)) * m0 * (m0 - 1)`
with `m0 = m - 2*q*(r-1)`, every balanced `m`-coloring of `K_{mt+1}` contains a rainbow `r K_{2,q}`. -/
theorem hasRainbow_rK2q_sparse {n m t r q : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (hr : 1 ≤ r) (hq : 2 ≤ q)
    (hm_ge : 2 * q * (r - 1) ≤ m)
    (hn_ge : 3 * (q + 2) * (r - 1) ≤ n)
    (hineq : 3 * (q - 1) * n * m <
      (n - 3 * (q + 2) * (r - 1)) * (m - 2 * q * (r - 1)) * (m - 2 * q * (r - 1) - 1)) :
    HasRainbow c (graphDisjointK2q r q) := by
  classical
  -- Step: given s < r copies (W of size (q+2)*s, usedC of size 2*q*s), find one more disjoint copy in (V\W, univ\usedC)
  have hstep : ∀ (W : Finset (Fin n)) (usedC : Finset (Fin m)) (s : ℕ),
      s < r → W.card ≤ (q + 2) * s → usedC.card ≤ 2 * q * s →
      ∃ (u v : Fin n) (xs : Fin q ↪ Fin n),
        u ∉ W ∧ v ∉ W ∧ u ≠ v ∧
        (∀ i : Fin q, xs i ∉ W ∧ xs i ≠ u ∧ xs i ≠ v) ∧
        (∀ i : Fin q, c.color u (xs i) ∉ usedC ∧ c.color v (xs i) ∉ usedC) ∧
        (∀ i : Fin q, c.color u (xs i) ≠ c.color v (xs i)) ∧
        (∀ i j : Fin q, i ≠ j →
          c.color u (xs i) ≠ c.color u (xs j) ∧
          c.color u (xs i) ≠ c.color v (xs j) ∧
          c.color v (xs i) ≠ c.color v (xs j)) := by
    intro W usedC s hsr hW hUC
    let C0 : Finset (Fin m) := Finset.univ \ usedC
    set m0 := C0.card
    have hm0_ge : m - 2 * q * (r - 1) ≤ m0 := by
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ usedC)
      rw [Finset.card_univ, Fintype.card_fin] at hsd
      have : 2 * q * s ≤ 2 * q * (r - 1) := Nat.mul_le_mul_left (2 * q) (by omega)
      change m0 + usedC.card = m at hsd
      omega
    have hns_le : 3 * (q + 2) * s ≤ n := le_trans (Nat.mul_le_mul_left _ (by omega)) hn_ge
    have hineq_s : 3 * (q - 1) * n * m < (n - 3 * (q + 2) * s) * m0 * (m0 - 1) := by
      refine lt_of_lt_of_le hineq ?_
      have h1 : n - 3 * (q + 2) * (r - 1) ≤ n - 3 * (q + 2) * s := by
        have := Nat.mul_le_mul_left (3 * (q + 2)) (by omega : s ≤ r - 1); omega
      have h3 : m - 2 * q * (r - 1) - 1 ≤ m0 - 1 := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul h1 hm0_ge) h3
    by_contra hnone
    -- Every pair u ≠ v in VW has no matching of size ≥ q in H_{u,v} restricted to (V\W, C0)
    let VW := Finset.univ \ W
    let w (u v : Fin n) (a b : Fin m) : ℕ :=
      (Finset.univ.filter (fun x : Fin n =>
        x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
        ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)) ∧
        a ∈ C0 ∧ b ∈ C0)).card
    have hUB : ∑ u ∈ VW, ∑ v ∈ VW.erase u, ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w u v a b ≤
        6 * (q - 1) * n * m * t ^ 2 := by
      have hpair_ub : ∀ u ∈ VW, ∀ v ∈ VW.erase u,
          ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w u v a b ≤ 6 * (q - 1) * t := by
        intro u hu v hv
        have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
        have huW : u ∉ W := (Finset.mem_sdiff.mp hu).2
        have hvW : v ∉ W := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).2
        let AV := (VW.erase u).erase v
        let H : SimpleGraph (Fin m) := {
          Adj := fun a b => a ≠ b ∧ w u v a b ≠ 0
          symm := ⟨fun a b ⟨hne, hw⟩ => ⟨hne.symm, by
            have : w u v a b = w u v b a := by
              unfold w; congr 1; ext x; simp only [mem_filter, mem_univ, true_and]; tauto
            rwa [← this]⟩⟩
          loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
        }
        have hH_iff : ∀ a b : Fin m, H.Adj a b ↔
            a ≠ b ∧ a ∈ C0 ∧ b ∈ C0 ∧
            ∃ x ∈ AV, (c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a) := by
          intro a b; simp only [H, w, ne_eq, Finset.card_eq_zero,
            ← Finset.nonempty_iff_ne_empty, Finset.Nonempty, mem_filter, mem_univ, true_and, AV,
            VW, mem_erase, mem_sdiff]
          constructor
          · rintro ⟨hne, x, hxW, hxu, hxv, hor, ha, hb⟩; exact ⟨hne, ha, hb, x, ⟨hxv, hxu, hxW⟩, hor⟩
          · rintro ⟨hne, ha, hb, x, ⟨hxv, hxu, hxW⟩, hor⟩; exact ⟨hne, x, hxW, hxu, hxv, hor, ha, hb⟩
        have hno_m : ∀ M : H.Subgraph, M.IsMatching → M.verts.ncard ≤ 2 * (q - 1) := by
          intro M hM
          by_contra hbig
          have h2q : 2 * (q - 1) < M.verts.ncard := Nat.lt_of_not_ge hbig
          rcases matching_to_rainbow_K2r c huv AV
              ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl,
               fun h => (Finset.mem_erase.mp h).1 rfl⟩
              C0 H hH_iff M hM h2q with ⟨xs, hxsAV, hxsC0, hne_i, hdisj_ij⟩
          exact hnone ⟨u, v, xs, huW, hvW, huv,
            fun i => ⟨(Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (hxsAV i)).2).2).2,
                      (Finset.mem_erase.mp (Finset.mem_erase.mp (hxsAV i)).2).1,
                      (Finset.mem_erase.mp (hxsAV i)).1⟩,
            fun i => ⟨(Finset.mem_sdiff.mp (hxsC0 i).1).2, (Finset.mem_sdiff.mp (hxsC0 i).2).2⟩,
            hne_i, hdisj_ij⟩
        rcases tutte_berge_of_no_large_matching H hno_m with ⟨S, comps, hdisj, hcov, htb⟩
        have hw_sym : ∀ a b, w u v a b = w u v b a := fun a b => by
          unfold w; congr 1; ext x; simp only [mem_filter, mem_univ, true_and]; tauto
        have hw_deg : ∀ a, ∑ b ∈ Finset.univ.erase a, w u v a b ≤ 2 * t := by
          intro a
          let S1 (b : Fin m) := Finset.univ.filter (fun x : Fin n => x ≠ u ∧ c.color u x = a ∧ c.color v x = b)
          let S2 (b : Fin m) := Finset.univ.filter (fun x : Fin n => x ≠ v ∧ c.color v x = a ∧ c.color u x = b)
          have hpt : ∀ b ∈ Finset.univ.erase a, w u v a b ≤ (S1 b).card + (S2 b).card := fun b _ => by
            refine le_trans (Finset.card_le_card fun x hx => ?_) (Finset.card_union_le _ _)
            rcases (Finset.mem_filter.mp hx).2 with ⟨_, hxu, hxv, hor, _, _⟩
            rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxu, h1, h2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv, h2, h1⟩)
          have hs1 : ∑ b ∈ Finset.univ.erase a, (S1 b).card ≤ t := by
            have hd : Set.PairwiseDisjoint ((Finset.univ.erase a) : Set (Fin m)) S1 := by
              intro b₁ _ b₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
            rw [← Finset.card_biUnion hd]
            calc _ ≤ (c.colorNeighbors u a).card := Finset.card_le_card fun x hx => by
                  rcases Finset.mem_biUnion.mp hx with ⟨_, _, h⟩
                  exact BalancedColoring.mem_colorNeighbors.mpr ⟨(Finset.mem_filter.mp h).2.1, (Finset.mem_filter.mp h).2.2.1⟩
              _ = t := c.card_colorNeighbors u a
          have hs2 : ∑ b ∈ Finset.univ.erase a, (S2 b).card ≤ t := by
            have hd : Set.PairwiseDisjoint ((Finset.univ.erase a) : Set (Fin m)) S2 := by
              intro b₁ _ b₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
            rw [← Finset.card_biUnion hd]
            calc _ ≤ (c.colorNeighbors v a).card := Finset.card_le_card fun x hx => by
                  rcases Finset.mem_biUnion.mp hx with ⟨_, _, h⟩
                  exact BalancedColoring.mem_colorNeighbors.mpr ⟨(Finset.mem_filter.mp h).2.1, (Finset.mem_filter.mp h).2.2.1⟩
              _ = t := c.card_colorNeighbors v a
          calc ∑ b ∈ Finset.univ.erase a, w u v a b
              ≤ ∑ b ∈ Finset.univ.erase a, ((S1 b).card + (S2 b).card) := Finset.sum_le_sum hpt
            _ = ∑ b ∈ Finset.univ.erase a, (S1 b).card + ∑ b ∈ Finset.univ.erase a, (S2 b).card := Finset.sum_add_distrib
            _ ≤ 2 * t := by omega
        exact tutte_berge_weighted_le (w u v) hw_sym hw_deg S comps hdisj
          (fun a b hab haS hbS hw0 => hcov a b hab haS hbS ⟨hab, hw0⟩) htb
      have hcard_pairs : (∑ u ∈ VW, (VW.erase u).card) ≤ n * (n - 1) := by
        calc _ ≤ ∑ u ∈ VW, (Finset.univ.erase u).card :=
              Finset.sum_le_sum fun u _ => Finset.card_le_card (Finset.erase_subset_erase u (Finset.subset_univ VW))
          _ ≤ ∑ u ∈ (Finset.univ : Finset (Fin n)), (Finset.univ.erase u).card :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ VW)
          _ = n * (n - 1) := by simp [Finset.card_erase_of_mem]
      calc _ ≤ ∑ u ∈ VW, ∑ _v ∈ VW.erase u, (6 * (q - 1) * t) :=
            Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpair_ub u hu v hv
        _ = (∑ u ∈ VW, (VW.erase u).card) * (6 * (q - 1) * t) := by
            simp_rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_mul]
        _ ≤ (n * (n - 1)) * (6 * (q - 1) * t) := Nat.mul_le_mul_right _ hcard_pairs
        _ = 6 * (q - 1) * n * m * t ^ 2 := by
            have hn1 : n - 1 = m * t := by rw [hn]; exact Nat.add_sub_cancel _ _
            rw [hn1]; ring
    -- Lower bound via ordered bichromatic C0-cherries avoiding W
    let AllT : Finset (Fin n × Fin n × Fin n) := Finset.univ.filter (fun p =>
      p.2.1 ≠ p.1 ∧ p.2.2 ≠ p.1 ∧ p.2.1 ≠ p.2.2 ∧
      c.color p.1 p.2.1 ∈ C0 ∧ c.color p.1 p.2.2 ∈ C0 ∧
      c.color p.1 p.2.1 ≠ c.color p.1 p.2.2)
    let GoodT : Finset (Fin n × Fin n × Fin n) :=
      AllT.filter (fun p => p.1 ∉ W ∧ p.2.1 ∉ W ∧ p.2.2 ∉ W)
    have hGood_sum : 2 * GoodT.card ≤
        ∑ u ∈ VW, ∑ v ∈ VW.erase u, ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w u v a b := by
      have hpair_eq : ∀ u ∈ VW, ∀ v ∈ VW.erase u,
          ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w u v a b =
          2 * (Finset.univ.filter (fun x : Fin n =>
            x ∉ W ∧ x ≠ u ∧ x ≠ v ∧ c.color u x ∈ C0 ∧ c.color v x ∈ C0 ∧
            c.color u x ≠ c.color v x)).card := by
        intro u _ v _
        unfold w; simp_rw [Finset.card_filter]
        have hswap : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, ∑ x : Fin n,
            (if x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
              ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)) ∧
              a ∈ C0 ∧ b ∈ C0 then 1 else 0) =
            ∑ x : Fin n, ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
              (if x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
                ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)) ∧
                a ∈ C0 ∧ b ∈ C0 then 1 else 0) := by
          calc _ = ∑ a : Fin m, ∑ x : Fin n, ∑ b ∈ Finset.univ.erase a, _ :=
                Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        rw [hswap]
        have hfix : ∀ x : Fin n,
            ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
              (if x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
                ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)) ∧
                a ∈ C0 ∧ b ∈ C0 then 1 else 0) =
            2 * (if x ∉ W ∧ x ≠ u ∧ x ≠ v ∧ c.color u x ∈ C0 ∧ c.color v x ∈ C0 ∧
                c.color u x ≠ c.color v x then 1 else 0) := by
          intro x
          by_cases hx : x ∉ W ∧ x ≠ u ∧ x ≠ v ∧ c.color u x ∈ C0 ∧ c.color v x ∈ C0 ∧
              c.color u x ≠ c.color v x
          · rcases hx with ⟨hxW, hxu, hxv, hc1, hc2, hne⟩
            rw [if_pos ⟨hxW, hxu, hxv, hc1, hc2, hne⟩, mul_one]
            let c1 := c.color u x; let c2 := c.color v x
            have hsub : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
                (if x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
                  ((c1 = a ∧ c2 = b) ∨ (c1 = b ∧ c2 = a)) ∧ a ∈ C0 ∧ b ∈ C0 then 1 else 0) =
                ∑ a ∈ ({c1, c2} : Finset (Fin m)), ∑ b ∈ Finset.univ.erase a,
                  (if x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
                    ((c1 = a ∧ c2 = b) ∨ (c1 = b ∧ c2 = a)) ∧ a ∈ C0 ∧ b ∈ C0 then 1 else 0) := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
              simp only [mem_insert, mem_singleton, not_or] at ha
              exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha.1, Ne.symm ha.2]
            rw [hsub, Finset.sum_pair hne]
            have ht1 : ∑ b ∈ Finset.univ.erase c1,
                (if x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
                  ((c1 = c1 ∧ c2 = b) ∨ (c1 = b ∧ c2 = c1)) ∧ c1 ∈ C0 ∧ b ∈ C0 then 1 else 0) = 1 := by
              rw [Finset.sum_eq_single c2]
              · exact if_pos ⟨hxW, hxu, hxv, Or.inl ⟨rfl, rfl⟩, hc1, hc2⟩
              · intro b hb hbc2; simp [Ne.symm hbc2, Ne.symm (Finset.mem_erase.mp hb).1]
              · intro h; exact (h (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c2⟩)).elim
            have ht2 : ∑ b ∈ Finset.univ.erase c2,
                (if x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
                  ((c1 = c2 ∧ c2 = b) ∨ (c1 = b ∧ c2 = c2)) ∧ c2 ∈ C0 ∧ b ∈ C0 then 1 else 0) = 1 := by
              rw [Finset.sum_eq_single c1]
              · exact if_pos ⟨hxW, hxu, hxv, Or.inr ⟨rfl, rfl⟩, hc2, hc1⟩
              · intro b hb hbc1; simp [Ne.symm hbc1, Ne.symm (Finset.mem_erase.mp hb).1]
              · intro h; exact (h (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c1⟩)).elim
            rw [ht1, ht2]
          · rw [if_neg hx, mul_zero]
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => ?_
            have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
            have hf : ¬ (x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
                ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)) ∧
                a ∈ C0 ∧ b ∈ C0) := by
              rintro ⟨hxW, hxu, hxv, hor, ha0, hb0⟩
              rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hx ⟨hxW, hxu, hxv, ha0, hb0, hab⟩
              · exact hx ⟨hxW, hxu, hxv, hb0, ha0, hab.symm⟩
            simp [hf]
        exact (Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun x _ => hfix x).trans
          (Finset.mul_sum Finset.univ _ 2).symm
      have hsum_eq : ∑ u ∈ VW, ∑ v ∈ VW.erase u, ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w u v a b =
          2 * ∑ u ∈ VW, ∑ v ∈ VW.erase u,
            (Finset.univ.filter (fun x : Fin n =>
              x ∉ W ∧ x ≠ u ∧ x ≠ v ∧ c.color u x ∈ C0 ∧ c.color v x ∈ C0 ∧
              c.color u x ≠ c.color v x)).card := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hpair_eq u hu v hv
      rw [hsum_eq]; refine Nat.mul_le_mul_left 2 (le_of_eq ?_)
      let S_uv (u v : Fin n) := (Finset.univ.filter (fun x : Fin n =>
        x ∉ W ∧ x ≠ u ∧ x ≠ v ∧ c.color u x ∈ C0 ∧ c.color v x ∈ C0 ∧
        c.color u x ≠ c.color v x)).image (fun x => (x, u, v))
      have hun : GoodT = VW.biUnion (fun u => (VW.erase u).biUnion (fun v => S_uv u v)) := by
        ext ⟨x, u, v⟩
        simp only [GoodT, AllT, S_uv, VW, mem_filter, mem_univ, true_and, mem_biUnion,
          mem_sdiff, mem_erase, mem_image, Prod.mk.injEq, c.symm x u, c.symm x v]
        constructor
        · rintro ⟨⟨hux, hvx, huv, h1, h2, hne⟩, hxW, huW, hvW⟩
          exact ⟨u, huW, v, ⟨huv.symm, hvW⟩, x, ⟨hxW, hux.symm, hvx.symm, h1, h2, hne⟩, rfl, rfl, rfl⟩
        · rintro ⟨u', huW, v', ⟨hvu, hvW⟩, x', ⟨hxW, hxu, hxv, h1, h2, hne⟩, rfl, rfl, rfl⟩
          exact ⟨⟨hxu.symm, hxv.symm, hvu.symm, h1, h2, hne⟩, hxW, huW, hvW⟩
      rw [hun, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_biUnion]
        · exact Finset.sum_congr rfl fun v _ =>
            Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
        · intro v₁ _ v₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, e1⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, e2⟩
          exact hne ((Prod.mk.inj (Prod.mk.inj (e1.trans e2.symm)).2).2)
      · intro u₁ _ u₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hp1⟩
        rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hp2⟩
        rcases Finset.mem_image.mp hp1 with ⟨_, _, e1⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, e2⟩
        exact hne ((Prod.mk.inj (Prod.mk.inj (e1.trans e2.symm)).2).1)
    have hslice_x : ∀ x : Fin n, (AllT.filter (fun p => p.1 = x)).card = m0 * (m0 - 1) * t ^ 2 := by
      intro x
      let img := C0.biUnion (fun a => (C0.erase a).biUnion (fun b =>
        (c.colorNeighbors x a ×ˢ c.colorNeighbors x b).image (fun q => (x, q.1, q.2))))
      have heq : AllT.filter (fun p => p.1 = x) = img := by
        ext ⟨x', u, v⟩
        simp only [AllT, img, mem_filter, mem_univ, true_and, mem_biUnion, mem_erase,
          mem_image, Finset.mem_product, BalancedColoring.mem_colorNeighbors, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hux, hvx, _, h1, h2, hne⟩, hx_eq⟩
          subst x'
          exact ⟨c.color x u, h1, c.color x v, ⟨hne.symm, h2⟩, (u, v), ⟨⟨hux, rfl⟩, ⟨hvx, rfl⟩⟩, rfl, rfl, rfl⟩
        · rintro ⟨a, ha0, b, ⟨hba, hb0⟩, ⟨u', v'⟩, ⟨⟨hu', hcu⟩, ⟨hv', hcv⟩⟩, rfl, rfl, rfl⟩
          exact ⟨⟨hu', hv', fun h => hba (by rw [← hcv, ← h, hcu]), hcu ▸ ha0, hcv ▸ hb0,
            by rw [hcu, hcv]; exact hba.symm⟩, rfl⟩
      rw [heq, Finset.card_biUnion]
      · have hterm : ∀ a ∈ C0,
            ((C0.erase a).biUnion (fun b =>
              (c.colorNeighbors x a ×ˢ c.colorNeighbors x b).image (fun q => (x, q.1, q.2)))).card =
            (m0 - 1) * t ^ 2 := by
          intro a ha0
          rw [Finset.card_biUnion]
          · have : ∀ b ∈ C0.erase a,
                ((c.colorNeighbors x a ×ˢ c.colorNeighbors x b).image (fun q => (x, q.1, q.2))).card = t ^ 2 := fun b _ => by
              rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
                Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors]; ring
            rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem ha0]
          · intro b₁ _ b₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
            rcases Finset.mem_image.mp h1 with ⟨⟨u1, v1⟩, hq1, e1⟩
            rcases Finset.mem_image.mp h2 with ⟨⟨u2, v2⟩, hq2, e2⟩
            have hv_eq : v1 = v2 := (Prod.mk.inj (Prod.mk.inj (e1.trans e2.symm)).2).2
            exact hne ((BalancedColoring.mem_colorNeighbors.mp (Finset.mem_product.mp hq1).2).2.symm.trans
              (hv_eq ▸ (BalancedColoring.mem_colorNeighbors.mp (Finset.mem_product.mp hq2).2).2))
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]; ring
      · intro a₁ _ a₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hp1⟩
        rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hp2⟩
        rcases Finset.mem_image.mp hp1 with ⟨⟨u1, v1⟩, hq1, e1⟩
        rcases Finset.mem_image.mp hp2 with ⟨⟨u2, v2⟩, hq2, e2⟩
        have hu_eq : u1 = u2 := (Prod.mk.inj (Prod.mk.inj (e1.trans e2.symm)).2).1
        exact hne ((BalancedColoring.mem_colorNeighbors.mp (Finset.mem_product.mp hq1).1).2.symm.trans
          (hu_eq ▸ (BalancedColoring.mem_colorNeighbors.mp (Finset.mem_product.mp hq2).1).2))
    have hslice_u : ∀ u : Fin n, (AllT.filter (fun p => p.2.1 = u)).card = m0 * (m0 - 1) * t ^ 2 := by
      intro u
      let img := C0.biUnion (fun a => (C0.erase a).biUnion (fun b =>
        (c.colorNeighbors u a).biUnion (fun x =>
          (c.colorNeighbors x b).image (fun v => (x, u, v)))))
      have heq : AllT.filter (fun p => p.2.1 = u) = img := by
        ext ⟨x, u', v⟩
        simp only [AllT, img, mem_filter, mem_univ, true_and, mem_biUnion, mem_erase,
          mem_image, BalancedColoring.mem_colorNeighbors, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hux, hvx, _, h1, h2, hne⟩, hu_eq⟩
          subst u'
          exact ⟨c.color x u, h1, c.color x v, ⟨hne.symm, h2⟩, x, ⟨hux.symm, c.symm u x⟩,
            v, ⟨hvx, rfl⟩, rfl, rfl, rfl⟩
        · rintro ⟨a, ha0, b, ⟨hba, hb0⟩, x', ⟨hx', hcx⟩, v', ⟨hv', hcv⟩, rfl, rfl, rfl⟩
          have hcx' : c.color x' u = a := (c.symm x' u).trans hcx
          have huv : u ≠ v' := by intro h; subst v'; rw [c.symm x' u] at hcv; exact hba (hcv.symm.trans hcx)
          exact ⟨⟨hx'.symm, hv', huv, hcx' ▸ ha0, hcv ▸ hb0, by rw [hcx', hcv]; exact hba.symm⟩, rfl⟩
      rw [heq, Finset.card_biUnion]
      · have hterm : ∀ a ∈ C0,
            ((C0.erase a).biUnion (fun b =>
              (c.colorNeighbors u a).biUnion (fun x =>
                (c.colorNeighbors x b).image (fun v => (x, u, v))))).card = (m0 - 1) * t ^ 2 := by
          intro a ha0
          rw [Finset.card_biUnion]
          · have htb : ∀ b ∈ C0.erase a,
                ((c.colorNeighbors u a).biUnion (fun x =>
                  (c.colorNeighbors x b).image (fun v => (x, u, v)))).card = t ^ 2 := by
              intro b _
              rw [Finset.card_biUnion]
              · have : ∀ x ∈ c.colorNeighbors u a,
                    ((c.colorNeighbors x b).image (fun v => (x, u, v))).card = t := fun x _ => by
                  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2),
                    c.card_colorNeighbors]
                rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, c.card_colorNeighbors]; ring
              · intro x₁ _ x₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
                rcases Finset.mem_image.mp h1 with ⟨_, _, e1⟩
                rcases Finset.mem_image.mp h2 with ⟨_, _, e2⟩
                exact hne (Prod.mk.inj (e1.trans e2.symm)).1
            rw [Finset.sum_congr rfl htb, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem ha0]
          · intro b₁ _ b₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
            rcases Finset.mem_biUnion.mp h1 with ⟨x1, _, hp1⟩
            rcases Finset.mem_biUnion.mp h2 with ⟨x2, _, hp2⟩
            rcases Finset.mem_image.mp hp1 with ⟨v1, hv1, e1⟩
            rcases Finset.mem_image.mp hp2 with ⟨v2, hv2, e2⟩
            have hx_eq : x1 = x2 := (Prod.mk.inj (e1.trans e2.symm)).1
            have hv_eq : v1 = v2 := (Prod.mk.inj (Prod.mk.inj (e1.trans e2.symm)).2).2
            subst hx_eq; subst hv_eq
            exact hne ((BalancedColoring.mem_colorNeighbors.mp hv1).2.symm.trans
              (BalancedColoring.mem_colorNeighbors.mp hv2).2)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]; ring
      · intro a₁ _ a₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hp1⟩
        rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hp2⟩
        rcases Finset.mem_biUnion.mp hp1 with ⟨x1, hx1, hpp1⟩
        rcases Finset.mem_biUnion.mp hp2 with ⟨x2, hx2, hpp2⟩
        rcases Finset.mem_image.mp hpp1 with ⟨_, _, e1⟩
        rcases Finset.mem_image.mp hpp2 with ⟨_, _, e2⟩
        have hx_eq : x1 = x2 := (Prod.mk.inj (e1.trans e2.symm)).1
        subst hx_eq
        exact hne ((BalancedColoring.mem_colorNeighbors.mp hx1).2.symm.trans
          (BalancedColoring.mem_colorNeighbors.mp hx2).2)
    have hAll_card : AllT.card = n * (m0 * (m0 - 1) * t ^ 2) := by
      have hun : AllT = Finset.univ.biUnion (fun x => AllT.filter (fun p => p.1 = x)) := by
        ext p; simp [mem_biUnion]
      rw [hun, Finset.card_biUnion]
      · simp [hslice_x]
      · intro x₁ _ x₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hBadX : (AllT.filter (fun p => p.1 ∈ W)).card = W.card * (m0 * (m0 - 1) * t ^ 2) := by
      have hun : AllT.filter (fun p => p.1 ∈ W) = W.biUnion (fun x => AllT.filter (fun p => p.1 = x)) := by
        ext p; simp only [mem_filter, mem_biUnion]
        exact ⟨fun ⟨hp, hx⟩ => ⟨p.1, hx, hp, rfl⟩, fun ⟨_, hx, hp, h⟩ => ⟨hp, h ▸ hx⟩⟩
      rw [hun, Finset.card_biUnion]
      · simp [hslice_x]
      · intro x₁ _ x₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hBadU : (AllT.filter (fun p => p.2.1 ∈ W)).card = W.card * (m0 * (m0 - 1) * t ^ 2) := by
      have hun : AllT.filter (fun p => p.2.1 ∈ W) = W.biUnion (fun u => AllT.filter (fun p => p.2.1 = u)) := by
        ext p; simp only [mem_filter, mem_biUnion]
        exact ⟨fun ⟨hp, hu⟩ => ⟨p.2.1, hu, hp, rfl⟩, fun ⟨_, hu, hp, h⟩ => ⟨hp, h ▸ hu⟩⟩
      rw [hun, Finset.card_biUnion]
      · simp [hslice_u]
      · intro u₁ _ u₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hBadV : (AllT.filter (fun p => p.2.2 ∈ W)).card = W.card * (m0 * (m0 - 1) * t ^ 2) := by
      have hbij : (AllT.filter (fun p => p.2.2 ∈ W)).card = (AllT.filter (fun p => p.2.1 ∈ W)).card :=
        Finset.card_bij (fun p _ => (p.1, p.2.2, p.2.1))
          (fun ⟨_, _, _⟩ hp => by
            rcases Finset.mem_filter.mp hp with ⟨ha, hvW⟩
            rcases (Finset.mem_filter.mp ha).2 with ⟨hux, hvx, huv, h1, h2, hne⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hvx, hux, huv.symm, h2, h1, hne.symm⟩, hvW⟩)
          (fun _ _ _ _ h => by
            rcases Prod.mk.inj h with ⟨h1, h2⟩
            rcases Prod.mk.inj h2 with ⟨h21, h22⟩
            exact Prod.ext h1 (Prod.ext h22 h21))
          (fun ⟨x, u, v⟩ hp => by
            rcases Finset.mem_filter.mp hp with ⟨ha, huW⟩
            rcases (Finset.mem_filter.mp ha).2 with ⟨hux, hvx, huv, h1, h2, hne⟩
            exact ⟨(x, v, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hvx, hux, huv.symm, h2, h1, hne.symm⟩, huW⟩, rfl⟩)
      rw [hbij, hBadU]
    have hGood_lb : (n - 3 * (q + 2) * s) * m0 * (m0 - 1) * t ^ 2 ≤ GoodT.card := by
      have hsub : AllT \ GoodT ⊆
          AllT.filter (fun p => p.1 ∈ W) ∪ AllT.filter (fun p => p.2.1 ∈ W) ∪
          AllT.filter (fun p => p.2.2 ∈ W) := by
        intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hA, hG⟩
        by_cases h1 : p.1 ∈ W
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, h1⟩))
        · by_cases h2 : p.2.1 ∈ W
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, by
              by_contra h3; exact hG (Finset.mem_filter.mpr ⟨hA, h1, h2, h3⟩)⟩)
      have h1 := Finset.card_union_le (AllT.filter (fun p => p.1 ∈ W) ∪ AllT.filter (fun p => p.2.1 ∈ W))
        (AllT.filter (fun p => p.2.2 ∈ W))
      have h2 := Finset.card_union_le (AllT.filter (fun p => p.1 ∈ W)) (AllT.filter (fun p => p.2.1 ∈ W))
      have hbad_le := le_trans (Finset.card_le_card hsub) (le_trans h1 (Nat.add_le_add_right h2 _))
      rw [hBadX, hBadU, hBadV] at hbad_le
      have hsd : (AllT \ GoodT).card + GoodT.card = n * (m0 * (m0 - 1) * t ^ 2) := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ AllT : GoodT ⊆ AllT)
        rwa [hAll_card] at this
      have h3W : 3 * W.card ≤ 3 * (q + 2) * s := by
        calc 3 * W.card ≤ 3 * ((q + 2) * s) := Nat.mul_le_mul_left 3 hW
          _ = 3 * (q + 2) * s := by ring
      have hmul := Nat.mul_le_mul_right (m0 * (m0 - 1) * t ^ 2) h3W
      have hsum3 : W.card * (m0 * (m0 - 1) * t ^ 2) + W.card * (m0 * (m0 - 1) * t ^ 2) +
          W.card * (m0 * (m0 - 1) * t ^ 2) = (3 * W.card) * (m0 * (m0 - 1) * t ^ 2) := by ring
      have hbad3 : (AllT \ GoodT).card ≤ (3 * (q + 2) * s) * (m0 * (m0 - 1) * t ^ 2) :=
        le_trans hbad_le (by rw [hsum3]; exact hmul)
      have hdiff_eq : (n - 3 * (q + 2) * s) * m0 * (m0 - 1) * t ^ 2 =
          n * (m0 * (m0 - 1) * t ^ 2) - (3 * (q + 2) * s) * (m0 * (m0 - 1) * t ^ 2) := by
        calc _ = (n - 3 * (q + 2) * s) * (m0 * (m0 - 1) * t ^ 2) := by ring
          _ = _ := Nat.sub_mul n (3 * (q + 2) * s) (m0 * (m0 - 1) * t ^ 2)
      rw [hdiff_eq]
      have hsub_le : (3 * (q + 2) * s) * (m0 * (m0 - 1) * t ^ 2) ≤ n * (m0 * (m0 - 1) * t ^ 2) :=
        Nat.mul_le_mul_right _ hns_le
      have hsum_ub : GoodT.card + (AllT \ GoodT).card ≤
          GoodT.card + (3 * (q + 2) * s) * (m0 * (m0 - 1) * t ^ 2) :=
        Nat.add_le_add_left hbad3 GoodT.card
      have htot : GoodT.card + (AllT \ GoodT).card = n * (m0 * (m0 - 1) * t ^ 2) := by
        rw [add_comm, hsd]
      exact Nat.le_of_add_le_add_left (a := (3 * (q + 2) * s) * (m0 * (m0 - 1) * t ^ 2)) (by
        rw [add_comm ((3 * (q + 2) * s) * _), Nat.sub_add_cancel hsub_le, add_comm ((3 * (q + 2) * s) * _)]
        calc n * (m0 * (m0 - 1) * t ^ 2)
            = GoodT.card + (AllT \ GoodT).card := htot.symm
          _ ≤ GoodT.card + (3 * (q + 2) * s) * (m0 * (m0 - 1) * t ^ 2) := hsum_ub)
    have hcomb : 2 * t ^ 2 * ((n - 3 * (q + 2) * s) * m0 * (m0 - 1)) ≤
        2 * t ^ 2 * (3 * (q - 1) * n * m) := by
      calc _ = 2 * ((n - 3 * (q + 2) * s) * m0 * (m0 - 1) * t ^ 2) := by ring
        _ ≤ 2 * GoodT.card := Nat.mul_le_mul_left 2 hGood_lb
        _ ≤ _ := hGood_sum
        _ ≤ 6 * (q - 1) * n * m * t ^ 2 := hUB
        _ = 2 * t ^ 2 * (3 * (q - 1) * n * m) := by ring
    exact absurd (Nat.le_of_mul_le_mul_left hcomb (Nat.mul_pos (by norm_num) (pow_pos (by omega) 2)))
      (not_le.mpr hineq_s)
  -- Inductively pack s disjoint rainbow K_{2,q} copies for s = 0, 1, ..., r
  let packOk (s : ℕ) (f : Fin (s * (2 + q)) → Fin n) : Prop :=
    Function.Injective f ∧
    ∀ (a b a' b' : Fin (s * (2 + q))),
      (graphDisjointK2q s q).Adj a b → (graphDisjointK2q s q).Adj a' b' →
      c.color (f a) (f b) = c.color (f a') (f b') → s(a, b) = s(a', b')
  have hbuild : ∀ s : ℕ, s ≤ r → ∃ f : Fin (s * (2 + q)) → Fin n, packOk s f := by
    intro s
    induction s with
    | zero =>
      intro _
      exact ⟨fun p => Fin.elim0 (by simpa using p), fun p => Fin.elim0 (by simpa using p),
        fun p => Fin.elim0 (by simpa using p)⟩
    | succ s ih =>
      intro hsr
      rcases ih (by omega) with ⟨f, hfinj, hfrain⟩
      let W : Finset (Fin n) := Finset.univ.image f
      have hW_card : W.card ≤ (q + 2) * s := by
        calc W.card ≤ (Finset.univ : Finset (Fin (s * (2 + q)))).card := Finset.card_image_le
          _ = s * (2 + q) := by simp
          _ = (q + 2) * s := by ring
      let prevE : Finset (Sym2 (Fin (s * (2 + q)))) :=
        (graphDisjointK2q s q).edgeFinset
      let usedC : Finset (Fin m) := prevE.image (fun e => c.color (f e.out.1) (f e.out.2))
      have hUC_card : usedC.card ≤ 2 * q * s :=
        le_trans Finset.card_image_le (card_edgeFinset_disjointK2q_le s q)
      rcases hstep W usedC s (by omega) hW_card hUC_card with
        ⟨u, v, xs, huW, hvW, huv, hxsW, hxsC, hne_i, hdisj_ij⟩
      have hcol_used : ∀ (a b : Fin (s * (2 + q))), (graphDisjointK2q s q).Adj a b →
          c.color (f a) (f b) ∈ usedC := by
        intro a b hab
        let e : Sym2 (Fin (s * (2 + q))) := s(a, b)
        have he : e ∈ prevE := SimpleGraph.mem_edgeFinset.mpr hab
        refine Finset.mem_image.mpr ⟨e, he, ?_⟩
        have ho : s(e.out.1, e.out.2) = s(a, b) := Quot.out_eq e
        rcases Sym2.eq_iff.mp ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, c.symm]
      let f' : Fin ((s + 1) * (2 + q)) → Fin n := fun p =>
        if hp : p.val < s * (2 + q) then f ⟨p.val, hp⟩
        else
          let idx := p.val - s * (2 + q)
          if idx = 0 then u else if idx = 1 then v else xs ⟨idx - 2, by
            have hlt := p.isLt; have hadd : (s + 1) * (2 + q) = s * (2 + q) + (2 + q) := by ring
            dsimp [idx]; omega⟩
      have hf'_new_nW : ∀ (p : Fin ((s + 1) * (2 + q))), ¬ p.val < s * (2 + q) → f' p ∉ W := by
        intro p hp
        dsimp [f']; rw [dif_neg hp]
        by_cases h0 : p.val - s * (2 + q) = 0
        · rw [if_pos h0]; exact huW
        · rw [if_neg h0]
          by_cases h1 : p.val - s * (2 + q) = 1
          · rw [if_pos h1]; exact hvW
          · rw [if_neg h1]; exact (hxsW _).1
      have hnew_div : ∀ (p : Fin ((s + 1) * (2 + q))), ¬ p.val < s * (2 + q) →
          p.val / (2 + q) = s ∧ p.val % (2 + q) = p.val - s * (2 + q) := by
        intro p hp
        have hlt := p.isLt
        have hadd : (s + 1) * (2 + q) = s * (2 + q) + (2 + q) := by ring
        have hsub_lt : p.val - s * (2 + q) < 2 + q := by omega
        have hp_eq : p.val = (p.val - s * (2 + q)) + (2 + q) * s := by
          have : (2 + q) * s = s * (2 + q) := mul_comm _ _; omega
        constructor
        · rw [hp_eq, Nat.add_mul_div_left _ _ (by omega : 0 < 2 + q), Nat.div_eq_of_lt hsub_lt, zero_add]
        · have hmod_eq : p.val % (2 + q) = ((p.val - s * (2 + q)) + (2 + q) * s) % (2 + q) :=
            congrArg (· % (2 + q)) hp_eq
          rw [hmod_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub_lt]
      have hf'_inj : Function.Injective f' := by
        intro p₁ p₂ hpq
        by_cases hp : p₁.val < s * (2 + q) <;> by_cases hq' : p₂.val < s * (2 + q)
        · dsimp [f'] at hpq; rw [dif_pos hp, dif_pos hq'] at hpq
          exact Fin.ext (by simpa using congrArg Fin.val (hfinj hpq))
        · exfalso; refine hf'_new_nW p₂ hq' (hpq ▸ Finset.mem_image.mpr ⟨⟨p₁.val, hp⟩, Finset.mem_univ _, ?_⟩)
          dsimp [f']; rw [dif_pos hp]
        · exfalso; refine hf'_new_nW p₁ hp (hpq.symm ▸ Finset.mem_image.mpr ⟨⟨p₂.val, hq'⟩, Finset.mem_univ _, ?_⟩)
          dsimp [f']; rw [dif_pos hq']
        · dsimp [f'] at hpq; rw [dif_neg hp, dif_neg hq'] at hpq
          set ip := p₁.val - s * (2 + q)
          set iq := p₂.val - s * (2 + q)
          by_cases hp0 : ip = 0 <;> by_cases hq0 : iq = 0
          · exact Fin.ext (by omega)
          · by_cases hq1 : iq = 1
            · rw [if_pos hp0, if_neg hq0, if_pos hq1] at hpq; exact (huv hpq).elim
            · rw [if_pos hp0, if_neg hq0, if_neg hq1] at hpq; exact ((hxsW _).2.1 hpq.symm).elim
          · by_cases hp1 : ip = 1
            · rw [if_neg hp0, if_pos hp1, if_pos hq0] at hpq; exact (huv hpq.symm).elim
            · rw [if_neg hp0, if_neg hp1, if_pos hq0] at hpq; exact ((hxsW _).2.1 hpq).elim
          · by_cases hp1 : ip = 1 <;> by_cases hq1 : iq = 1
            · exact Fin.ext (by omega)
            · rw [if_neg hp0, if_pos hp1, if_neg hq0, if_neg hq1] at hpq; exact ((hxsW _).2.2 hpq.symm).elim
            · rw [if_neg hp0, if_neg hp1, if_neg hq0, if_pos hq1] at hpq; exact ((hxsW _).2.2 hpq).elim
            · rw [if_neg hp0, if_neg hp1, if_neg hq0, if_neg hq1] at hpq
              have hi := congrArg Fin.val (xs.injective hpq); dsimp at hi
              exact Fin.ext (by omega)
      have hnew_edge_norm : ∀ (a b : Fin ((s + 1) * (2 + q))),
          ¬ a.val < s * (2 + q) → (graphDisjointK2q (s + 1) q).Adj a b →
          ¬ b.val < s * (2 + q) ∧
          ∃ (side : Fin 2) (i : Fin q),
            s(a, b) = s(⟨s * (2 + q) + side.val, by
                          have h1 : side.val < 2 + q := by have := side.isLt; omega
                          have hadd : s * (2 + q) + (2 + q) = (s + 1) * (2 + q) := by ring
                          exact lt_of_lt_of_le (Nat.add_lt_add_left h1 _) (le_of_eq hadd)⟩,
                        ⟨s * (2 + q) + (2 + i.val), by
                          have h1 : 2 + i.val < 2 + q := by have := i.isLt; omega
                          have hadd : s * (2 + q) + (2 + q) = (s + 1) * (2 + q) := by ring
                          exact lt_of_lt_of_le (Nat.add_lt_add_left h1 _) (le_of_eq hadd)⟩) ∧
            c.color (f' a) (f' b) = if side.val = 0 then c.color u (xs i) else c.color v (xs i) := by
        intro a b ha ⟨hdiv, hlr⟩
        have had := hnew_div a ha
        have hb : ¬ b.val < s * (2 + q) := fun hblt => by
          have hblt' : b.val < (2 + q) * s := by rwa [mul_comm s (2 + q)] at hblt
          have : b.val / (2 + q) < s := Nat.div_lt_of_lt_mul hblt'
          omega
        have hbd := hnew_div b hb
        refine ⟨hb, ?_⟩
        rcases hlr with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
        · have ha_sub : a.val - s * (2 + q) < 2 := by omega
          have hb_sub : 2 ≤ b.val - s * (2 + q) := by omega
          have hltb := b.isLt; have hadd : (s + 1) * (2 + q) = s * (2 + q) + (2 + q) := by ring
          refine ⟨⟨a.val - s * (2 + q), ha_sub⟩, ⟨b.val - s * (2 + q) - 2, by omega⟩,
            Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩), ?_⟩
          dsimp [f']; rw [dif_neg ha, dif_neg hb]
          by_cases h0 : a.val - s * (2 + q) = 0
          · simp [h0, (show ¬ b.val - s * (2 + q) = 0 by omega), (show ¬ b.val - s * (2 + q) = 1 by omega)]
          · have h1 : a.val - s * (2 + q) = 1 := by omega
            simp [h1, (show ¬ b.val - s * (2 + q) = 0 by omega), (show ¬ b.val - s * (2 + q) = 1 by omega)]
        · have hb_sub : b.val - s * (2 + q) < 2 := by omega
          have ha_sub : 2 ≤ a.val - s * (2 + q) := by omega
          have hlta := a.isLt; have hadd : (s + 1) * (2 + q) = s * (2 + q) + (2 + q) := by ring
          refine ⟨⟨b.val - s * (2 + q), hb_sub⟩, ⟨a.val - s * (2 + q) - 2, by omega⟩,
            Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩), ?_⟩
          rw [c.symm]; dsimp [f']; rw [dif_neg ha, dif_neg hb]
          by_cases h0 : b.val - s * (2 + q) = 0
          · simp [h0, (show ¬ a.val - s * (2 + q) = 0 by omega), (show ¬ a.val - s * (2 + q) = 1 by omega)]
          · have h1 : b.val - s * (2 + q) = 1 := by omega
            simp [h1, (show ¬ a.val - s * (2 + q) = 0 by omega), (show ¬ a.val - s * (2 + q) = 1 by omega)]
      refine ⟨f', hf'_inj, ?_⟩
      intro a b a' b' hab hab' hcol
      by_cases ha : a.val < s * (2 + q) <;> by_cases ha' : a'.val < s * (2 + q)
      · have hb : b.val < s * (2 + q) := by
          by_contra hb; exact by
            have := (hnew_edge_norm b a hb hab.symm).1; exact this ha
        have hb' : b'.val < s * (2 + q) := by
          by_contra hb'; exact (hnew_edge_norm b' a' hb' hab'.symm).1 ha'
        dsimp [f'] at hcol; rw [dif_pos ha, dif_pos hb, dif_pos ha', dif_pos hb'] at hcol
        have hs := hfrain ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨a'.val, ha'⟩ ⟨b'.val, hb'⟩ hab hab' hcol
        rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (by simpa using congrArg Fin.val e1), Fin.ext (by simpa using congrArg Fin.val e2)⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by simpa using congrArg Fin.val e1), Fin.ext (by simpa using congrArg Fin.val e2)⟩)
      · have hb : b.val < s * (2 + q) := by
          by_contra hb; exact (hnew_edge_norm b a hb hab.symm).1 ha
        rcases hnew_edge_norm a' b' ha' hab' with ⟨_, s2, i2, _, hc2⟩
        have hused : c.color (f' a) (f' b) ∈ usedC := by
          dsimp [f']; rw [dif_pos ha, dif_pos hb]
          exact hcol_used ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab
        rw [hcol, hc2] at hused
        fin_cases s2 <;> simp at hused
        · exact ((hxsC i2).1 hused).elim
        · exact ((hxsC i2).2 hused).elim
      · have hb' : b'.val < s * (2 + q) := by
          by_contra hb'; exact (hnew_edge_norm b' a' hb' hab'.symm).1 ha'
        rcases hnew_edge_norm a b ha hab with ⟨_, s1, i1, _, hc1⟩
        have hused : c.color (f' a') (f' b') ∈ usedC := by
          dsimp [f']; rw [dif_pos ha', dif_pos hb']
          exact hcol_used ⟨a'.val, ha'⟩ ⟨b'.val, hb'⟩ hab'
        rw [← hcol, hc1] at hused
        fin_cases s1 <;> simp at hused
        · exact ((hxsC i1).1 hused).elim
        · exact ((hxsC i1).2 hused).elim
      · rcases hnew_edge_norm a b ha hab with ⟨_, s1, i1, he1, hc1⟩
        rcases hnew_edge_norm a' b' ha' hab' with ⟨_, s2, i2, he2, hc2⟩
        rw [hc1, hc2] at hcol
        have hij : i1 = i2 := by
          by_contra hne
          have hd := hdisj_ij i1 i2 hne
          fin_cases s1 <;> fin_cases s2 <;> simp at hcol
          · exact hd.1 hcol
          · exact hd.2.1 hcol
          · exact (hdisj_ij i2 i1 (Ne.symm hne)).2.1 hcol.symm
          · exact hd.2.2 hcol
        subst hij
        have hss : s1 = s2 := by
          fin_cases s1 <;> fin_cases s2 <;> simp at hcol ⊢
          · exact (hne_i i1 hcol).elim
          · exact (hne_i i1 hcol.symm).elim
        subst hss
        exact he1.trans he2.symm
  rcases hbuild r (le_refl r) with ⟨f, hfinj, hfrain⟩
  exact ⟨⟨f, hfinj⟩, hfrain⟩

/-! ### 2. Pillar 2: Pure-Kernel Finite-`Finset` Asymmetric LLL + Independent Maps -/

/-- Uniform probability of a finset event inside a finite sample space `Ω`. -/
noncomputable def finPr {Ω : Type*} [Fintype Ω] (E : Finset Ω) : ℝ :=
  (E.card : ℝ) / (Fintype.card Ω : ℝ)

/-- Event that none of the bad events `A j` (`j ∈ S`) occurs. -/
def avoidSet {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq I]
    (A : I → Finset Ω) (S : Finset I) : Finset Ω :=
  Finset.univ.filter (fun ω => ∀ j ∈ S, ω ∉ A j)

/-- **Pure-Kernel Finite-`Finset` Asymmetric Lovász Local Lemma**
(self-contained counterpart of `jtraverso/lovasz-local-lemma`, zero Measure-theory overhead). -/
theorem finset_asymmetric_lll {Ω I : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype I] [DecidableEq I]
    (hΩ : 0 < Fintype.card Ω)
    (A : I → Finset Ω)
    (Γ : I → Finset I)
    (x : I → ℝ)
    (hx : ∀ i : I, 0 ≤ x i ∧ x i < 1)
    (hind : ∀ (i : I) (S : Finset I), i ∉ S → Disjoint S (Γ i) →
      finPr (A i ∩ avoidSet A S) ≤ finPr (A i) * finPr (avoidSet A S))
    (hcond : ∀ i : I, finPr (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j)) :
    ∃ ω : Ω, ∀ i : I, ω ∉ A i := by
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hΩ
  have hcard_pr : ∀ E : Finset Ω, finPr E = (E.card : ℝ) / (Fintype.card Ω : ℝ) := fun _ => rfl
  have h1mx_pos : ∀ j : I, 0 < 1 - x j := fun j => by linarith [(hx j).2]
  have h1mx_le1 : ∀ j : I, 1 - x j ≤ 1 := fun j => by linarith [(hx j).1]
  have havoid_ins : ∀ (j : I) (T : Finset I),
      finPr (avoidSet A (insert j T)) =
      finPr (avoidSet A T) - finPr (A j ∩ avoidSet A T) := by
    intro j T
    have hsub : A j ∩ avoidSet A T ⊆ avoidSet A T := Finset.inter_subset_right
    have heq : avoidSet A (insert j T) = avoidSet A T \ (A j ∩ avoidSet A T) := by
      ext ω; simp only [avoidSet, mem_filter, mem_univ, true_and, mem_insert, mem_sdiff, mem_inter]
      constructor
      · intro h; exact ⟨fun k hk => h k (Or.inr hk), fun ⟨ha, _⟩ => h j (Or.inl rfl) ha⟩
      · rintro ⟨hT, hn⟩ k (rfl | hk)
        · exact fun ha => hn ⟨ha, hT⟩
        · exact hT k hk
    rw [heq, hcard_pr, hcard_pr, hcard_pr]
    have hadd := Finset.card_sdiff_add_card_eq_card hsub
    have haddR : ((avoidSet A T \ (A j ∩ avoidSet A T)).card : ℝ) +
        ((A j ∩ avoidSet A T).card : ℝ) = ((avoidSet A T).card : ℝ) := by exact_mod_cast hadd
    rw [← sub_div, ← haddR]; congr 1; ring
  have hmain : ∀ m : ℕ, ∀ S : Finset I, S.card = m →
      0 < finPr (avoidSet A S) ∧
      ∀ i : I, i ∉ S → finPr (A i ∩ avoidSet A S) ≤ x i * finPr (avoidSet A S) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro S hScard
      have hposS : 0 < finPr (avoidSet A S) := by
        by_cases h0 : m = 0
        · have hSe : S = ∅ := Finset.card_eq_zero.mp (hScard.trans h0)
          subst hSe
          have : avoidSet A ∅ = Finset.univ := by ext ω; simp [avoidSet]
          rw [this, hcard_pr, Finset.card_univ, div_self (ne_of_gt hΩ_pos)]; norm_num
        · rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨j, hjS⟩
          have hcard_lt : (S.erase j).card < m := by
            rw [Finset.card_erase_of_mem hjS, hScard]; omega
          have ⟨hp, hle⟩ := ih (S.erase j).card hcard_lt (S.erase j) rfl
          have hins := havoid_ins j (S.erase j)
          rw [Finset.insert_erase hjS] at hins
          have hj_le := hle j (Finset.notMem_erase j S)
          have : (1 - x j) * finPr (avoidSet A (S.erase j)) ≤ finPr (avoidSet A S) := by linarith
          exact lt_of_lt_of_le (mul_pos (h1mx_pos j) hp) this
      refine ⟨hposS, fun i hiS => ?_⟩
      let S₁ : Finset I := S ∩ Γ i
      let S₂ : Finset I := S \ Γ i
      have hS_eq : S₂ ∪ S₁ = S := by
        ext k; simp only [S₁, S₂, mem_union, mem_sdiff, mem_inter]; tauto
      have hS₂_disj : Disjoint S₂ (Γ i) := disjoint_sdiff_self_left
      have hi_nS₂ : i ∉ S₂ := fun h => hiS (Finset.mem_sdiff.mp h).1
      -- Step-by-step product lower bound on avoidSet A (S₂ ∪ T) for T ⊆ S₁
      have hprod_lb : ∀ T : Finset I, T ⊆ S₁ →
          (∏ j ∈ T, (1 - x j)) * finPr (avoidSet A S₂) ≤ finPr (avoidSet A (S₂ ∪ T)) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert j T hjT ihT =>
          intro hsub
          have hjS₁ : j ∈ S₁ := hsub (Finset.mem_insert_self j T)
          have hjS : j ∈ S := (Finset.mem_inter.mp hjS₁).1
          have hTsub : T ⊆ S₁ := (Finset.subset_insert j T).trans hsub
          have hj_nS₂ : j ∉ S₂ := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hjS₁).2
          have hj_nU : j ∉ S₂ ∪ T := fun h => (Finset.mem_union.mp h).elim hj_nS₂ hjT
          have hU_sub : S₂ ∪ T ⊆ S := Finset.union_subset (Finset.sdiff_subset) (hTsub.trans Finset.inter_subset_left)
          have hU_lt : (S₂ ∪ T).card < m := by
            have hle := Finset.card_le_card (Finset.insert_subset hjS hU_sub)
            rw [Finset.card_insert_of_notMem hj_nU, hScard] at hle; omega
          have ⟨_, hleU⟩ := ih (S₂ ∪ T).card hU_lt (S₂ ∪ T) rfl
          have hstep : (1 - x j) * finPr (avoidSet A (S₂ ∪ T)) ≤ finPr (avoidSet A (insert j (S₂ ∪ T))) := by
            have := havoid_ins j (S₂ ∪ T); have := hleU j hj_nU; linarith
          have heq_u : S₂ ∪ insert j T = insert j (S₂ ∪ T) := by ext k; simp
          rw [heq_u, Finset.prod_insert hjT, mul_assoc]
          exact le_trans (mul_le_mul_of_nonneg_left (ihT hTsub) (le_of_lt (h1mx_pos j))) hstep
      have hS₁_sub : S₁ ⊆ Γ i := Finset.inter_subset_right
      have hprod_mono : ∏ j ∈ Γ i, (1 - x j) ≤ ∏ j ∈ S₁, (1 - x j) := by
        rw [← Finset.prod_sdiff hS₁_sub]
        have hle1 : ∏ j ∈ Γ i \ S₁, (1 - x j) ≤ 1 :=
          Finset.prod_le_one (fun j _ => le_of_lt (h1mx_pos j)) (fun j _ => h1mx_le1 j)
        have hnn : 0 ≤ ∏ j ∈ S₁, (1 - x j) := Finset.prod_nonneg fun j _ => le_of_lt (h1mx_pos j)
        nlinarith
      have hS₂_nn : 0 ≤ finPr (avoidSet A S₂) := by rw [hcard_pr]; positivity
      have hmono_inter : finPr (A i ∩ avoidSet A S) ≤ finPr (A i ∩ avoidSet A S₂) := by
        rw [hcard_pr, hcard_pr]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hΩ_pos)
        refine Nat.cast_le.mpr (Finset.card_le_card fun ω hω => ?_)
        rcases Finset.mem_inter.mp hω with ⟨hAi, hAv⟩
        refine Finset.mem_inter.mpr ⟨hAi, ?_⟩
        simp only [avoidSet, mem_filter, mem_univ, true_and] at hAv ⊢
        exact fun j hj => hAv j (Finset.mem_sdiff.mp hj).1
      calc finPr (A i ∩ avoidSet A S)
          ≤ finPr (A i ∩ avoidSet A S₂) := hmono_inter
        _ ≤ finPr (A i) * finPr (avoidSet A S₂) := hind i S₂ hi_nS₂ hS₂_disj
        _ ≤ (x i * ∏ j ∈ Γ i, (1 - x j)) * finPr (avoidSet A S₂) :=
            mul_le_mul_of_nonneg_right (hcond i) hS₂_nn
        _ ≤ (x i * ∏ j ∈ S₁, (1 - x j)) * finPr (avoidSet A S₂) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_mono (hx i).1) hS₂_nn
        _ = x i * ((∏ j ∈ S₁, (1 - x j)) * finPr (avoidSet A S₂)) := by ring
        _ ≤ x i * finPr (avoidSet A S) := by
            have := hprod_lb S₁ (Finset.Subset.refl S₁)
            rw [hS_eq] at this
            exact mul_le_mul_of_nonneg_left this (hx i).1
  have hpos := (hmain (Finset.univ : Finset I).card Finset.univ rfl).1
  rw [hcard_pr] at hpos
  have hne : (avoidSet A Finset.univ).Nonempty := Finset.card_pos.mp (by
    by_contra h; push Not at h; have : (avoidSet A Finset.univ).card = 0 := by omega
    rw [this] at hpos; simp at hpos)
  rcases hne with ⟨ω, hω⟩
  simp only [avoidSet, mem_filter, mem_univ, true_and] at hω
  exact ⟨ω, fun i => hω i trivial⟩

/-- An event `E ⊆ (Fin k → Fin n)` depends only on coordinates in `U`. -/
def DependsOnlyOn {k n : ℕ} (E : Finset (Fin k → Fin n)) (U : Finset (Fin k)) : Prop :=
  ∀ f g : Fin k → Fin n, (∀ v ∈ U, f v = g v) → (f ∈ E ↔ g ∈ E)

/-- **Exact Product-Space Independence**: events depending on disjoint coordinate sets are independent. -/
theorem finPr_inter_of_disjoint_supp {k n : ℕ} (hn : 0 < n)
    (E₁ E₂ : Finset (Fin k → Fin n)) (U₁ U₂ : Finset (Fin k))
    (h1 : DependsOnlyOn E₁ U₁) (h2 : DependsOnlyOn E₂ U₂) (hdisj : Disjoint U₁ U₂) :
    finPr (E₁ ∩ E₂) = finPr E₁ * finPr E₂ := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin k → Fin n) : ℝ) := by
    have : 0 < n ^ k := pow_pos hn k
    simpa using (Nat.cast_pos (α := ℝ).mpr this)
  let A := {v : Fin k // v ∈ U₁} → Fin n
  let B := {v : Fin k // v ∉ U₁} → Fin n
  let e : (Fin k → Fin n) ≃ A × B := {
    toFun := fun f => (fun v => f v.1, fun v => f v.1)
    invFun := fun p v => if h : v ∈ U₁ then p.1 ⟨v, h⟩ else p.2 ⟨v, h⟩
    left_inv := fun f => by funext v; by_cases h : v ∈ U₁ <;> simp [h]
    right_inv := fun ⟨a, b⟩ => Prod.ext (by funext ⟨v, h⟩; simp [h]) (by funext ⟨v, h⟩; simp [h])
  }
  let F₁ : Finset A := Finset.univ.filter (fun a => ∃ b : B, e.symm (a, b) ∈ E₁)
  let F₂ : Finset B := Finset.univ.filter (fun b => ∃ a : A, e.symm (a, b) ∈ E₂)
  have hmem₁ : ∀ a b, e.symm (a, b) ∈ E₁ ↔ a ∈ F₁ := by
    intro a b; simp only [F₁, mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact ⟨b, h⟩
    · rintro ⟨b', hb'⟩
      exact (h1 (e.symm (a, b')) (e.symm (a, b)) fun v hv => by simp [e, hv]).mp hb'
  have hmem₂ : ∀ a b, e.symm (a, b) ∈ E₂ ↔ b ∈ F₂ := by
    intro a b; simp only [F₂, mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact ⟨a, h⟩
    · rintro ⟨a', ha'⟩
      refine (h2 (e.symm (a', b)) (e.symm (a, b)) fun v hv => ?_).mp ha'
      have hvn : v ∉ U₁ := fun h => Finset.disjoint_left.mp hdisj h hv
      simp [e, hvn]
  have hc1 : E₁.card = F₁.card * Fintype.card B := by
    have : E₁.card = (F₁ ×ˢ (Finset.univ : Finset B)).card :=
      Finset.card_bij (fun f _ => e f)
        (fun f hf => Finset.mem_product.mpr ⟨(hmem₁ (e f).1 (e f).2).mp (by simpa using hf), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun ⟨a, b⟩ hab => ⟨e.symm (a, b), (hmem₁ a b).mpr (Finset.mem_product.mp hab).1, by simp⟩)
    rw [this, Finset.card_product, Finset.card_univ]
  have hc2 : E₂.card = Fintype.card A * F₂.card := by
    have : E₂.card = ((Finset.univ : Finset A) ×ˢ F₂).card :=
      Finset.card_bij (fun f _ => e f)
        (fun f hf => Finset.mem_product.mpr ⟨Finset.mem_univ _, (hmem₂ (e f).1 (e f).2).mp (by simpa using hf)⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun ⟨a, b⟩ hab => ⟨e.symm (a, b), (hmem₂ a b).mpr (Finset.mem_product.mp hab).2, by simp⟩)
    rw [this, Finset.card_product, Finset.card_univ]
  have hci : (E₁ ∩ E₂).card = F₁.card * F₂.card := by
    have : (E₁ ∩ E₂).card = (F₁ ×ˢ F₂).card :=
      Finset.card_bij (fun f _ => e f)
        (fun f hf => by
          rcases Finset.mem_inter.mp hf with ⟨h₁, h₂⟩
          exact Finset.mem_product.mpr
            ⟨(hmem₁ (e f).1 (e f).2).mp (by simpa using h₁),
             (hmem₂ (e f).1 (e f).2).mp (by simpa using h₂)⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun ⟨a, b⟩ hab => ⟨e.symm (a, b), Finset.mem_inter.mpr
          ⟨(hmem₁ a b).mpr (Finset.mem_product.mp hab).1,
           (hmem₂ a b).mpr (Finset.mem_product.mp hab).2⟩, by simp⟩)
    rw [this, Finset.card_product]
  have htot : Fintype.card (Fin k → Fin n) = Fintype.card A * Fintype.card B := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hnat : (E₁ ∩ E₂).card * Fintype.card (Fin k → Fin n) = E₁.card * E₂.card := by
    rw [hci, hc1, hc2, htot]; ring
  unfold finPr
  have hR : ((E₁ ∩ E₂).card : ℝ) * (Fintype.card (Fin k → Fin n) : ℝ) = (E₁.card : ℝ) * (E₂.card : ℝ) := by
    exact_mod_cast hnat
  have hne : (Fintype.card (Fin k → Fin n) : ℝ) ≠ 0 := ne_of_gt hcard_pos
  rw [div_mul_div_comm, div_eq_div_iff hne (mul_ne_zero hne hne)]
  nlinarith

/-- Self-contained copy of `Erdos811.Slack.card_fun_color_coll_le`. -/
private lemma card_fun_color_coll_le {n m t k : ℕ} (c : BalancedColoring n m t)
    (u1 v1 u2 v2 : Fin k) (h1 : u1 ≠ v1) (h2 : u2 ≠ v2) (hne : s(u1, v1) ≠ s(u2, v2)) :
    ((Finset.univ : Finset (Fin k → Fin n)).filter (fun f =>
      f u1 ≠ f v1 ∧ f u2 ≠ f v2 ∧ c.color (f u1) (f v1) = c.color (f u2) (f v2))).card ≤
      m * n ^ (k - 2) * t ^ 2 := by
  classical
  have hex : ∃ (p p' q q' : Fin k),
      p ≠ q ∧ p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q' ∧
      s(u1, v1) = s(p', p) ∧ s(u2, v2) = s(q', q) := by
    by_cases h1a : u1 = u2
    · subst u2; have hv : v1 ≠ v2 := fun h => hne (by rw [h])
      exact ⟨v1, u1, v2, u1, hv, h1.symm, h1.symm, h2.symm, h2.symm, rfl, rfl⟩
    · by_cases h1b : u1 = v2
      · subst v2; have hv : v1 ≠ u2 := fun h => hne (by rw [h, Sym2.eq_swap])
        exact ⟨v1, u1, u2, u1, hv, h1.symm, h1.symm, h2, h2, rfl, Sym2.eq_swap⟩
      · by_cases h2a : v1 = u2
        · subst u2
          exact ⟨u1, v1, v2, v1, h1b, h1, h1, h2.symm, h2.symm, Sym2.eq_swap, rfl⟩
        · by_cases h2b : v1 = v2
          · subst v2
            exact ⟨u1, v1, u2, v1, h1a, h1, h1, h2, h2, Sym2.eq_swap, Sym2.eq_swap⟩
          · exact ⟨u1, v1, u2, v2, h1a, h1, h1b, Ne.symm h2a, h2, Sym2.eq_swap, Sym2.eq_swap⟩
  rcases hex with ⟨p, p', q, q', hpq, hpp', hpq', hqp', hqq', he1, he2⟩
  let Rest := {x : Fin k // x ≠ p ∧ x ≠ q}
  have hRest_card : Fintype.card Rest = k - 2 := by
    have hset : (Finset.univ.filter (fun x : Fin k => x ≠ p ∧ x ≠ q)) =
        (Finset.univ.erase p).erase q := by ext x; simp [and_comm]
    rw [Fintype.card_subtype, hset,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
      Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
    omega
  let Bad := (Finset.univ : Finset (Fin k → Fin n)).filter (fun f =>
    f u1 ≠ f v1 ∧ f u2 ≠ f v2 ∧ c.color (f u1) (f v1) = c.color (f u2) (f v2))
  let Target := (Finset.univ : Finset (Fin m × (Rest → Fin n))).biUnion (fun z =>
    (c.colorNeighbors (z.2 ⟨p', hpp'.symm, hqp'.symm⟩) z.1 ×ˢ
      c.colorNeighbors (z.2 ⟨q', hpq'.symm, hqq'.symm⟩) z.1).image
      (fun ab => (z.1, z.2, ab.1, ab.2)))
  have hBad_sym : ∀ f : Fin k → Fin n,
      f ∈ Bad → f p ≠ f p' ∧ f q ≠ f q' ∧ c.color (f p') (f p) = c.color (f q') (f q) := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨hne1, hne2, hcol⟩
    have hc1 : f p ≠ f p' ∧ c.color (f p') (f p) = c.color (f u1) (f v1) := by
      rcases Sym2.eq_iff.mp he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hne1.symm, rfl⟩
      · exact ⟨hne1, c.symm _ _⟩
    have hc2 : f q ≠ f q' ∧ c.color (f q') (f q) = c.color (f u2) (f v2) := by
      rcases Sym2.eq_iff.mp he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hne2.symm, rfl⟩
      · exact ⟨hne2, c.symm _ _⟩
    exact ⟨hc1.1, hc2.1, hc1.2.trans (hcol.trans hc2.2.symm)⟩
  have hle_T : Bad.card ≤ Target.card :=
    Finset.card_le_card_of_injOn
      (fun f => (c.color (f p') (f p), (fun x : Rest => f x.1), f p, f q))
      (fun f hf => by
        rcases hBad_sym f hf with ⟨hfp, hfq, hcol⟩
        refine Finset.mem_biUnion.mpr ⟨(c.color (f p') (f p), fun x : Rest => f x.1), Finset.mem_univ _, ?_⟩
        exact Finset.mem_image.mpr ⟨(f p, f q), Finset.mem_product.mpr
          ⟨BalancedColoring.mem_colorNeighbors.mpr ⟨hfp, rfl⟩,
           BalancedColoring.mem_colorNeighbors.mpr ⟨hfq, hcol.symm⟩⟩, rfl⟩)
      (fun f1 _ f2 _ heq => by
        have hrest : (fun x : Rest => f1 x.1) = (fun x : Rest => f2 x.1) := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have hp_eq : f1 p = f2 p := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1
        have hq_eq : f1 q = f2 q := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2
        funext x
        by_cases hxp : x = p
        · subst hxp; exact hp_eq
        · by_cases hxq : x = q
          · subst hxq; exact hq_eq
          · exact congrFun hrest ⟨x, hxp, hxq⟩)
  have hT_card : Target.card ≤ m * n ^ (k - 2) * t ^ 2 := by
    calc Target.card
        ≤ ∑ z : Fin m × (Rest → Fin n),
            ((c.colorNeighbors (z.2 ⟨p', hpp'.symm, hqp'.symm⟩) z.1 ×ˢ
              c.colorNeighbors (z.2 ⟨q', hpq'.symm, hqq'.symm⟩) z.1).image
              (fun ab => (z.1, z.2, ab.1, ab.2))).card := Finset.card_biUnion_le
      _ ≤ ∑ _z : Fin m × (Rest → Fin n), t ^ 2 := Finset.sum_le_sum fun z _ => by
            calc _ ≤ (c.colorNeighbors (z.2 ⟨p', hpp'.symm, hqp'.symm⟩) z.1 ×ˢ
                      c.colorNeighbors (z.2 ⟨q', hpq'.symm, hqq'.symm⟩) z.1).card := Finset.card_image_le
              _ = t * t := by rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors]
              _ = t ^ 2 := by ring
      _ = m * n ^ (k - 2) * t ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fun, Fintype.card_fin, hRest_card, smul_eq_mul]
  exact le_trans hle_T hT_card

private lemma lll_edge_cond_arith (D e m n k Δ t : ℕ)
    (he : 1 ≤ e) (hΔ : 1 ≤ Δ) (hk : 2 ≤ k) (hD_pos : 0 < D)
    (hD_eq : D = (4 * Δ - 2) * (e - 1))
    (hm : Real.exp 1 * ((4 * Δ - 2 : ℕ) : ℝ) * (e : ℝ) ≤ (m : ℝ))
    (hn : n = m * t + 1) (ht16 : 16 * k ≤ t) :
    1 / (m : ℝ) ≤ (1 / ((D : ℝ) + 1)) * ((1 - 1 / ((D : ℝ) + 1)) ^ D * (1 - 4 / (n : ℝ)) ^ (4 * (k - 1))) := by
  have hm_ge1 : 1 ≤ m := by
    have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h4Δ : (2 : ℝ) ≤ ((4 * Δ - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 4 * Δ - 2)
    have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
    have h4e : (2 : ℝ) ≤ ((4 * Δ - 2 : ℕ) : ℝ) * (e : ℝ) := by nlinarith
    have : (1 : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast this
  have hn_pos_R : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by rw [hn]; omega : 0 < n)
  have hD_R : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hxE_lt1 : 1 / ((D : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hxV_lt1 : 4 / (n : ℝ) < 1 := by
    rw [div_lt_one hn_pos_R]
    have hmt : 16 * k ≤ m * t := Nat.le_trans ht16 (Nat.le_mul_of_pos_left t hm_ge1)
    exact_mod_cast (by omega : 4 < n)
  have hexp_lb : (Real.exp 1)⁻¹ ≤ (1 - 1 / ((D : ℝ) + 1)) ^ D := by
    have h1 : 1 + 1 / (D : ℝ) ≤ Real.exp (1 / (D : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (D : ℝ))]
    have hpow : (1 + 1 / (D : ℝ)) ^ D ≤ (Real.exp (1 / (D : ℝ))) ^ D :=
      pow_le_pow_left₀ (by positivity) h1 D
    rw [← Real.exp_nat_mul, show (D : ℝ) * (1 / (D : ℝ)) = 1 by field_simp] at hpow
    have hinv : (Real.exp 1)⁻¹ ≤ ((1 + 1 / (D : ℝ)) ^ D)⁻¹ := inv_anti₀ (by positivity) hpow
    have heq : (1 - 1 / ((D : ℝ) + 1)) ^ D = ((1 + 1 / (D : ℝ)) ^ D)⁻¹ := by
      rw [← inv_pow]; congr 1; field_simp; ring
    rwa [heq]
  have hbern : 1 - 16 * ((k - 1 : ℕ) : ℝ) / (n : ℝ) ≤ (1 - 4 / (n : ℝ)) ^ (4 * (k - 1)) := by
    have hpow : ∀ r : ℕ, 1 - (r : ℝ) * (4 / (n : ℝ)) ≤ (1 - 4 / (n : ℝ)) ^ r := by
      intro r; induction r with
      | zero => simp
      | succ r ihr =>
        rw [pow_succ, Nat.cast_succ]
        have h0 : 0 ≤ 4 / (n : ℝ) := by positivity
        have h1 : 0 ≤ 1 - 4 / (n : ℝ) := by linarith
        have hsq : 0 ≤ (r : ℝ) * (4 / (n : ℝ)) ^ 2 := by positivity
        nlinarith
    have h := hpow (4 * (k - 1))
    push_cast at h
    convert h using 2; ring
  have h4Δ_pos : (0 : ℝ) < ((4 * Δ - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * Δ - 2)
  have he_pos_R : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hM_pos : (0 : ℝ) < ((4 * Δ - 2 : ℕ) : ℝ) * (e : ℝ) := mul_pos h4Δ_pos he_pos_R
  have hD_gap : ((D : ℝ) + 1) ≤ ((4 * Δ - 2 : ℕ) : ℝ) * (e : ℝ) - 1 := by
    have hD_nat : D + 1 ≤ (4 * Δ - 2) * e - 1 := by
      have hmul_eq : (4 * Δ - 2) * (e - 1) + (4 * Δ - 2) = (4 * Δ - 2) * e := by
        rw [← mul_add_one, Nat.sub_add_cancel he]
      omega
    rw [show ((4 * Δ - 2 : ℕ) : ℝ) * (e : ℝ) - 1 = (((4 * Δ - 2) * e - 1 : ℕ) : ℝ) by
      have hpos : 1 ≤ (4 * Δ - 2) * e := by omega
      rw [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_one]]
    exact_mod_cast hD_nat
  have h16_small : 16 * ((k - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (((4 * Δ - 2 : ℕ) : ℝ) * (e : ℝ)) := by
    rw [div_le_div_iff₀ hn_pos_R hM_pos]
    have he1 : (1 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
    have hM_le_m : ((4 * Δ - 2 : ℕ) : ℝ) * (e : ℝ) ≤ (m : ℝ) := by nlinarith
    have h16_lt_t : 16 * ((k - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 16 * (k - 1) ≤ t)
    have hnR : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
    nlinarith
  have hratio : ((D : ℝ) + 1) / (((4 * Δ - 2 : ℕ) : ℝ) * (e : ℝ)) ≤
      (1 - 4 / (n : ℝ)) ^ (4 * (k - 1)) := by
    refine le_trans ?_ hbern
    have h1 : ((D : ℝ) + 1) / (((4 * Δ - 2 : ℕ) : ℝ) * (e : ℝ)) ≤
        1 - 1 / (((4 * Δ - 2 : ℕ) : ℝ) * (e : ℝ)) := by
      rw [show (1 : ℝ) - 1 / (((4 * Δ - 2 : ℕ) : ℝ) * (e : ℝ)) =
        (((4 * Δ - 2 : ℕ) : ℝ) * (e : ℝ) - 1) / (((4 * Δ - 2 : ℕ) : ℝ) * (e : ℝ)) by
          rw [sub_div, div_self (ne_of_gt hM_pos)]]
      exact div_le_div_of_nonneg_right hD_gap (le_of_lt hM_pos)
    linarith
  have hprod_ge : ((D : ℝ) + 1) / (Real.exp 1 * ((4 * Δ - 2 : ℕ) : ℝ) * (e : ℝ)) ≤
      (1 - 1 / ((D : ℝ) + 1)) ^ D * (1 - 4 / (n : ℝ)) ^ (4 * (k - 1)) := by
    have hmul := mul_le_mul hexp_lb hratio (div_nonneg (by positivity) (le_of_lt hM_pos)) (pow_nonneg (by linarith) _)
    refine le_trans (le_of_eq ?_) hmul
    field_simp
  calc 1 / (m : ℝ)
      ≤ 1 / (Real.exp 1 * ((4 * Δ - 2 : ℕ) : ℝ) * (e : ℝ)) :=
        one_div_le_one_div_of_le (by have := Real.exp_pos 1; positivity) hm
    _ = (1 / ((D : ℝ) + 1)) * (((D : ℝ) + 1) / (Real.exp 1 * ((4 * Δ - 2 : ℕ) : ℝ) * (e : ℝ))) := by
        field_simp
    _ ≤ (1 / ((D : ℝ) + 1)) * ((1 - 1 / ((D : ℝ) + 1)) ^ D * (1 - 4 / (n : ℝ)) ^ (4 * (k - 1))) :=
        mul_le_mul_of_nonneg_left hprod_ge (by positivity)

/-- **Hypothesis-Free End-to-End LLL Rainbow Theorem**:
For ANY finite graph `C` on `Fin k` (`k ≥ 2`, max degree `≤ Δ`, `Δ ≥ 1`, `e = e(C) ≥ 1`),
if `m ≥ exp(1) * (4Δ - 2) * e` and `t ≥ max 1 (16k)`, then EVERY balanced `m`-coloring
of `K_{mt+1}` contains a rainbow copy of `C`! -/
theorem hasRainbow_of_lll {n m t k Δ : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (C : SimpleGraph (Fin k)) [DecidableRel C.Adj]
    (hk : 2 ≤ k) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : Fin k, (C.neighborFinset v).card ≤ Δ)
    (he : 1 ≤ C.edgeFinset.card)
    (hm : Real.exp 1 * ((4 * Δ - 2 : ℕ) : ℝ) * (C.edgeFinset.card : ℝ) ≤ (m : ℝ))
    (ht : max 1 (16 * k) ≤ t) :
    HasRainbow c C := by
  classical
  set e := C.edgeFinset.card
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht16 : 16 * k ≤ t := le_trans (le_max_right _ _) ht
  have h4Δ : 2 ≤ 4 * Δ - 2 := by omega
  have he_gt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hm_ge_R : (2.71 : ℝ) * ((4 * Δ - 2 : ℕ) : ℝ) * (e : ℝ) < (m : ℝ) := by
    have hpos : (0 : ℝ) < ((4 * Δ - 2 : ℕ) : ℝ) * (e : ℝ) := by positivity
    nlinarith
  have hm_ge5 : 5 ≤ m := by
    have h1 : (2 : ℝ) ≤ ((4 * Δ - 2 : ℕ) : ℝ) := by exact_mod_cast h4Δ
    have h2 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
    have : (5 : ℝ) < (m : ℝ) := by nlinarith
    exact_mod_cast le_of_lt this
  have hn_pos : 0 < n := by rw [hn]; omega
  have hn_pos_R : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hΩ_pos : 0 < Fintype.card (Fin k → Fin n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact pow_pos hn_pos k
  -- Canonical ordering on edges so each unordered pair {e1, e2} is indexed once
  let ordE : Sym2 (Fin k) ≃ Fin (Fintype.card (Sym2 (Fin k))) := Fintype.equivFin (Sym2 (Fin k))
  let IV := {p : Fin k × Fin k // p.1 < p.2}
  let IE := {q : Sym2 (Fin k) × Sym2 (Fin k) // q.1 ∈ C.edgeFinset ∧ q.2 ∈ C.edgeFinset ∧ ordE q.1 < ordE q.2}
  let I := IV ⊕ IE
  -- Coordinate supports (size 2 for IV, size ≤ 4 for IE)
  let supp : I → Finset (Fin k) := fun i => match i with
    | Sum.inl p => {p.1.1, p.1.2}
    | Sum.inr q => {q.1.1.out.1, q.1.1.out.2, q.1.2.out.1, q.1.2.out.2}
  -- Bad events A i
  let A : I → Finset (Fin k → Fin n) := fun i => match i with
    | Sum.inl p => Finset.univ.filter (fun f => f p.1.1 = f p.1.2)
    | Sum.inr q => Finset.univ.filter (fun f =>
        f q.1.1.out.1 ≠ f q.1.1.out.2 ∧ f q.1.2.out.1 ≠ f q.1.2.out.2 ∧
        c.color (f q.1.1.out.1) (f q.1.1.out.2) = c.color (f q.1.2.out.1) (f q.1.2.out.2))
  have hdep : ∀ i : I, DependsOnlyOn (A i) (supp i) := by
    intro i f g hfg
    cases i with
    | inl p =>
      simp only [A, mem_filter, mem_univ, true_and]
      rw [hfg p.1.1 (by simp [supp]), hfg p.1.2 (by simp [supp])]
    | inr q =>
      simp only [A, mem_filter, mem_univ, true_and]
      rw [hfg q.1.1.out.1 (by simp [supp]), hfg q.1.1.out.2 (by simp [supp]),
          hfg q.1.2.out.1 (by simp [supp]), hfg q.1.2.out.2 (by simp [supp])]
  -- Dependency graph Γ
  let Γ : I → Finset I := fun i =>
    (Finset.univ.erase i).filter (fun j => ¬ Disjoint (supp i) (supp j))
  -- Exact independence on avoidSet A S when S is disjoint from Γ i
  have hind : ∀ (i : I) (S : Finset I), i ∉ S → Disjoint S (Γ i) →
      finPr (A i ∩ avoidSet A S) ≤ finPr (A i) * finPr (avoidSet A S) := by
    intro i S hiS hdisj
    let US : Finset (Fin k) := S.biUnion supp
    have hdisj_U : Disjoint (supp i) US := by
      rw [Finset.disjoint_left]; intro v hvi hvS
      rcases Finset.mem_biUnion.mp hvS with ⟨j, hjS, hvj⟩
      have hji : j ≠ i := fun h => hiS (h ▸ hjS)
      have hjΓ : j ∈ Γ i := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
        fun hd => Finset.disjoint_left.mp hd hvi hvj⟩
      exact Finset.disjoint_left.mp hdisj hjS hjΓ
    have hdepS : DependsOnlyOn (avoidSet A S) US := by
      intro f g hfg
      simp only [avoidSet, mem_filter, mem_univ, true_and]
      refine forall₂_congr fun j hjS => not_congr ?_
      exact hdep j f g fun v hv => hfg v (Finset.mem_biUnion.mpr ⟨j, hjS, hv⟩)
    exact le_of_eq (finPr_inter_of_disjoint_supp hn_pos (A i) (avoidSet A S) (supp i) US (hdep i) hdepS hdisj_U)
  -- Event probability upper bounds
  have hpr_V : ∀ p : IV, finPr (A (Sum.inl p)) = 1 / (n : ℝ) := by
    intro ⟨⟨u, v⟩, hlt⟩
    have huv : u ≠ v := Fin.ne_of_lt hlt
    let Rest := {x : Fin k // x ≠ u}
    have hRest : Fintype.card Rest = k - 1 := by
      rw [Fintype.card_subtype, show (Finset.univ.filter (fun x : Fin k => x ≠ u)) = Finset.univ.erase u by
        ext x; simp, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    have hcard : (A (Sum.inl ⟨(u, v), hlt⟩)).card = n ^ (k - 1) := by
      have : (A (Sum.inl ⟨(u, v), hlt⟩)).card = (Finset.univ : Finset (Rest → Fin n)).card :=
        Finset.card_bij (fun f _ (x : Rest) => f x.1)
          (fun _ _ => Finset.mem_univ _)
          (fun f1 h1 f2 h2 heq => by
            have e1 := (Finset.mem_filter.mp h1).2
            have e2 := (Finset.mem_filter.mp h2).2
            funext x; by_cases hxu : x = u
            · subst hxu; rw [e1, e2]; exact congrFun heq ⟨v, huv.symm⟩
            · exact congrFun heq ⟨x, hxu⟩)
          (fun g _ => ⟨fun x => if h : x = u then g ⟨v, huv.symm⟩ else g ⟨x, h⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [huv.symm]⟩,
            by funext ⟨x, hx⟩; simp [hx]⟩)
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hRest]
    unfold finPr
    rw [hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hk_eq : n ^ k = n ^ (k - 1) * n := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hk_eq]; push_cast
    have h1 : (0 : ℝ) < (n : ℝ) ^ (k - 1) := pow_pos hn_pos_R _
    rw [div_eq_div_iff (ne_of_gt (mul_pos h1 hn_pos_R)) (ne_of_gt hn_pos_R)]; ring
  have hpr_E : ∀ q : IE, finPr (A (Sum.inr q)) ≤ 1 / (m : ℝ) := by
    intro ⟨⟨e1, e2⟩, he1, he2, hlt⟩
    have hne_e : e1 ≠ e2 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have ho1 : s(e1.out.1, e1.out.2) = e1 := Quot.out_eq e1
    have ho2 : s(e2.out.1, e2.out.2) = e2 := Quot.out_eq e2
    have h1adj : C.Adj e1.out.1 e1.out.2 := SimpleGraph.mem_edgeFinset.mp (ho1.symm ▸ he1)
    have h2adj : C.Adj e2.out.1 e2.out.2 := SimpleGraph.mem_edgeFinset.mp (ho2.symm ▸ he2)
    have hc_le := card_fun_color_coll_le c e1.out.1 e1.out.2 e2.out.1 e2.out.2
      (C.ne_of_adj h1adj) (C.ne_of_adj h2adj) (by rw [ho1, ho2]; exact hne_e)
    unfold finPr
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hk_eq : n ^ k = n ^ (k - 2) * n ^ 2 := by
      conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
    have hle1 : ((A (Sum.inr ⟨(e1, e2), he1, he2, hlt⟩)).card : ℝ) / ((n ^ k : ℕ) : ℝ) ≤
        ((m * n ^ (k - 2) * t ^ 2 : ℕ) : ℝ) / ((n ^ k : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc_le) (by positivity)
    refine le_trans hle1 ?_
    rw [hk_eq]; push_cast
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ (k - 2) := pow_pos hn_pos_R _
    rw [div_le_div_iff₀ (mul_pos hn2_pos (pow_pos hn_pos_R 2)) hm_pos]
    have hnR : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
    have hsq : ((m : ℝ) * (t : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by rw [hnR]; nlinarith
    have := mul_le_mul_of_nonneg_left hsq (le_of_lt hn2_pos)
    nlinarith
  -- Dependency degree bounds
  have hsupp_card : ∀ i : I, (supp i).card ≤ 4 := by
    intro i; cases i with
    | inl p =>
      dsimp [supp]
      exact le_trans (Finset.card_insert_le _ _) (by simp)
    | inr q =>
      dsimp [supp]
      have := Finset.card_insert_le q.1.1.out.1 {q.1.1.out.2, q.1.2.out.1, q.1.2.out.2}
      have := Finset.card_insert_le q.1.1.out.2 {q.1.2.out.1, q.1.2.out.2}
      have := Finset.card_insert_le q.1.2.out.1 {q.1.2.out.2}
      simp at *; omega
  have hdeg_IV : ∀ i : I, ((Γ i).filter (fun j => j.isLeft)).card ≤ 4 * (k - 1) := by
    intro i
    let BadV := (supp i).biUnion (fun v => (Finset.univ.erase v).image (fun w => (min v w, max v w)))
    have hsub : (Γ i).filter (fun j => j.isLeft) ⊆
        Finset.univ.filter (fun j : I => match j with
          | Sum.inl p => (p.1.1, p.1.2) ∈ BadV
          | Sum.inr _ => False) := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjΓ, hjl⟩
      cases j with
      | inr _ => simp at hjl
      | inl p =>
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hnd := (Finset.mem_filter.mp hjΓ).2
        have ⟨v, hvS, hvP⟩ : ∃ v ∈ supp i, v ∈ ({p.1.1, p.1.2} : Finset (Fin k)) := by
          by_contra h; push Not at h
          exact hnd (Finset.disjoint_left.mpr h)
        rcases Finset.mem_insert.mp hvP with rfl | h2
        · refine Finset.mem_biUnion.mpr ⟨p.1.1, hvS, Finset.mem_image.mpr
            ⟨p.1.2, Finset.mem_erase.mpr ⟨(Fin.ne_of_lt p.2).symm, Finset.mem_univ _⟩,
             Prod.ext (min_eq_left (le_of_lt p.2)) (max_eq_right (le_of_lt p.2))⟩⟩
        · rw [Finset.mem_singleton.mp h2] at hvS
          refine Finset.mem_biUnion.mpr ⟨p.1.2, hvS, Finset.mem_image.mpr
            ⟨p.1.1, Finset.mem_erase.mpr ⟨Fin.ne_of_lt p.2, Finset.mem_univ _⟩,
             Prod.ext (min_eq_right (le_of_lt p.2)) (max_eq_left (le_of_lt p.2))⟩⟩
    have hcard_map : ((Finset.univ.filter (fun j : I => match j with
        | Sum.inl p => (p.1.1, p.1.2) ∈ BadV
        | Sum.inr _ => False))).card ≤ BadV.card :=
      Finset.card_le_card_of_injOn (fun j => match j with
        | Sum.inl p => (p.1.1, p.1.2)
        | Sum.inr _ => (⟨0, by omega⟩, ⟨0, by omega⟩))
        (fun j hj => by cases j with
          | inl p => exact (Finset.mem_filter.mp hj).2
          | inr _ => exact (Finset.mem_filter.mp hj).2.elim)
        (fun j1 h1 j2 h2 heq => by
          cases j1 with
          | inr _ => exact (Finset.mem_filter.mp h1).2.elim
          | inl p1 => cases j2 with
            | inr _ => exact (Finset.mem_filter.mp h2).2.elim
            | inl p2 => exact congrArg Sum.inl (Subtype.ext heq))
    have hBV : BadV.card ≤ 4 * (k - 1) := by
      calc BadV.card
          ≤ ∑ v ∈ supp i, ((Finset.univ.erase v).image (fun w => (min v w, max v w))).card := Finset.card_biUnion_le
        _ ≤ ∑ v ∈ supp i, (Finset.univ.erase v).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = (supp i).card * (k - 1) := by simp [Finset.card_erase_of_mem]
        _ ≤ 4 * (k - 1) := Nat.mul_le_mul_right _ (hsupp_card i)
    exact le_trans (Finset.card_le_card hsub) (le_trans hcard_map hBV)
  let D : ℕ := (4 * Δ - 2) * (e - 1)
  have hdeg_IE : ∀ i : I, ((Γ i).filter (fun j => !j.isLeft)).card ≤ D := by
    intro i
    -- Touching edges of supp i have card ≤ 4*Δ - 2
    let Touch : Finset (Sym2 (Fin k)) := C.edgeFinset.filter (fun f => ∃ v ∈ supp i, v ∈ f)
    have hTouch_le : Touch.card ≤ 4 * Δ - 2 := by
      cases i with
      | inl p =>
        have hsub : Touch ⊆ (supp (Sum.inl p)).biUnion (fun v => (C.neighborFinset v).image (fun w => s(v, w))) := by
          intro f hf
          rcases (Finset.mem_filter.mp hf).2 with ⟨v, hvS, hvf⟩
          have hfE := (Finset.mem_filter.mp hf).1
          have ho : s(f.out.1, f.out.2) = f := Quot.out_eq f
          have hadj : C.Adj f.out.1 f.out.2 := SimpleGraph.mem_edgeFinset.mp (ho.symm ▸ hfE)
          rcases Sym2.mem_iff.mp (ho ▸ hvf) with h | h
          · exact Finset.mem_biUnion.mpr ⟨v, hvS, Finset.mem_image.mpr
              ⟨f.out.2, (SimpleGraph.mem_neighborFinset C v _).mpr (by rwa [h]), by rw [h]; exact ho⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨v, hvS, Finset.mem_image.mpr
              ⟨f.out.1, (SimpleGraph.mem_neighborFinset C v _).mpr (by rw [h]; exact hadj.symm), by rw [h, Sym2.eq_swap]; exact ho⟩⟩
        calc Touch.card
            ≤ ∑ v ∈ supp (Sum.inl p), ((C.neighborFinset v).image (fun w => s(v, w))).card :=
                le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
          _ ≤ ∑ v ∈ supp (Sum.inl p), (C.neighborFinset v).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ ≤ ∑ _v ∈ supp (Sum.inl p), Δ := Finset.sum_le_sum fun v _ => hdeg v
          _ = (supp (Sum.inl p)).card * Δ := by simp
          _ ≤ 2 * Δ := Nat.mul_le_mul_right Δ (le_trans (Finset.card_insert_le _ _) (by simp))
          _ ≤ 4 * Δ - 2 := by omega
      | inr q =>
        -- Both q.1.1 and q.1.2 are distinct edges with BOTH endpoints in supp (Sum.inr q),
        -- so double-counting (v, f) with v ∈ supp, f ∈ Touch, v ∈ f gives Touch.card + 2 ≤ 4 * Δ!
        let Inc : Finset (Fin k × Sym2 (Fin k)) :=
          Touch.biUnion (fun f => (supp (Sum.inr q)).filter (fun v => v ∈ f) |>.image (fun v => (v, f)))
        have hInc_lb : Touch.card + 2 ≤ Inc.card := by
          have hterm : ∀ f ∈ Touch,
              (if f = q.1.1 ∨ f = q.1.2 then 2 else 1) ≤
              (((supp (Sum.inr q)).filter (fun v => v ∈ f)).image (fun v => (v, f))).card := by
            intro f hf
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
            by_cases hq12 : f = q.1.1 ∨ f = q.1.2
            · rw [if_pos hq12]
              have ho : s(f.out.1, f.out.2) = f := Quot.out_eq f
              have hadj : C.Adj f.out.1 f.out.2 := SimpleGraph.mem_edgeFinset.mp (ho.symm ▸ (Finset.mem_filter.mp hf).1)
              have hpair : ({f.out.1, f.out.2} : Finset (Fin k)) ⊆ (supp (Sum.inr q)).filter (fun v => v ∈ f) := by
                intro v hv
                rcases Finset.mem_insert.mp hv with rfl | h2
                · refine Finset.mem_filter.mpr ⟨?_, out_fst_mem f⟩
                  rcases hq12 with rfl | rfl <;> simp [supp]
                · rw [Finset.mem_singleton.mp h2]
                  refine Finset.mem_filter.mpr ⟨?_, out_snd_mem f⟩
                  rcases hq12 with rfl | rfl <;> simp [supp]
              calc 2 = ({f.out.1, f.out.2} : Finset (Fin k)).card := (Finset.card_pair (C.ne_of_adj hadj)).symm
                _ ≤ _ := Finset.card_le_card hpair
            · rw [if_neg hq12]
              rcases (Finset.mem_filter.mp hf).2 with ⟨v, hvS, hvf⟩
              exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, hvf⟩⟩
          have hq1_T : q.1.1 ∈ Touch := Finset.mem_filter.mpr ⟨q.2.1, q.1.1.out.1, by simp [supp], out_fst_mem q.1.1⟩
          have hq2_T : q.1.2 ∈ Touch := Finset.mem_filter.mpr ⟨q.2.2.1, q.1.2.out.1, by simp [supp], out_fst_mem q.1.2⟩
          have hq12_ne : q.1.1 ≠ q.1.2 := fun h => by
            have hlt := q.2.2.2; rw [h] at hlt; exact lt_irrefl _ hlt
          have hsum_lb : Touch.card + 2 ≤ ∑ f ∈ Touch, (if f = q.1.1 ∨ f = q.1.2 then 2 else 1) := by
            have hpt : ∀ f ∈ Touch, (if f = q.1.1 ∨ f = q.1.2 then 2 else 1) =
                1 + (if f = q.1.1 ∨ f = q.1.2 then 1 else 0) := fun f _ => by split_ifs <;> rfl
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
              ← Finset.card_filter]
            have hsub2 : ({q.1.1, q.1.2} : Finset (Sym2 (Fin k))) ⊆ Touch.filter (fun f => f = q.1.1 ∨ f = q.1.2) := by
              intro f hf; rcases Finset.mem_insert.mp hf with rfl | h2
              · exact Finset.mem_filter.mpr ⟨hq1_T, Or.inl rfl⟩
              · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_filter.mpr ⟨hq2_T, Or.inr rfl⟩
            have : 2 ≤ (Touch.filter (fun f => f = q.1.1 ∨ f = q.1.2)).card := by
              calc 2 = ({q.1.1, q.1.2} : Finset _).card := (Finset.card_pair hq12_ne).symm
                _ ≤ _ := Finset.card_le_card hsub2
            omega
          have hdisj_T : (Touch : Set (Sym2 (Fin k))).PairwiseDisjoint
              (fun f => ((supp (Sum.inr q)).filter (fun v => v ∈ f)).image (fun v => (v, f))) := by
            intro f₁ _ f₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
            rcases Finset.mem_image.mp h1 with ⟨_, _, e1⟩
            rcases Finset.mem_image.mp h2 with ⟨_, _, e2⟩
            exact hne (Prod.mk.inj (e1.trans e2.symm)).2
          rw [Finset.card_biUnion hdisj_T]
          exact le_trans hsum_lb (Finset.sum_le_sum hterm)
        have hInc_ub : Inc.card ≤ 4 * Δ := by
          have hsub : Inc ⊆ (supp (Sum.inr q)).biUnion (fun v =>
              (C.neighborFinset v).image (fun w => (v, s(v, w)))) := by
            intro ⟨v, f⟩ hvf
            rcases Finset.mem_biUnion.mp hvf with ⟨f', hf', hmem⟩
            rcases Finset.mem_image.mp hmem with ⟨v', hv', heq⟩
            rcases Prod.mk.inj heq with ⟨hveq, hfeq⟩
            subst hveq; subst hfeq
            rcases Finset.mem_filter.mp hv' with ⟨hvS, hv_in_f⟩
            have ho : s(f'.out.1, f'.out.2) = f' := Quot.out_eq f'
            have hadj : C.Adj f'.out.1 f'.out.2 :=
              SimpleGraph.mem_edgeFinset.mp (ho.symm ▸ (Finset.mem_filter.mp hf').1)
            rcases Sym2.mem_iff.mp (ho ▸ hv_in_f) with h | h
            · exact Finset.mem_biUnion.mpr ⟨v', hvS, Finset.mem_image.mpr
                ⟨f'.out.2, (SimpleGraph.mem_neighborFinset C v' _).mpr (by rwa [h]), by rw [h, ho]⟩⟩
            · exact Finset.mem_biUnion.mpr ⟨v', hvS, Finset.mem_image.mpr
                ⟨f'.out.1, (SimpleGraph.mem_neighborFinset C v' _).mpr (by rw [h]; exact hadj.symm), by rw [h, Sym2.eq_swap, ho]⟩⟩
          calc Inc.card
              ≤ ∑ v ∈ supp (Sum.inr q), ((C.neighborFinset v).image (fun w => (v, s(v, w)))).card :=
                  le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
            _ ≤ ∑ v ∈ supp (Sum.inr q), (C.neighborFinset v).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
            _ ≤ ∑ _v ∈ supp (Sum.inr q), Δ := Finset.sum_le_sum fun v _ => hdeg v
            _ = (supp (Sum.inr q)).card * Δ := by simp
            _ ≤ 4 * Δ := Nat.mul_le_mul_right Δ (hsupp_card (Sum.inr q))
        omega
    -- Each edge-pair event touching supp i contains at least one edge f ∈ Touch and a distinct edge g ∈ E \ {f}
    let BadE : Finset (Sym2 (Fin k) × Sym2 (Fin k)) :=
      Touch.biUnion (fun f => (C.edgeFinset.erase f).image (fun g =>
        if ordE f < ordE g then (f, g) else (g, f)))
    have hcard_le : ((Γ i).filter (fun j => !j.isLeft)).card ≤ BadE.card :=
      Finset.card_le_card_of_injOn (fun j => match j with
        | Sum.inl _ => (s(⟨0, by omega⟩, ⟨0, by omega⟩), s(⟨0, by omega⟩, ⟨0, by omega⟩))
        | Sum.inr q => q.1)
        (fun j hj => by
          rcases Finset.mem_filter.mp hj with ⟨hjΓ, hnr⟩
          cases j with
          | inl _ => simp at hnr
          | inr q =>
            have hnd := (Finset.mem_filter.mp hjΓ).2
            have ⟨v, hvS, hvQ⟩ : ∃ v ∈ supp i, v ∈ ({q.1.1.out.1, q.1.1.out.2, q.1.2.out.1, q.1.2.out.2} : Finset (Fin k)) := by
              by_contra h; push Not at h
              exact hnd (Finset.disjoint_left.mpr h)
            have hlt : ordE q.1.1 < ordE q.1.2 := q.2.2.2
            have hne12 : q.1.1 ≠ q.1.2 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
            simp only [mem_insert, mem_singleton] at hvQ
            rcases hvQ with rfl | rfl | rfl | rfl
            · exact Finset.mem_biUnion.mpr ⟨q.1.1, Finset.mem_filter.mpr ⟨q.2.1, _, hvS, out_fst_mem _⟩,
                Finset.mem_image.mpr ⟨q.1.2, Finset.mem_erase.mpr ⟨hne12.symm, q.2.2.1⟩, if_pos hlt⟩⟩
            · exact Finset.mem_biUnion.mpr ⟨q.1.1, Finset.mem_filter.mpr ⟨q.2.1, _, hvS, out_snd_mem _⟩,
                Finset.mem_image.mpr ⟨q.1.2, Finset.mem_erase.mpr ⟨hne12.symm, q.2.2.1⟩, if_pos hlt⟩⟩
            · exact Finset.mem_biUnion.mpr ⟨q.1.2, Finset.mem_filter.mpr ⟨q.2.2.1, _, hvS, out_fst_mem _⟩,
                Finset.mem_image.mpr ⟨q.1.1, Finset.mem_erase.mpr ⟨hne12, q.2.1⟩, if_neg (not_lt.mpr (le_of_lt hlt))⟩⟩
            · exact Finset.mem_biUnion.mpr ⟨q.1.2, Finset.mem_filter.mpr ⟨q.2.2.1, _, hvS, out_snd_mem _⟩,
                Finset.mem_image.mpr ⟨q.1.1, Finset.mem_erase.mpr ⟨hne12, q.2.1⟩, if_neg (not_lt.mpr (le_of_lt hlt))⟩⟩)
        (fun j1 h1 j2 h2 heq => by
          cases j1 with
          | inl _ => simp at h1
          | inr q1 => cases j2 with
            | inl _ => simp at h2
            | inr q2 => exact congrArg Sum.inr (Subtype.ext heq))
    have hBE_le : BadE.card ≤ D := by
      calc BadE.card
          ≤ ∑ f ∈ Touch, ((C.edgeFinset.erase f).image (fun g =>
              if ordE f < ordE g then (f, g) else (g, f))).card := Finset.card_biUnion_le
        _ ≤ ∑ f ∈ Touch, (C.edgeFinset.erase f).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = Touch.card * (e - 1) := by
            have : ∀ f ∈ Touch, (C.edgeFinset.erase f).card = e - 1 := fun f hf =>
              Finset.card_erase_of_mem (Finset.mem_filter.mp hf).1
            rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
        _ ≤ (4 * Δ - 2) * (e - 1) := Nat.mul_le_mul_right _ hTouch_le
    exact le_trans hcard_le hBE_le
  -- LLL weights x_V = 4 / n, x_E = 1 / (D + 1)
  let xV : ℝ := 4 / (n : ℝ)
  let xE : ℝ := 1 / ((D : ℝ) + 1)
  let x : I → ℝ := fun i => match i with | Sum.inl _ => xV | Sum.inr _ => xE
  have hn_big : 16 * k * m < n := by
    have : 16 * k * m ≤ m * t := by rw [mul_comm (16 * k) m]; exact Nat.mul_le_mul_left m ht16
    omega
  have hxV_lt1 : xV < 1 := by
    dsimp [xV]; rw [div_lt_one hn_pos_R]
    have : 4 < n := by have := Nat.mul_pos (by omega : 0 < 16 * k) (by omega : 0 < m); nlinarith
    exact_mod_cast this
  -- Handle e = 1 directly before invoking LLL (zero bad edge-pair events!)
  by_cases he1 : e = 1
  · rcases Finset.card_eq_one.mp he1 with ⟨ep, hep⟩
    have hn_ge_k : k ≤ n := by nlinarith
    let f : Fin k ↪ Fin n := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hn_ge_k⟩,
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    refine ⟨f, fun u1 v1 u2 v2 h1 h2 _ => ?_⟩
    have m1 : s(u1, v1) ∈ ({ep} : Finset _) := hep ▸ SimpleGraph.mem_edgeFinset.mpr h1
    have m2 : s(u2, v2) ∈ ({ep} : Finset _) := hep ▸ SimpleGraph.mem_edgeFinset.mpr h2
    exact (Finset.mem_singleton.mp m1).trans (Finset.mem_singleton.mp m2).symm
  have hD_pos : 0 < D := Nat.mul_pos (by omega) (by omega)
  have hxE_lt1 : xE < 1 := by
    dsimp [xE]; rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < D + 1)
  have hx : ∀ i : I, 0 ≤ x i ∧ x i < 1 := fun i => by
    cases i with
    | inl _ => exact ⟨by dsimp [x, xV]; positivity, hxV_lt1⟩
    | inr _ => exact ⟨by dsimp [x, xE]; positivity, hxE_lt1⟩
  -- Shared product lower bound: ∏ j ∈ Γ i, (1 - x j) ≥ (1 - xE)^D * (1 - xV)^(4*(k-1))
  have hprod_lb : ∀ i : I,
      (1 - xE) ^ D * (1 - xV) ^ (4 * (k - 1)) ≤ ∏ j ∈ Γ i, (1 - x j) := by
    intro i
    let GL := (Γ i).filter (fun j => j.isLeft)
    let GR := (Γ i).filter (fun j => !j.isLeft)
    have hdisj : Disjoint GL GR := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
      simp_all
    have hun : Γ i = GL ∪ GR := by
      ext j; simp only [GL, GR, mem_union, mem_filter]
      by_cases h : j.isLeft <;> simp [h]
    rw [hun, Finset.prod_union hdisj]
    have hpL : (1 - xV) ^ (4 * (k - 1)) ≤ ∏ j ∈ GL, (1 - x j) := by
      have : ∀ j ∈ GL, 1 - x j = 1 - xV := fun j hj => by
        cases j with | inl _ => rfl | inr _ => simp [GL] at hj
      rw [Finset.prod_congr rfl this, Finset.prod_const]
      exact pow_le_pow_of_le_one (by linarith) (by dsimp [xV]; linarith [show 0 ≤ xV by dsimp [xV]; positivity])
        (hdeg_IV i)
    have hpR : (1 - xE) ^ D ≤ ∏ j ∈ GR, (1 - x j) := by
      have : ∀ j ∈ GR, 1 - x j = 1 - xE := fun j hj => by
        cases j with | inl _ => simp [GR] at hj | inr _ => rfl
      rw [Finset.prod_congr rfl this, Finset.prod_const]
      exact pow_le_pow_of_le_one (by linarith) (by dsimp [xE]; linarith [show 0 ≤ xE by dsimp [xE]; positivity])
        (hdeg_IE i)
    rw [mul_comm]
    exact mul_le_mul hpL hpR (pow_nonneg (by linarith) _) (Finset.prod_nonneg fun j _ => by linarith [(hx j).2])
  -- Key analytic bounds: (1 - xE)^D ≥ exp(-1) and (1 - xV)^(4*(k-1)) ≥ 1 - 16*(k-1)/n
  have hexp_lb : (Real.exp 1)⁻¹ ≤ (1 - xE) ^ D := by
    have hD_R : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have h1 : 1 + 1 / (D : ℝ) ≤ Real.exp (1 / (D : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (D : ℝ))]
    have hpow : (1 + 1 / (D : ℝ)) ^ D ≤ (Real.exp (1 / (D : ℝ))) ^ D :=
      pow_le_pow_left₀ (by positivity) h1 D
    rw [← Real.exp_nat_mul, show (D : ℝ) * (1 / (D : ℝ)) = 1 by field_simp] at hpow
    have hinv : (Real.exp 1)⁻¹ ≤ ((1 + 1 / (D : ℝ)) ^ D)⁻¹ := inv_anti₀ (by positivity) hpow
    have heq : (1 - xE) ^ D = ((1 + 1 / (D : ℝ)) ^ D)⁻¹ := by
      rw [← inv_pow]; congr 1; dsimp [xE]
      field_simp; ring
    rwa [heq]
  have hbern : 1 - 16 * ((k - 1 : ℕ) : ℝ) / (n : ℝ) ≤ (1 - xV) ^ (4 * (k - 1)) := by
    have hpow : ∀ r : ℕ, 1 - (r : ℝ) * xV ≤ (1 - xV) ^ r := by
      intro r; induction r with
      | zero => simp
      | succ r ihr =>
        rw [pow_succ, Nat.cast_succ]
        have h0 : 0 ≤ xV := by dsimp [xV]; positivity
        have h1 : 0 ≤ 1 - xV := by linarith [hxV_lt1]
        have hsq : 0 ≤ (r : ℝ) * xV ^ 2 := by positivity
        nlinarith
    have h := hpow (4 * (k - 1))
    dsimp [xV] at h ⊢
    push_cast at h
    convert h using 2; ring
  have hcond : ∀ i : I, finPr (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j) := by
    intro i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hprod_lb i) (hx i).1)
    cases i with
    | inl p =>
      rw [hpr_V p]; dsimp [x, xV]
      have h16k_n : 16 * ((k - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hn_pos_R (by norm_num)]
        have h64 : 64 * (k - 1) ≤ n := by
          have : 64 * k ≤ 16 * k * 5 := by omega
          have : 16 * k * 5 ≤ 16 * k * m := Nat.mul_le_mul_left _ hm_ge5
          omega
        exact_mod_cast (by linarith : (16 * (k - 1) : ℕ) * 4 ≤ 1 * n)
      have hprod_ge : (3 / 4 : ℝ) * (Real.exp 1)⁻¹ ≤ (1 - xE) ^ D * (1 - 4 / (n : ℝ)) ^ (4 * (k - 1)) := by
        have hv_lb : (3 / 4 : ℝ) ≤ (1 - 4 / (n : ℝ)) ^ (4 * (k - 1)) := by linarith
        rw [mul_comm]
        exact mul_le_mul hexp_lb hv_lb (by norm_num) (pow_nonneg (by linarith [hxE_lt1]) _)
      have h4e : (1 : ℝ) ≤ 4 * ((3 / 4 : ℝ) * (Real.exp 1)⁻¹) := by
        have : (Real.exp 1)⁻¹ > 1 / 3 := by
          rw [gt_iff_lt, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]; linarith
        linarith
      calc 1 / (n : ℝ)
          ≤ (4 * ((3 / 4 : ℝ) * (Real.exp 1)⁻¹)) / (n : ℝ) := div_le_div_of_nonneg_right h4e (le_of_lt hn_pos_R)
        _ = 4 / (n : ℝ) * ((3 / 4 : ℝ) * (Real.exp 1)⁻¹) := by ring
        _ ≤ 4 / (n : ℝ) * ((1 - xE) ^ D * (1 - 4 / (n : ℝ)) ^ (4 * (k - 1))) :=
            mul_le_mul_of_nonneg_left hprod_ge (by positivity)
    | inr q =>
      refine le_trans (hpr_E q) ?_
      exact lll_edge_cond_arith D e m n k Δ t he hΔ hk hD_pos rfl hm hn ht16
  -- Apply finite-Finset Asymmetric LLL!
  rcases finset_asymmetric_lll hΩ_pos A Γ x hx hind hcond with ⟨f, havoid⟩
  have hfinj : Function.Injective f := by
    intro u v huv
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact havoid (Sum.inl ⟨(u, v), hlt⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
    · exact havoid (Sum.inl ⟨(v, u), hgt⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm⟩)
  refine ⟨⟨f, hfinj⟩, fun u1 v1 u2 v2 h1 h2 hc => ?_⟩
  by_contra hne_e
  let e1 : Sym2 (Fin k) := s(u1, v1)
  let e2 : Sym2 (Fin k) := s(u2, v2)
  have he1 : e1 ∈ C.edgeFinset := SimpleGraph.mem_edgeFinset.mpr h1
  have he2 : e2 ∈ C.edgeFinset := SimpleGraph.mem_edgeFinset.mpr h2
  have hord_ne : ordE e1 ≠ ordE e2 := fun h => hne_e (ordE.injective h)
  have hcol_out : ∀ (a b : Fin k), c.color (f s(a, b).out.1) (f s(a, b).out.2) = c.color (f a) (f b) := by
    intro a b
    have hpair : s(a, b).out = (a, b) ∨ s(a, b).out = (b, a) := by
      have hp : s(s(a, b).out.1, s(a, b).out.2) = s(a, b) := Quot.out_eq s(a, b)
      rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
    rcases hpair with h | h
    · rw [h]
    · rw [h]; exact c.symm _ _
  have hne_out : ∀ (a b : Fin k), a ≠ b → f s(a, b).out.1 ≠ f s(a, b).out.2 := by
    intro a b hab
    apply hfinj.ne
    have hpair : s(a, b).out = (a, b) ∨ s(a, b).out = (b, a) := by
      have hp : s(s(a, b).out.1, s(a, b).out.2) = s(a, b) := Quot.out_eq s(a, b)
      rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
    rcases hpair with h | h
    · rw [h]; exact hab
    · rw [h]; exact hab.symm
  rcases lt_or_gt_of_ne hord_ne with hlt | hgt
  · exact havoid (Sum.inr ⟨(e1, e2), he1, he2, hlt⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hne_out u1 v1 (C.ne_of_adj h1), hne_out u2 v2 (C.ne_of_adj h2),
        (hcol_out u1 v1).trans (hc.trans (hcol_out u2 v2).symm)⟩)
  · exact havoid (Sum.inr ⟨(e2, e1), he2, he1, hgt⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hne_out u2 v2 (C.ne_of_adj h2), hne_out u1 v1 (C.ne_of_adj h1),
        (hcol_out u2 v2).trans (hc.symm.trans (hcol_out u1 v1).symm)⟩)

/-- **Clique `K_k` LLL Corollary (`O(k^3)`)**:
For all `k ≥ 3`, `m ≥ exp(1) * (4k - 6) * C(k, 2)`, and `t ≥ max 1 (16k)`,
every balanced `m`-coloring of `K_{mt+1}` contains a rainbow `K_k`. -/
theorem hasRainbow_clique_lll {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hk : 3 ≤ k)
    (hm : Real.exp 1 * ((4 * k - 6 : ℕ) : ℝ) * ((k * (k - 1) / 2 : ℕ) : ℝ) ≤ (m : ℝ))
    (ht : max 1 (16 * k) ≤ t) :
    HasRainbow c (⊤ : SimpleGraph (Fin k)) := by
  have hdeg : ∀ v : Fin k, ((⊤ : SimpleGraph (Fin k)).neighborFinset v).card ≤ k - 1 := by
    intro v
    have : (⊤ : SimpleGraph (Fin k)).neighborFinset v = Finset.univ.erase v := by
      ext w; simp [ne_comm]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hedge : (⊤ : SimpleGraph (Fin k)).edgeFinset.card = k * (k - 1) / 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]
  have he_pos : 1 ≤ (⊤ : SimpleGraph (Fin k)).edgeFinset.card := by
    rw [hedge]; have : 6 ≤ k * (k - 1) := Nat.mul_le_mul hk (by omega : 2 ≤ k - 1); omega
  have h4Δ : 4 * (k - 1) - 2 = 4 * k - 6 := by omega
  exact hasRainbow_of_lll c hn (⊤ : SimpleGraph (Fin k)) (by omega) (by omega) hdeg he_pos
    (by rwa [hedge, h4Δ]) ht

/-! ### 3. Pillar 3: Google DeepMind `formal-conjectures` (`811.lean`) Official Bridge -/

/-- Mirrored verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean`. -/
def FCIsRainbow {α V K : Type*} {H : SimpleGraph α} {G : SimpleGraph V}
    (f : H →g G) (C : G.EdgeLabeling K) : Prop :=
  Function.Injective (EdgeLabeling.pullback C f)

/-- Mirrored verbatim from `FormalConjectures/ErdosProblems/811.lean`. -/
def FCIsBalanced {n m : ℕ} (C : TopEdgeLabeling (Fin n) (Fin m)) : Prop :=
  ∀ (i : Fin m) (v : Fin n), ((C.labelGraph i).neighborSet v).ncard = (n - 1) / m

/-- Mirrored verbatim from `FormalConjectures/ErdosProblems/811.lean`. -/
def FCHasRainbowProperty {α : Type*} [Fintype α] (H : SimpleGraph α) : Prop :=
  ∀ᶠ n in Filter.atTop, n ≡ 1 [MOD H.edgeSet.ncard] →
    ∀ C : TopEdgeLabeling (Fin n) (Fin H.edgeSet.ncard), FCIsBalanced C →
      ∃ f : H.Copy ⊤, FCIsRainbow f.toHom C

/-- Convert a `FormalConjectures` balanced `TopEdgeLabeling` into our `BalancedColoring`. -/
def balancedColoringOfFC {n m t : ℕ} (hm : 0 < m) (hn : n = m * t + 1)
    (C : TopEdgeLabeling (Fin n) (Fin m)) (hbal : FCIsBalanced C) :
    BalancedColoring n m t where
  color u v := if h : u ≠ v then C.get u v h else ⟨0, hm⟩
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · simp only [h, Ne.symm h, ne_eq, not_false_eq_true, ↓reduceDIte]
      exact C.get_comm v u h
  deg_eq u col := by
    have hdiv : (n - 1) / m = t := by
      have : n - 1 = m * t := by omega
      rw [this, Nat.mul_div_right t hm]
    have hset : (Finset.univ.filter (fun v : Fin n => v ≠ u ∧ (if h : u ≠ v then C.get u v h else ⟨0, hm⟩) = col)) =
        ((C.labelGraph col).neighborSet u).toFinset := by
      ext v
      simp only [mem_filter, mem_univ, true_and, Set.mem_toFinset, SimpleGraph.mem_neighborSet,
        TopEdgeLabeling.labelGraph_adj]
      constructor
      · rintro ⟨hvu, hcol⟩
        refine ⟨hvu.symm, ?_⟩
        rw [dif_pos hvu.symm] at hcol
        exact hcol
      · rintro ⟨huv, hcol⟩
        refine ⟨huv.symm, ?_⟩
        rw [dif_pos huv]
        exact hcol
    rw [hset, ← Set.ncard_eq_toFinset_card', hbal col u, hdiv]

lemma balancedColoringOfFC_color_eq {n m t : ℕ} (hm : 0 < m) (hn : n = m * t + 1)
    (C : TopEdgeLabeling (Fin n) (Fin m)) (hbal : FCIsBalanced C)
    {u v : Fin n} (huv : u ≠ v) :
    (balancedColoringOfFC hm hn C hbal).color u v = C.get u v huv := by
  simp [balancedColoringOfFC, huv]

/-- Convert our `BalancedColoring` into a `FormalConjectures` `TopEdgeLabeling`. -/
def fcLabelingOfBalanced {n m t : ℕ} (c : BalancedColoring n m t) :
    TopEdgeLabeling (Fin n) (Fin m) :=
  EdgeLabeling.mk (fun u v _ => c.color u v) (fun u v _ => c.symm v u)

lemma fcLabelingOfBalanced_get {n m t : ℕ} (c : BalancedColoring n m t)
    {u v : Fin n} (huv : u ≠ v) :
    (fcLabelingOfBalanced c).get u v huv = c.color u v :=
  EdgeLabeling.get_mk _ _ u v huv

/-- Our `BalancedColoring n m t` induces an `FCIsBalanced` `TopEdgeLabeling`. -/
theorem fcIsBalanced_of_balancedColoring {n m t : ℕ} (c : BalancedColoring n m t)
    (hm : 0 < m) (hn : n = m * t + 1) :
    FCIsBalanced (fcLabelingOfBalanced c) := by
  intro col u
  have hdiv : (n - 1) / m = t := by
    have : n - 1 = m * t := by omega
    rw [this, Nat.mul_div_right t hm]
  rw [hdiv, Set.ncard_eq_toFinset_card']
  have hset : (((fcLabelingOfBalanced c).labelGraph col).neighborSet u).toFinset =
      Finset.univ.filter (fun v : Fin n => v ≠ u ∧ c.color u v = col) := by
    ext v
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj,
      fcLabelingOfBalanced_get, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨h, hc⟩ => ⟨h.symm, hc⟩, fun ⟨h, hc⟩ => ⟨h.symm, hc⟩⟩
  rw [hset]
  exact c.deg_eq u col

/-- Exact equivalence between `HasRainbow` and the `FormalConjectures` `Copy`/`FCIsRainbow` statement. -/
theorem hasRainbow_iff_fc_copy {n m t k : ℕ} (hm : 0 < m) (hn : n = m * t + 1)
    (C : TopEdgeLabeling (Fin n) (Fin m)) (hbal : FCIsBalanced C)
    (H : SimpleGraph (Fin k)) :
    HasRainbow (balancedColoringOfFC hm hn C hbal) H ↔ ∃ f : H.Copy ⊤, FCIsRainbow f.toHom C := by
  constructor
  · rintro ⟨f, hf⟩
    let cp : H.Copy ⊤ := {
      toHom := ⟨f, fun {u v} huv => f.injective.ne (H.ne_of_adj huv)⟩
      injective' := f.injective
    }
    refine ⟨cp, fun e1 e2 heq => ?_⟩
    rcases e1 with ⟨s1, hs1⟩
    rcases e2 with ⟨s2, hs2⟩
    have ho1 : s(s1.out.1, s1.out.2) = s1 := Quot.out_eq s1
    have ho2 : s(s2.out.1, s2.out.2) = s2 := Quot.out_eq s2
    have h1a : H.Adj s1.out.1 s1.out.2 := (SimpleGraph.mem_edgeSet H).mp (ho1.symm ▸ hs1)
    have h2a : H.Adj s2.out.1 s2.out.2 := (SimpleGraph.mem_edgeSet H).mp (ho2.symm ▸ hs2)
    have hcol : (balancedColoringOfFC hm hn C hbal).color (f s1.out.1) (f s1.out.2) =
        (balancedColoringOfFC hm hn C hbal).color (f s2.out.1) (f s2.out.2) := by
      rw [balancedColoringOfFC_color_eq hm hn C hbal (f.injective.ne (H.ne_of_adj h1a)),
          balancedColoringOfFC_color_eq hm hn C hbal (f.injective.ne (H.ne_of_adj h2a))]
      have h1_eq : C.get (f s1.out.1) (f s1.out.2) (f.injective.ne (H.ne_of_adj h1a)) =
          EdgeLabeling.pullback C cp.toHom ⟨s1, hs1⟩ := by
        simp only [EdgeLabeling.get_eq, EdgeLabeling.pullback_apply]
        have hm1 : cp.toHom.mapEdgeSet ⟨s1, hs1⟩ =
            ⟨s(f s1.out.1, f s1.out.2), f.injective.ne (H.ne_of_adj h1a)⟩ := by
          apply Subtype.ext
          change Sym2.map f s1 = s(f s1.out.1, f s1.out.2)
          exact (congrArg (Sym2.map f) ho1.symm).trans rfl
        rw [hm1]
      have h2_eq : C.get (f s2.out.1) (f s2.out.2) (f.injective.ne (H.ne_of_adj h2a)) =
          EdgeLabeling.pullback C cp.toHom ⟨s2, hs2⟩ := by
        simp only [EdgeLabeling.get_eq, EdgeLabeling.pullback_apply]
        have hm2 : cp.toHom.mapEdgeSet ⟨s2, hs2⟩ =
            ⟨s(f s2.out.1, f s2.out.2), f.injective.ne (H.ne_of_adj h2a)⟩ := by
          apply Subtype.ext
          change Sym2.map f s2 = s(f s2.out.1, f s2.out.2)
          exact (congrArg (Sym2.map f) ho2.symm).trans rfl
        rw [hm2]
      exact h1_eq.trans (heq.trans h2_eq.symm)
    have h12 : s(s1.out.1, s1.out.2) = s(s2.out.1, s2.out.2) := hf h1a h2a hcol
    exact Subtype.ext (ho1.symm.trans (h12.trans ho2))
  · rintro ⟨cp, hrain⟩
    refine ⟨⟨cp, cp.injective⟩, fun u1 v1 u2 v2 h1 h2 hcol => ?_⟩
    have hcol' : (balancedColoringOfFC hm hn C hbal).color (cp u1) (cp v1) =
        (balancedColoringOfFC hm hn C hbal).color (cp u2) (cp v2) := hcol
    rw [balancedColoringOfFC_color_eq hm hn C hbal (u := cp u1) (v := cp v1) (cp.injective.ne (H.ne_of_adj h1)),
        balancedColoringOfFC_color_eq hm hn C hbal (u := cp u2) (v := cp v2) (cp.injective.ne (H.ne_of_adj h2))] at hcol'
    have heq : EdgeLabeling.pullback C cp.toHom ⟨s(u1, v1), h1⟩ =
        EdgeLabeling.pullback C cp.toHom ⟨s(u2, v2), h2⟩ := by
      simp only [EdgeLabeling.pullback_apply, EdgeLabeling.get_eq] at hcol' ⊢
      have hm1 : cp.toHom.mapEdgeSet ⟨s(u1, v1), h1⟩ =
          ⟨s(cp u1, cp v1), cp.injective.ne (H.ne_of_adj h1)⟩ := rfl
      have hm2 : cp.toHom.mapEdgeSet ⟨s(u2, v2), h2⟩ =
          ⟨s(cp u2, cp v2), cp.injective.ne (H.ne_of_adj h2)⟩ := rfl
      rw [hm1, hm2]
      exact hcol'
    exact congrArg Subtype.val (hrain heq)

/-- **Exact Equivalence with Google DeepMind `formal-conjectures` (`811.lean`)**:
For every finite graph `H` on `Fin k` with `e(H) ≥ 1`, our `HasBalancedRainbowProperty H`
is logically equivalent to `FCHasRainbowProperty H`! -/
theorem hasBalancedRainbowProperty_iff_fc {k : ℕ} (H : SimpleGraph (Fin k))
    [DecidableRel H.Adj] (hne : 0 < H.edgeFinset.card) :
    HasBalancedRainbowProperty H ↔ FCHasRainbowProperty H := by
  have heq_m : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1
  constructor
  · rintro ⟨t₀, ht₀⟩
    rw [FCHasRainbowProperty, Filter.eventually_atTop]
    refine ⟨H.edgeFinset.card * (t₀ + 1) + 1, fun n hn hmod C hbal => ?_⟩
    have hm_pos : 0 < H.edgeFinset.card := hne
    have hmod' : n ≡ 1 [MOD H.edgeFinset.card] := heq_m ▸ hmod
    let t := (n - 1) / H.edgeFinset.card
    have hn_eq : n = H.edgeFinset.card * t + 1 := by
      have hge_m1 : H.edgeFinset.card + 1 ≤ n := by nlinarith
      by_cases hm1 : H.edgeFinset.card = 1
      · dsimp [t]; rw [hm1]; omega
      · have hm2 : 2 ≤ H.edgeFinset.card := by omega
        have h1 : n % H.edgeFinset.card = 1 := by
          change n % H.edgeFinset.card = 1 % H.edgeFinset.card at hmod'
          rwa [Nat.mod_eq_of_lt (by omega : 1 < H.edgeFinset.card)] at hmod'
        have hdm := Nat.div_add_mod (n - 1) H.edgeFinset.card
        have hmod_sub : (n - 1) % H.edgeFinset.card = 0 := by
          have : (n - 1) + 1 = n := by omega
          have hadd := congrArg (· % H.edgeFinset.card) this
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < H.edgeFinset.card), h1] at hadd
          have hltm := Nat.mod_lt (n - 1) (by omega : 0 < H.edgeFinset.card)
          by_contra hnz
          have hsum_le : (n - 1) % H.edgeFinset.card + 1 ≤ H.edgeFinset.card := by omega
          by_cases hsum_eq : (n - 1) % H.edgeFinset.card + 1 = H.edgeFinset.card
          · rw [hsum_eq, Nat.mod_self] at hadd; omega
          · rw [Nat.mod_eq_of_lt (by omega : (n - 1) % H.edgeFinset.card + 1 < H.edgeFinset.card)] at hadd
            omega
        have : n - 1 = H.edgeFinset.card * t := by dsimp [t]; omega
        omega
    have ht_ge : t₀ ≤ t := by nlinarith
    have heq_f : n = H.edgeFinset.card * t + 1 := hn_eq
    let C' : TopEdgeLabeling (Fin (H.edgeFinset.card * t + 1)) (Fin H.edgeFinset.card) :=
      fun e => Fin.cast heq_m (C ⟨e.1.map (Fin.cast heq_f.symm), by
        rcases e with ⟨s, hs⟩
        induction s using Sym2.ind with | _ a b =>
          simpa [SimpleGraph.top_adj] using hs⟩)
    have hbal' : FCIsBalanced C' := by
      intro i v
      let v' : Fin n := Fin.cast heq_f.symm v
      have hcard_eq : ((C'.labelGraph i).neighborSet v).ncard =
          ((C.labelGraph (Fin.cast heq_m.symm i)).neighborSet v').ncard := by
        refine Set.ncard_congr (fun w _ => Fin.cast heq_f.symm w) ?_ ?_ ?_
        · intro w hw
          rw [SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj] at hw ⊢
          rcases hw with ⟨hvw, hc⟩
          refine ⟨fun h => hvw (Fin.cast_injective heq_f.symm h), ?_⟩
          rw [EdgeLabeling.get_eq] at hc ⊢
          dsimp only [C'] at hc
          have := congrArg (Fin.cast heq_m.symm) hc
          simpa [v'] using this
        · intro w₁ w₂ _ _ h; exact Fin.cast_injective heq_f.symm h
        · intro w hw
          refine ⟨Fin.cast heq_f w, ?_, by simp⟩
          rw [SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj] at hw ⊢
          rcases hw with ⟨hvw, hc⟩
          refine ⟨fun h => hvw (by simpa [v'] using congrArg (Fin.cast heq_f.symm) h), ?_⟩
          rw [EdgeLabeling.get_eq] at hc ⊢
          dsimp only [C']
          have := congrArg (Fin.cast heq_m) hc
          simpa [v'] using this
      rw [hcard_eq, hbal, heq_m, heq_f]
    have hrain := ht₀ t ht_ge (balancedColoringOfFC hm_pos rfl C' hbal')
    rcases (hasRainbow_iff_fc_copy hm_pos rfl C' hbal' H).mp hrain with ⟨cp, hcp⟩
    let cp' : H.Copy ⊤ := {
      toHom := ⟨fun u => Fin.cast heq_f.symm (cp u), fun {u v} huv =>
        (Fin.cast_injective heq_f.symm).ne (cp.injective.ne (H.ne_of_adj huv))⟩
      injective' := (Fin.cast_injective heq_f.symm).comp cp.injective
    }
    refine ⟨cp', fun e1 e2 he => hcp ?_⟩
    rw [EdgeLabeling.pullback_apply, EdgeLabeling.pullback_apply] at he ⊢
    have hmap : ∀ (e : H.edgeSet),
        (cp'.toHom.mapEdgeSet e).1 = (cp.toHom.mapEdgeSet e).1.map (Fin.cast heq_f.symm) := by
      rintro ⟨s, hs⟩
      induction s using Sym2.ind with | _ a b => rfl
    dsimp only [C']
    have hsub1 : (⟨(cp.toHom.mapEdgeSet e1).1.map (Fin.cast heq_f.symm),
        by rw [← hmap e1]; exact (cp'.toHom.mapEdgeSet e1).2⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) =
        cp'.toHom.mapEdgeSet e1 := Subtype.ext (hmap e1).symm
    have hsub2 : (⟨(cp.toHom.mapEdgeSet e2).1.map (Fin.cast heq_f.symm),
        by rw [← hmap e2]; exact (cp'.toHom.mapEdgeSet e2).2⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) =
        cp'.toHom.mapEdgeSet e2 := Subtype.ext (hmap e2).symm
    exact congrArg (Fin.cast heq_m) (by rwa [hsub1, hsub2])
  · intro hfc
    rw [FCHasRainbowProperty, Filter.eventually_atTop] at hfc
    rcases hfc with ⟨N, hN⟩
    refine ⟨N, fun t ht c => ?_⟩
    let n := H.edgeFinset.card * t + 1
    have hn_ge : N ≤ n := by
      have : 1 * t ≤ H.edgeFinset.card * t := Nat.mul_le_mul_right t hne
      omega
    have hmod : n ≡ 1 [MOD H.edgeSet.ncard] := by
      rw [heq_m, Nat.ModEq]
      simp [n]
    let C : TopEdgeLabeling (Fin n) (Fin H.edgeSet.ncard) :=
      fun e => Fin.cast heq_m.symm (fcLabelingOfBalanced c e)
    have hbal : FCIsBalanced C := by
      intro i v
      have hlg : C.labelGraph i = (fcLabelingOfBalanced c).labelGraph (Fin.cast heq_m i) := by
        ext x y; rw [TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.labelGraph_adj]
        constructor
        · rintro ⟨h, hc⟩; refine ⟨h, ?_⟩
          rw [EdgeLabeling.get_eq] at hc ⊢
          dsimp only [C] at hc
          have := congrArg (Fin.cast heq_m) hc; simpa using this
        · rintro ⟨h, hc⟩; refine ⟨h, ?_⟩
          rw [EdgeLabeling.get_eq] at hc ⊢
          dsimp only [C]
          have := congrArg (Fin.cast heq_m.symm) hc; simpa using this
      rw [hlg, fcIsBalanced_of_balancedColoring c hne rfl, heq_m]
    rcases hN n hn_ge hmod C hbal with ⟨cp, hcp⟩
    refine ⟨⟨cp, cp.injective⟩, fun u1 v1 u2 v2 h1 h2 hc => ?_⟩
    have hc' : c.color (cp u1) (cp v1) = c.color (cp u2) (cp v2) := hc
    have heq : EdgeLabeling.pullback C cp.toHom ⟨s(u1, v1), h1⟩ =
        EdgeLabeling.pullback C cp.toHom ⟨s(u2, v2), h2⟩ := by
      rw [EdgeLabeling.pullback_apply, EdgeLabeling.pullback_apply]
      dsimp only [C]
      have hget1 : fcLabelingOfBalanced c (cp.toHom.mapEdgeSet ⟨s(u1, v1), h1⟩) = c.color (cp u1) (cp v1) :=
        fcLabelingOfBalanced_get c (cp.injective.ne (H.ne_of_adj h1))
      have hget2 : fcLabelingOfBalanced c (cp.toHom.mapEdgeSet ⟨s(u2, v2), h2⟩) = c.color (cp u2) (cp v2) :=
        fcLabelingOfBalanced_get c (cp.injective.ne (H.ne_of_adj h2))
      rw [hget1, hget2, hc']
    exact congrArg Subtype.val (hcp heq)

/-- Direct `FormalConjectures` signature corollary: `K_{2,r}` (`r ≥ 2, m ≥ 3r - 1, t ≥ 1`). -/
theorem fc_hasRainbow_K2r_zero_exc {n m t r : ℕ}
    (hn : n = m * t + 1) (hr : 2 ≤ r) (hm : 3 * r - 1 ≤ m) (ht : 1 ≤ t)
    (C : TopEdgeLabeling (Fin n) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : (graphK2r r).Copy ⊤, FCIsRainbow f.toHom C :=
  (hasRainbow_iff_fc_copy (by omega) hn C hbal (graphK2r r)).mp
    (hasRainbow_K2r_zero_exc (balancedColoringOfFC (by omega) hn C hbal) hn hr hm ht)

/-- Direct `FormalConjectures` signature corollary: Book `B_r` (`r ≥ 1, m ≥ 3r, t ≥ 1`). -/
theorem fc_hasRainbow_Book_Br_zero_exc {n m t r : ℕ}
    (hn : n = m * t + 1) (hr : 1 ≤ r) (hm : 3 * r ≤ m) (ht : 1 ≤ t)
    (C : TopEdgeLabeling (Fin n) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : (graphBook r).Copy ⊤, FCIsRainbow f.toHom C :=
  (hasRainbow_iff_fc_copy (by omega) hn C hbal (graphBook r)).mp
    (hasRainbow_Book_Br_zero_exc (balancedColoringOfFC (by omega) hn C hbal) hn hr hm ht)

/-- Direct `FormalConjectures` signature corollary: LLL bound for arbitrary graphs. -/
theorem fc_hasRainbow_of_lll {n m t k Δ : ℕ}
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 2 ≤ k) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : Fin k, (H.neighborFinset v).card ≤ Δ)
    (he : 1 ≤ H.edgeFinset.card)
    (hm : Real.exp 1 * ((4 * Δ - 2 : ℕ) : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ))
    (ht : max 1 (16 * k) ≤ t)
    (C : TopEdgeLabeling (Fin n) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : H.Copy ⊤, FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < Real.exp 1 * ((4 * Δ - 2 : ℕ) : ℝ) * (H.edgeFinset.card : ℝ) := by
      have h1 : 0 < 4 * Δ - 2 := by omega
      positivity
    exact_mod_cast (lt_of_lt_of_le this hm)
  exact (hasRainbow_iff_fc_copy hm_pos hn C hbal H).mp
    (hasRainbow_of_lll (balancedColoringOfFC hm_pos hn C hbal) hn H hk hΔ hdeg he hm ht)

end Erdos811.EndToEnd
