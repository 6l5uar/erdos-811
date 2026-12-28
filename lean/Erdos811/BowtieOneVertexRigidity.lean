/-
  BowtieOneVertexRigidity.lean — Pure-Kernel Lean 4.33.1 Formalization of ALL 6
  Zero-Exception (`t ≥ 1`) 1-Vertex Palette-Class Eliminations for Bowtie (`m = 6`).

  Covers:
    - Unconditional (`3/13` classes = `86/1,024` maximal complement-free families):
        1. `no_vertex_F11` (`orb = 6`,  RHS = `-5 t^2 - 30 t < 0`)
        2. `no_vertex_F08` (`orb = 20`, RHS = `-3 t < 0`)
        3. `no_vertex_F06` (`orb = 60`, RHS = `-5 t < 0`)
    - Under `M = 0` (`¬ HasMonoTri c`, `6/13` classes = `332/1,024` families):
        4. `no_vertex_F00_of_M0` (`orb = 180`, RHS = `-9 t < 0`)
        5. `no_vertex_F07_of_M0` (`orb = 60`,  Mantel, RHS = `-t^2 - 2 t < 0`)
        6. `no_vertex_F12_of_M0` (`orb = 6`,   Mantel, RHS = `-3 t^2 - 2 t < 0`)
    - Recoloring lift covering all `S_6`-permuted copies of all 6 classes (`332/1,024` families).
    - Universal 1-vertex Mantel lemma (`mantel_O_le : 2 * O c v a a k ≤ t * t`).
    - Universal complement-free palette lemma (`palette_complement_free`).

  Pure kernel: 0 `sorry`, 0 `native_decide`, 0 `maxHeartbeats`, standard axioms only.
-/
import Erdos811.BowtieWave3

namespace Erdos811.BowtieOneVertexRigidity

open Finset
open scoped BigOperators
open Erdos811 Erdos811.BowtieWave3

/-! ### Section 1: Neighborhoods, Ordered Edge Counts, and Exact Identities -/

/-- The color-`a` neighborhood of vertex `v` in a balanced 6-coloring of `K_{6t+1}`. -/
def N {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1)) (a : Fin 6) :
    Finset (Fin (6 * t + 1)) :=
  Finset.univ.filter (fun x => x ≠ v ∧ c.color v x = a)

/-- Ordered count of color-`k` edges from `N c v a` to `N c v b`. -/
def O {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1)) (a b k : Fin 6) : ℕ :=
  ((N c v a ×ˢ N c v b).filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 p.2 = k)).card

lemma card_N {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1)) (a : Fin 6) :
    (N c v a).card = t := by
  exact c.deg_eq v a

lemma mem_N {t : ℕ} {c : BalancedColoring (6 * t + 1) 6 t} {v x : Fin (6 * t + 1)} {a : Fin 6} :
    x ∈ N c v a ↔ x ≠ v ∧ c.color v x = a := by
  simp [N]

lemma disjoint_N {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    {a b : Fin 6} (hab : a ≠ b) : Disjoint (N c v a) (N c v b) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  rw [mem_N] at hxa hxb
  exact hab (hxa.2.symm.trans hxb.2)

lemma biUnion_N {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1)) :
    Finset.univ.biUnion (N c v) = Finset.univ.erase v := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase, mem_N]
  constructor
  · rintro ⟨a, hxv, _⟩; exact ⟨hxv, trivial⟩
  · rintro ⟨hxv, _⟩; exact ⟨c.color v x, hxv, rfl⟩

lemma O_symm {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (a b k : Fin 6) : O c v a b k = O c v b a k := by
  unfold O
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1.symm, ?_⟩
    rw [c.symm]; exact hp.2.2
  · rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · rintro ⟨y, x⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨(x, y), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1.symm, ?_⟩
    rw [c.symm]; exact hp.2.2

/-- Pair-sum identity for distinct neighborhoods: `∑ k, O(a, b, k) = t * t`. -/
lemma sum_O_pair_ne {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    {a b : Fin 6} (hab : a ≠ b) : ∑ k : Fin 6, O c v a b k = t * t := by
  unfold O
  have hpart :
      ∑ k : Fin 6, ((N c v a ×ˢ N c v b).filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 p.2 = k)).card =
      (N c v a ×ˢ N c v b).card := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6))
        (fun k => (N c v a ×ˢ N c v b).filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 p.2 = k)) := by
      intro k1 _ k2 _ hk
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact hk (hp1.2.2.symm.trans hp2.2.2)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨_, hxy, _⟩; exact hxy
    · rintro ⟨hxa, hyb⟩
      refine ⟨c.color x y, ⟨hxa, hyb⟩, ?_, rfl⟩
      intro heq
      subst heq
      exact Finset.disjoint_left.mp (disjoint_N c v hab) hxa hyb
  rw [hpart, Finset.card_product, card_N, card_N]

/-- Pair-sum identity inside a single neighborhood: `∑ k, O(a, a, k) = t * (t - 1)`. -/
lemma sum_O_pair_eq {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (a : Fin 6) : ∑ k : Fin 6, O c v a a k = t * (t - 1) := by
  unfold O
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6))
      (fun k => (N c v a ×ˢ N c v a).filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 p.2 = k)) := by
    intro k1 _ k2 _ hk
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    exact hk (hp1.2.2.symm.trans hp2.2.2)
  rw [← Finset.card_biUnion hdisj]
  have hset :
      (Finset.univ : Finset (Fin 6)).biUnion
        (fun k => (N c v a ×ˢ N c v a).filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 p.2 = k)) =
      (N c v a).offDiag := by
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro ⟨_, ⟨hx, hy⟩, hne, _⟩; exact ⟨hx, hy, hne⟩
    · rintro ⟨hx, hy, hne⟩; exact ⟨c.color x y, ⟨hx, hy⟩, hne, rfl⟩
  rw [hset, Finset.offDiag_card, card_N]
  cases t with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega

/-- Degree-sum identity: `∑ b, O(a, b, k) = ∑ x ∈ N_a, deg_k(x) - [k = a] * t`. -/
lemma sum_O_deg_eq_sum_card {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (a k : Fin 6) :
    ∑ b : Fin 6, O c v a b k =
      ∑ x ∈ N c v a, (Finset.univ.filter (fun y => y ≠ x ∧ y ≠ v ∧ c.color x y = k)).card := by
  unfold O
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6))
      (fun b => (N c v a ×ˢ N c v b).filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 p.2 = k)) := by
    intro b1 _ b2 _ hb
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
    exact Finset.disjoint_left.mp (disjoint_N c v hb) hp1.1.2 hp2.1.2
  rw [← Finset.card_biUnion hdisj]
  have hset :
      (Finset.univ : Finset (Fin 6)).biUnion
        (fun b => (N c v a ×ˢ N c v b).filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 p.2 = k)) =
      ((N c v a).sigma (fun x => Finset.univ.filter (fun y => y ≠ x ∧ y ≠ v ∧ c.color x y = k))).map
        ⟨fun s => (s.1, s.2), fun s1 s2 h => by
          cases s1; cases s2; simp only [Prod.mk.injEq] at h; simp [h.1, h.2]⟩ := by
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_product, Finset.mem_map, Finset.mem_sigma]
    constructor
    · rintro ⟨b, ⟨hxa, hyb⟩, hne, hcol⟩
      rw [mem_N] at hyb
      exact ⟨⟨x, y⟩, ⟨hxa, hne.symm, hyb.1, hcol⟩, rfl⟩
    · rintro ⟨⟨x', y'⟩, ⟨hxa, hne, hyv, hcol⟩, heq⟩
      change (x', y') = (x, y) at heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨c.color v y', ⟨hxa, mem_N.mpr ⟨hyv, rfl⟩⟩, hne.symm, hcol⟩
  rw [hset, Finset.card_map, Finset.card_sigma]

lemma sum_O_deg_ne {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    {a k : Fin 6} (hka : k ≠ a) : ∑ b : Fin 6, O c v a b k = t * t := by
  rw [sum_O_deg_eq_sum_card]
  have hterm : ∀ x ∈ N c v a,
      (Finset.univ.filter (fun y => y ≠ x ∧ y ≠ v ∧ c.color x y = k)).card = t := by
    intro x hx
    rw [mem_N] at hx
    have hset : Finset.univ.filter (fun y => y ≠ x ∧ y ≠ v ∧ c.color x y = k) =
        Finset.univ.filter (fun y => y ≠ x ∧ c.color x y = k) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine ⟨h1, ?_, h3⟩
        intro hyv
        subst hyv
        rw [c.symm, hx.2] at h3
        exact hka h3.symm
    rw [hset]
    exact c.deg_eq x k
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_N]

lemma sum_O_deg_eq {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (a : Fin 6) : ∑ b : Fin 6, O c v a b a = t * (t - 1) := by
  rw [sum_O_deg_eq_sum_card]
  have hterm : ∀ x ∈ N c v a,
      (Finset.univ.filter (fun y => y ≠ x ∧ y ≠ v ∧ c.color x y = a)).card = t - 1 := by
    intro x hx
    rw [mem_N] at hx
    have hmem : v ∈ Finset.univ.filter (fun y => y ≠ x ∧ c.color x y = a) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx.1.symm, by rw [c.symm]; exact hx.2⟩
    have hset : Finset.univ.filter (fun y => y ≠ x ∧ y ≠ v ∧ c.color x y = a) =
        (Finset.univ.filter (fun y => y ≠ x ∧ c.color x y = a)).erase v := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      tauto
    rw [hset, Finset.card_erase_of_mem hmem, c.deg_eq x a]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_N]

lemma O_mono_eq_zero {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (hM0 : ¬ HasMonoTri c) (a : Fin 6) : O c v a a a = 0 := by
  unfold O
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y⟩ hp ⟨hxy, hcol⟩
  rw [Finset.mem_product, mem_N, mem_N] at hp
  apply hM0
  exact ⟨v, x, y, hp.1.1.symm, hp.2.1.symm, hxy,
    hp.1.2.trans hp.2.2.symm, hp.1.2.trans hcol.symm⟩

/-! ### Section 2: Universal Pure-Kernel Mantel Lemma (`2 * O(a,a,k) ≤ t^2`) -/

/-- Under `M = 0`, the color-`k` subgraph inside `N c v a` is triangle-free, hence
    `2 * O c v a a k ≤ t * t` (Mantel's theorem, 20-line Cauchy-Schwarz proof). -/
lemma mantel_O_le {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (hM0 : ¬ HasMonoTri c) (a k : Fin 6) : 2 * O c v a a k ≤ t * t := by
  let S := N c v a
  let deg (x : Fin (6 * t + 1)) : ℕ := (S.filter (fun z => z ≠ x ∧ c.color x z = k)).card
  have hS_card : S.card = t := card_N c v a
  -- Step 1: ∑_{x ∈ S} deg x = O c v a a k
  have hsum_deg : ∑ x ∈ S, deg x = O c v a a k := by
    unfold O deg
    let E := S.sigma (fun x => S.filter (fun y => y ≠ x ∧ c.color x y = k))
    have hbij : E.card = ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 p.2 = k)).card := by
      refine Finset.card_bij (fun s _ => (s.1, s.2)) ?_ ?_ ?_
      · rintro ⟨x, y⟩ hs
        simp only [E, Finset.mem_sigma, Finset.mem_filter] at hs
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2.1.symm, hs.2.2.2⟩
      · rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Sigma.ext h.1 (heq_of_eq h.2)
      · rintro ⟨x, y⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨⟨x, y⟩, by simp only [E, Finset.mem_sigma, Finset.mem_filter]; exact ⟨hp.1.1, hp.1.2, hp.2.1.symm, hp.2.2⟩, rfl⟩
    rw [← hbij, Finset.card_sigma]
  -- Step 2: For every k-edge (x, y) inside S, deg x + deg y ≤ t (no common k-neighbor!)
  have hdeg_add : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c.color x y = k → deg x + deg y ≤ t := by
    intro x hx y hy hxy hcol
    have hdisj : Disjoint (S.filter (fun z => z ≠ x ∧ c.color x z = k))
        (S.filter (fun z => z ≠ y ∧ c.color y z = k)) := by
      rw [Finset.disjoint_left]
      intro z hzx hzy
      simp only [Finset.mem_filter] at hzx hzy
      apply hM0
      exact ⟨x, y, z, hxy, hzx.2.1.symm, hzy.2.1.symm,
        hcol.trans hzx.2.2.symm, hcol.trans hzy.2.2.symm⟩
    calc deg x + deg y
        = ((S.filter (fun z => z ≠ x ∧ c.color x z = k)) ∪
           (S.filter (fun z => z ≠ y ∧ c.color y z = k))).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ S.card := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      _ = t := hS_card
  -- Step 3: Sum deg x + deg y ≤ t over all ordered k-edges (x, y) in S:
  --         2 * ∑_{x ∈ S} (deg x)^2 ≤ t * O c v a a k
  let Eset := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 p.2 = k)
  have hsum_sq_le : 2 * ∑ x ∈ S, deg x * deg x ≤ t * O c v a a k := by
    have hLHS : ∑ p ∈ Eset, (deg p.1 + deg p.2) ≤ ∑ _p ∈ Eset, t := by
      refine Finset.sum_le_sum ?_
      rintro ⟨x, y⟩ hp
      simp only [Eset, Finset.mem_filter, Finset.mem_product] at hp
      exact hdeg_add x hp.1.1 y hp.1.2 hp.2.1 hp.2.2
    have hRHS : ∑ _p ∈ Eset, t = t * O c v a a k := by
      simp [Eset, O, S, mul_comm]
    have hsum1 : ∑ p ∈ Eset, deg p.1 = ∑ x ∈ S, deg x * deg x := by
      have heq : Eset = (S.sigma (fun x => S.filter (fun y => y ≠ x ∧ c.color x y = k))).map
          ⟨fun s => (s.1, s.2), fun s1 s2 h => by
            cases s1; cases s2; simp only [Prod.mk.injEq] at h; simp [h.1, h.2]⟩ := by
        ext ⟨x, y⟩
        simp only [Eset, Finset.mem_filter, Finset.mem_product, Finset.mem_map, Finset.mem_sigma]
        constructor
        · rintro ⟨⟨hx, hy⟩, hne, hcol⟩
          exact ⟨⟨x, y⟩, ⟨hx, hy, hne.symm, hcol⟩, rfl⟩
        · rintro ⟨⟨x', y'⟩, ⟨hx, hy, hne, hcol⟩, heq'⟩
          change (x', y') = (x, y) at heq'
          rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
          exact ⟨⟨hx, hy⟩, hne.symm, hcol⟩
      rw [heq, Finset.sum_map, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun x _ => ?_
      change ∑ _y ∈ S.filter (fun y => y ≠ x ∧ c.color x y = k), deg x = deg x * deg x
      rw [Finset.sum_const, smul_eq_mul]
    have hsum2 : ∑ p ∈ Eset, deg p.2 = ∑ p ∈ Eset, deg p.1 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨x, y⟩ hp
        simp only [Eset, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1.symm, by rw [c.symm]; exact hp.2.2⟩
      · rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · rintro ⟨y, x⟩ hp
        simp only [Eset, Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨(x, y), by simp only [Eset, Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1.symm, by rw [c.symm]; exact hp.2.2⟩, rfl⟩
    rw [Finset.sum_add_distrib, hsum2, hsum1, ← two_mul, hRHS] at hLHS
    exact hLHS
  -- Step 4: Inline Cauchy-Schwarz (∑ deg x)^2 ≤ t * ∑ (deg x)^2 over ℤ
  have hcs : (∑ x ∈ S, deg x) * (∑ x ∈ S, deg x) ≤ S.card * ∑ x ∈ S, deg x * deg x := by
    have hnn : (0 : ℤ) ≤ ∑ x ∈ S, ∑ y ∈ S, ((deg x : ℤ) - (deg y : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ x ∈ S, ∑ y ∈ S, ((deg x : ℤ) - (deg y : ℤ)) ^ 2 =
        2 * ((S.card : ℤ) * ∑ x ∈ S, (deg x : ℤ) ^ 2 - (∑ x ∈ S, (deg x : ℤ)) ^ 2) := by
      have h1 : ∀ x ∈ S, ∑ y ∈ S, ((deg x : ℤ) - (deg y : ℤ)) ^ 2 =
          (S.card : ℤ) * (deg x : ℤ) ^ 2 - 2 * (deg x : ℤ) * (∑ y ∈ S, (deg y : ℤ)) +
          ∑ y ∈ S, (deg y : ℤ) ^ 2 := fun x _ => by
        calc ∑ y ∈ S, ((deg x : ℤ) - (deg y : ℤ)) ^ 2
            = ∑ y ∈ S, ((deg x : ℤ) ^ 2 - 2 * (deg x : ℤ) * (deg y : ℤ) + (deg y : ℤ) ^ 2) :=
                Finset.sum_congr rfl fun _ _ => by ring
          _ = (∑ _y ∈ S, (deg x : ℤ) ^ 2) - (∑ y ∈ S, 2 * (deg x : ℤ) * (deg y : ℤ)) +
              (∑ y ∈ S, (deg y : ℤ) ^ 2) := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (S.card : ℤ) * (deg x : ℤ) ^ 2 - 2 * (deg x : ℤ) * (∑ y ∈ S, (deg y : ℤ)) +
              ∑ y ∈ S, (deg y : ℤ) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum (s := S) (f := fun x => (deg x : ℤ)) (a := (2 : ℤ))]
      ring
    have hz : (∑ x ∈ S, (deg x : ℤ)) ^ 2 ≤ (S.card : ℤ) * ∑ x ∈ S, (deg x : ℤ) ^ 2 := by
      linarith
    have hnat : (∑ x ∈ S, deg x) ^ 2 ≤ S.card * ∑ x ∈ S, (deg x) ^ 2 := by
      exact_mod_cast hz
    simpa [pow_two] using hnat
  rw [hsum_deg, hS_card] at hcs
  by_cases hO : O c v a a k = 0
  · simp [hO]
  · have hpos : 0 < O c v a a k := Nat.pos_of_ne_zero hO
    have hmul : 2 * (O c v a a k * O c v a a k) ≤ t * (t * O c v a a k) := by
      calc 2 * (O c v a a k * O c v a a k)
          ≤ 2 * (t * ∑ x ∈ S, deg x * deg x) := Nat.mul_le_mul_left 2 hcs
        _ = t * (2 * ∑ x ∈ S, deg x * deg x) := by ring
        _ ≤ t * (t * O c v a a k) := Nat.mul_le_mul_left t hsum_sq_le
    have hmul' : (2 * O c v a a k) * O c v a a k ≤ (t * t) * O c v a a k := by
      calc (2 * O c v a a k) * O c v a a k = 2 * (O c v a a k * O c v a a k) := by ring
        _ ≤ t * (t * O c v a a k) := hmul
        _ = (t * t) * O c v a a k := by ring
    exact Nat.le_of_mul_le_mul_right hmul' hpos

/-! ### Section 3: Bowtie-Free Complement-Free Palette Lemma -/

/-- If `c` avoids rainbow `Bowtie`, no vertex `v` can see two vertex-disjoint
    color-disjoint rainbow triangles. -/
lemma palette_complement_free {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t)
    (v : Fin (6 * t + 1)) (hbf : ¬ HasRainbow c graphBowtie)
    {a b k d e f : Fin 6}
    (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf' : b ≠ f)
    (hkd : k ≠ d) (hke : k ≠ e) (hkf : k ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    O c v a b k = 0 ∨ O c v d e f = 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2⟩
  have hn1 : ((N c v a ×ˢ N c v b).filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 p.2 = k)).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero h1)
  have hn2 : ((N c v d ×ˢ N c v e).filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 p.2 = f)).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero h2)
  rcases hn1 with ⟨⟨x1, y1⟩, hp1⟩
  rcases hn2 with ⟨⟨x2, y2⟩, hp2⟩
  simp only [Finset.mem_filter, Finset.mem_product, mem_N] at hp1 hp2
  apply hbf
  let emb : Fin 5 → Fin (6 * t + 1)
    | 0 => v | 1 => x1 | 2 => y1 | 3 => x2 | 4 => y2
  have hne_vx1 : v ≠ x1 := hp1.1.1.1.symm
  have hne_vy1 : v ≠ y1 := hp1.1.2.1.symm
  have hne_vx2 : v ≠ x2 := hp2.1.1.1.symm
  have hne_vy2 : v ≠ y2 := hp2.1.2.1.symm
  have hne_x1y1 : x1 ≠ y1 := hp1.2.1
  have hne_x2y2 : x2 ≠ y2 := hp2.2.1
  have hne_x1x2 : x1 ≠ x2 := fun heq => had (hp1.1.1.2.symm.trans (heq ▸ hp2.1.1.2))
  have hne_x1y2 : x1 ≠ y2 := fun heq => hae (hp1.1.1.2.symm.trans (heq ▸ hp2.1.2.2))
  have hne_y1x2 : y1 ≠ x2 := fun heq => hbd (hp1.1.2.2.symm.trans (heq ▸ hp2.1.1.2))
  have hne_y1y2 : y1 ≠ y2 := fun heq => hbe (hp1.1.2.2.symm.trans (heq ▸ hp2.1.2.2))
  have hinj : Function.Injective emb := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [emb] at hij ⊢ <;>
      exact False.elim (by
        first
        | exact hne_vx1 hij | exact hne_vx1 hij.symm
        | exact hne_vy1 hij | exact hne_vy1 hij.symm
        | exact hne_vx2 hij | exact hne_vx2 hij.symm
        | exact hne_vy2 hij | exact hne_vy2 hij.symm
        | exact hne_x1y1 hij | exact hne_x1y1 hij.symm
        | exact hne_x2y2 hij | exact hne_x2y2 hij.symm
        | exact hne_x1x2 hij | exact hne_x1x2 hij.symm
        | exact hne_x1y2 hij | exact hne_x1y2 hij.symm
        | exact hne_y1x2 hij | exact hne_y1x2 hij.symm
        | exact hne_y1y2 hij | exact hne_y1y2 hij.symm)
  refine ⟨⟨emb, hinj⟩, ?_⟩
  let edgeCol : Fin 5 → Fin 5 → Fin 6
    | 0, 1 | 1, 0 => a
    | 0, 2 | 2, 0 => b
    | 1, 2 | 2, 1 => k
    | 0, 3 | 3, 0 => d
    | 0, 4 | 4, 0 => e
    | 3, 4 | 4, 3 => f
    | _, _ => a
  have hcol_edge : ∀ i j : Fin 5, graphBowtie.Adj i j → c.color (emb i) (emb j) = edgeCol i j := by
    intro i j hadj
    fin_cases i <;> fin_cases j <;>
      try (exact absurd hadj (by decide))
    · exact hp1.1.1.2
    · exact hp1.1.2.2
    · exact hp2.1.1.2
    · exact hp2.1.2.2
    · dsimp [emb]; rw [c.symm]; exact hp1.1.1.2
    · exact hp1.2.2
    · dsimp [emb]; rw [c.symm]; exact hp1.1.2.2
    · dsimp [emb]; rw [c.symm]; exact hp1.2.2
    · dsimp [emb]; rw [c.symm]; exact hp2.1.1.2
    · exact hp2.2.2
    · dsimp [emb]; rw [c.symm]; exact hp2.1.2.2
    · dsimp [emb]; rw [c.symm]; exact hp2.2.2
  have hedge_inj : ∀ u1 v1 u2 v2 : Fin 5, graphBowtie.Adj u1 v1 → graphBowtie.Adj u2 v2 →
      edgeCol u1 v1 = edgeCol u2 v2 → s(u1, v1) = s(u2, v2) := by
    intro u1 v1 u2 v2 hA1 hA2 hceq
    have hcase : ∀ x y : Fin 5, graphBowtie.Adj x y →
        (s(x, y) = s(0, 1) ∧ edgeCol x y = a) ∨
        (s(x, y) = s(0, 2) ∧ edgeCol x y = b) ∨
        (s(x, y) = s(1, 2) ∧ edgeCol x y = k) ∨
        (s(x, y) = s(0, 3) ∧ edgeCol x y = d) ∨
        (s(x, y) = s(0, 4) ∧ edgeCol x y = e) ∨
        (s(x, y) = s(3, 4) ∧ edgeCol x y = f) := by
      intro x y hA
      fin_cases x <;> fin_cases y <;> try (exact absurd hA (by decide))
      all_goals first
        | exact Or.inl ⟨by decide, rfl⟩
        | exact Or.inr (Or.inl ⟨by decide, rfl⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, rfl⟩))))
    rcases hcase u1 v1 hA1 with ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ <;>
    rcases hcase u2 v2 hA2 with ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ <;>
    rw [e1, e2] at hceq <;>
    first
      | exact s1.trans s2.symm
      | exact absurd hceq hab | exact absurd hceq.symm hab
      | exact absurd hceq hak | exact absurd hceq.symm hak
      | exact absurd hceq hbk | exact absurd hceq.symm hbk
      | exact absurd hceq had | exact absurd hceq.symm had
      | exact absurd hceq hae | exact absurd hceq.symm hae
      | exact absurd hceq haf | exact absurd hceq.symm haf
      | exact absurd hceq hbd | exact absurd hceq.symm hbd
      | exact absurd hceq hbe | exact absurd hceq.symm hbe
      | exact absurd hceq hbf' | exact absurd hceq.symm hbf'
      | exact absurd hceq hkd | exact absurd hceq.symm hkd
      | exact absurd hceq hke | exact absurd hceq.symm hke
      | exact absurd hceq hkf | exact absurd hceq.symm hkf
      | exact absurd hceq hde | exact absurd hceq.symm hde
      | exact absurd hceq hdf | exact absurd hceq.symm hdf
      | exact absurd hceq hef | exact absurd hceq.symm hef
  intro u1 v1 u2 v2 hA1 hA2 hceq
  change c.color (emb u1) (emb v1) = c.color (emb u2) (emb v2) at hceq
  rw [hcol_edge u1 v1 hA1, hcol_edge u2 v2 hA2] at hceq
  exact hedge_inj u1 v1 u2 v2 hA1 hA2 hceq

/-! ### Section 4: Palette Masks for the 6 Killed Classes (`332 / 1,024` families) -/

/-- Lexicographic index `0..19` of an unordered triple of distinct colors in `Fin 6`. -/
def tidx (a b k : Fin 6) : ℕ :=
  let x := min a.val (min b.val k.val)
  let z := max a.val (max b.val k.val)
  let y := a.val + b.val + k.val - x - z
  match x, y, z with
  | 0, 1, 2 => 0 | 0, 1, 3 => 1 | 0, 1, 4 => 2 | 0, 1, 5 => 3
  | 0, 2, 3 => 4 | 0, 2, 4 => 5 | 0, 2, 5 => 6
  | 0, 3, 4 => 7 | 0, 3, 5 => 8 | 0, 4, 5 => 9
  | 1, 2, 3 => 10 | 1, 2, 4 => 11 | 1, 2, 5 => 12
  | 1, 3, 4 => 13 | 1, 3, 5 => 14 | 1, 4, 5 => 15
  | 2, 3, 4 => 16 | 2, 3, 5 => 17 | 2, 4, 5 => 18
  | 3, 4, 5 => 19
  | _, _, _ => 0

def FitsPaletteMask {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (mask : ℕ) : Prop :=
  ∀ a b k : Fin 6, a ≠ b → a ≠ k → b ≠ k →
    (mask >>> tidx a b k) &&& 1 = 0 → O c v a b k = 0

def mask_F00 : ℕ := 3327
def mask_F06 : ℕ := 1535
def mask_F07 : ℕ := 11455
def mask_F08 : ℕ := 7295
def mask_F11 : ℕ := 1023
def mask_F12 : ℕ := 76983

/-- Shorthand cast to `ℤ` for clean linear arithmetic proofs. -/
private def OZ {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1)) (a b k : Fin 6) : ℤ :=
  (O c v a b k : ℤ)

private lemma OZ_nonneg {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (a b k : Fin 6) : 0 ≤ OZ c v a b k := Nat.cast_nonneg _

private lemma OZ_symm {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (a b k : Fin 6) : OZ c v a b k = OZ c v b a k := by
  simp [OZ, O_symm]

private lemma OZ_zero_of_mask {t : ℕ} {c : BalancedColoring (6 * t + 1) 6 t} {v : Fin (6 * t + 1)}
    {mask : ℕ} (h : FitsPaletteMask c v mask) (a b k : Fin 6)
    (hab : a ≠ b := by decide) (hak : a ≠ k := by decide) (hbk : b ≠ k := by decide)
    (hbit : (mask >>> tidx a b k) &&& 1 = 0 := by decide) :
    OZ c v a b k = 0 := by
  simp [OZ, h a b k hab hak hbk hbit]

private lemma OZ_mono_zero {t : ℕ} {c : BalancedColoring (6 * t + 1) 6 t} {v : Fin (6 * t + 1)}
    (hM0 : ¬ HasMonoTri c) (a : Fin 6) : OZ c v a a a = 0 := by
  simp [OZ, O_mono_eq_zero c v hM0 a]

private lemma OZ_mantel {t : ℕ} {c : BalancedColoring (6 * t + 1) 6 t} {v : Fin (6 * t + 1)}
    (hM0 : ¬ HasMonoTri c) (a k : Fin 6) : 2 * OZ c v a a k ≤ (t : ℤ) * t := by
  unfold OZ
  exact_mod_cast mantel_O_le c v hM0 a k

private lemma sum_OZ_pair_ne {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (a b : Fin 6) (hab : a ≠ b := by decide) :
    OZ c v a b 0 + OZ c v a b 1 + OZ c v a b 2 +
    OZ c v a b 3 + OZ c v a b 4 + OZ c v a b 5 = (t : ℤ) * t := by
  have h : ∑ k : Fin 6, OZ c v a b k = (t : ℤ) * t := by
    unfold OZ
    exact_mod_cast sum_O_pair_ne c v hab
  simpa [Fin.sum_univ_six, add_assoc] using h

private lemma sum_OZ_deg_ne {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (a k : Fin 6) (hka : k ≠ a := by decide) :
    OZ c v a 0 k + OZ c v a 1 k + OZ c v a 2 k +
    OZ c v a 3 k + OZ c v a 4 k + OZ c v a 5 k = (t : ℤ) * t := by
  have h : ∑ b : Fin 6, OZ c v a b k = (t : ℤ) * t := by
    unfold OZ
    exact_mod_cast sum_O_deg_ne c v hka
  simpa [Fin.sum_univ_six, add_assoc] using h

private lemma sum_OZ_deg_eq {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (a : Fin 6) (ht : 1 ≤ t) :
    OZ c v a 0 a + OZ c v a 1 a + OZ c v a 2 a +
    OZ c v a 3 a + OZ c v a 4 a + OZ c v a 5 a = (t : ℤ) * t - t := by
  have h : ∑ b : Fin 6, OZ c v a b a = ((t * (t - 1) : ℕ) : ℤ) := by
    unfold OZ
    exact_mod_cast sum_O_deg_eq c v a
  have hcast : ((t * (t - 1) : ℕ) : ℤ) = (t : ℤ) * t - t := by
    rw [Nat.cast_mul, Nat.cast_sub ht]; ring
  rw [hcast] at h
  simpa [Fin.sum_univ_six, add_assoc] using h

/-! ### Section 5: ALL 6 Zero-Exception (`t ≥ 1`) 1-Vertex Elimination Theorems -/

/-- Helper lemma (proved cleanly in O(1) heartbeats): for `mask_F11 = 1023`, every triple
    inside `{1,2,3,4,5}` has bit `≥ 10`, hence bit value `0`. -/
private lemma mask_F11_zero_of_ne_zero :
    ∀ (a b k : Fin 6), a ≠ b → a ≠ k → b ≠ k → a ≠ 0 → b ≠ 0 → k ≠ 0 →
      (mask_F11 >>> tidx a b k) &&& 1 = 0 := by
  decide

/-- Pure algebraic 1-line contradiction helper (takes 0 ms — completely independent of `OZ`!). -/
private lemma f11_contra_arith (t S0 SA SP : ℤ) (ht : 1 ≤ t)
    (hS0 : 0 ≤ S0) (hSA : 0 ≤ SA) (hSP : 0 ≤ SP)
    (hcomb : 5 * S0 + 6 * SA + 4 * SP = -5 * (t * t) - 30 * t) : False := by
  nlinarith

/-- **Class F11 (STAR, `orb = 6`, UNCONDITIONAL, `∀ t ≥ 1`)**:
    `-6 ∑_{1≤i<j≤5} P(i,j) + 5 ∑_{i=1..5} D(i,0) + 6 ∑_{i=1..5} D(i,i)` yields
    `0 ≤ -5 t^2 - 30 t < 0`. -/
theorem no_vertex_F11 {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (ht : 1 ≤ t) (h : FitsPaletteMask c v mask_F11) : False := by
  -- Abstract `O c v` completely as a local variable via `generalize` so no tactic ever unfolds `O`/`OZ`!
  have hP : ∀ a b : Fin 6, a ≠ b → a ≠ 0 → b ≠ 0 →
      OZ c v a b 0 + OZ c v a b a + OZ c v a b b = (t : ℤ) * t := by
    intro a b hab ha0 hb0
    have hsum : ∑ k : Fin 6, OZ c v a b k = (t : ℤ) * t := by
      unfold OZ; exact_mod_cast sum_O_pair_ne c v hab
    have hfin : ∑ k : Fin 6, OZ c v a b k = OZ c v a b 0 + OZ c v a b a + OZ c v a b b := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 6))]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩)]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ b⟩⟩)]
      have hrest : ∑ k ∈ ((Finset.univ.erase (0 : Fin 6)).erase a).erase b, OZ c v a b k = 0 :=
        Finset.sum_eq_zero fun k hk => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
          simp [OZ, h a b k hab hk.2.1.symm hk.1.symm
            (mask_F11_zero_of_ne_zero a b k hab hk.2.1.symm hk.1.symm ha0 hb0 hk.2.2)]
      rw [hrest]; ring
    linarith
  have hS0 : 0 ≤ OZ c v 1 0 0 + OZ c v 1 1 0 + OZ c v 2 0 0 + OZ c v 2 2 0 + OZ c v 3 0 0 + OZ c v 3 3 0 +
                 OZ c v 4 0 0 + OZ c v 4 4 0 + OZ c v 5 0 0 + OZ c v 5 5 0 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg (add_nonneg (OZ_nonneg c v 1 0 0) (OZ_nonneg c v 1 1 0)) (OZ_nonneg c v 2 0 0))
      (OZ_nonneg c v 2 2 0)) (OZ_nonneg c v 3 0 0)) (OZ_nonneg c v 3 3 0)) (OZ_nonneg c v 4 0 0))
      (OZ_nonneg c v 4 4 0)) (OZ_nonneg c v 5 0 0)) (OZ_nonneg c v 5 5 0)
  have hSA : 0 ≤ OZ c v 1 0 1 + OZ c v 1 1 1 + OZ c v 2 0 2 + OZ c v 2 2 2 + OZ c v 3 0 3 + OZ c v 3 3 3 +
                 OZ c v 4 0 4 + OZ c v 4 4 4 + OZ c v 5 0 5 + OZ c v 5 5 5 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg (add_nonneg (OZ_nonneg c v 1 0 1) (OZ_nonneg c v 1 1 1)) (OZ_nonneg c v 2 0 2))
      (OZ_nonneg c v 2 2 2)) (OZ_nonneg c v 3 0 3)) (OZ_nonneg c v 3 3 3)) (OZ_nonneg c v 4 0 4))
      (OZ_nonneg c v 4 4 4)) (OZ_nonneg c v 5 0 5)) (OZ_nonneg c v 5 5 5)
  have hSP : 0 ≤ OZ c v 1 2 0 + OZ c v 1 3 0 + OZ c v 1 4 0 + OZ c v 1 5 0 + OZ c v 2 3 0 +
                 OZ c v 2 4 0 + OZ c v 2 5 0 + OZ c v 3 4 0 + OZ c v 3 5 0 + OZ c v 4 5 0 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg (add_nonneg (OZ_nonneg c v 1 2 0) (OZ_nonneg c v 1 3 0)) (OZ_nonneg c v 1 4 0))
      (OZ_nonneg c v 1 5 0)) (OZ_nonneg c v 2 3 0)) (OZ_nonneg c v 2 4 0)) (OZ_nonneg c v 2 5 0))
      (OZ_nonneg c v 3 4 0)) (OZ_nonneg c v 3 5 0)) (OZ_nonneg c v 4 5 0)
  have d10 := sum_OZ_deg_ne c v 1 0; have d20 := sum_OZ_deg_ne c v 2 0; have d30 := sum_OZ_deg_ne c v 3 0
  have d40 := sum_OZ_deg_ne c v 4 0; have d50 := sum_OZ_deg_ne c v 5 0
  have d11 := sum_OZ_deg_eq c v 1 ht; have d22 := sum_OZ_deg_eq c v 2 ht; have d33 := sum_OZ_deg_eq c v 3 ht
  have d44 := sum_OZ_deg_eq c v 4 ht; have d55 := sum_OZ_deg_eq c v 5 ht
  have q12 := hP 1 2 (by decide) (by decide) (by decide); have q13 := hP 1 3 (by decide) (by decide) (by decide)
  have q14 := hP 1 4 (by decide) (by decide) (by decide); have q15 := hP 1 5 (by decide) (by decide) (by decide)
  have q23 := hP 2 3 (by decide) (by decide) (by decide); have q24 := hP 2 4 (by decide) (by decide) (by decide)
  have q25 := hP 2 5 (by decide) (by decide) (by decide); have q34 := hP 3 4 (by decide) (by decide) (by decide)
  have q35 := hP 3 5 (by decide) (by decide) (by decide); have q45 := hP 4 5 (by decide) (by decide) (by decide)
  rw [OZ_symm c v 2 1 0] at d20; rw [OZ_symm c v 3 1 0, OZ_symm c v 3 2 0] at d30
  rw [OZ_symm c v 4 1 0, OZ_symm c v 4 2 0, OZ_symm c v 4 3 0] at d40
  rw [OZ_symm c v 5 1 0, OZ_symm c v 5 2 0, OZ_symm c v 5 3 0, OZ_symm c v 5 4 0] at d50
  rw [OZ_symm c v 2 1 2] at d22; rw [OZ_symm c v 3 1 3, OZ_symm c v 3 2 3] at d33
  rw [OZ_symm c v 4 1 4, OZ_symm c v 4 2 4, OZ_symm c v 4 3 4] at d44
  rw [OZ_symm c v 5 1 5, OZ_symm c v 5 2 5, OZ_symm c v 5 3 5, OZ_symm c v 5 4 5] at d55
  refine f11_contra_arith (t : ℤ) _ _ _ (by exact_mod_cast ht) hS0 hSA hSP ?_
  linear_combination
    5 * (d10 + d20 + d30 + d40 + d50) +
    6 * (d11 + d22 + d33 + d44 + d55) -
    6 * (q12 + q13 + q14 + q15 + q23 + q24 + q25 + q34 + q35 + q45)

/-- **Class F08 (`orb = 20`, UNCONDITIONAL, `∀ t ≥ 1`)**:
    `-P(3,4) - P(3,5) - P(4,5) + D(3,3) + D(4,4) + D(5,5)` yields `0 ≤ -3 t < 0`. -/
theorem no_vertex_F08 {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (ht : 1 ≤ t) (h : FitsPaletteMask c v mask_F08) : False := by
  have hP34 := sum_OZ_pair_ne c v 3 4
  have hP35 := sum_OZ_pair_ne c v 3 5
  have hP45 := sum_OZ_pair_ne c v 4 5
  have hD33 := sum_OZ_deg_eq c v 3 ht
  have hD44 := sum_OZ_deg_eq c v 4 ht
  have hD55 := sum_OZ_deg_eq c v 5 ht
  have := OZ_zero_of_mask h 3 4 0; have := OZ_zero_of_mask h 3 4 1
  have := OZ_zero_of_mask h 3 4 2; have := OZ_zero_of_mask h 3 4 5
  have := OZ_zero_of_mask h 3 5 0; have := OZ_zero_of_mask h 3 5 1
  have := OZ_zero_of_mask h 3 5 2; have := OZ_zero_of_mask h 3 5 4
  have := OZ_zero_of_mask h 4 5 0; have := OZ_zero_of_mask h 4 5 1
  have := OZ_zero_of_mask h 4 5 2; have := OZ_zero_of_mask h 4 5 3
  simp only [OZ_symm c v 4 3, OZ_symm c v 5 3, OZ_symm c v 5 4] at hD33 hD44 hD55
  have hnn : ∀ a b k : Fin 6, 0 ≤ OZ c v a b k := OZ_nonneg c v
  have := hnn 3 0 3; have := hnn 3 1 3; have := hnn 3 2 3; have := hnn 3 3 3
  have := hnn 4 0 4; have := hnn 4 1 4; have := hnn 4 2 4; have := hnn 4 4 4
  have := hnn 5 0 5; have := hnn 5 1 5; have := hnn 5 2 5; have := hnn 5 5 5
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  linarith

/-- **Class F06 (`orb = 60`, UNCONDITIONAL, `∀ t ≥ 1`)**:
    `-P(1,4)-P(1,5)-P(2,4)-P(2,5)-P(3,4)-P(3,5)-P(4,5)+D(1,1)+D(2,2)+D(3,3)+D(4,0)+D(4,4)+D(5,0)+D(5,5)`
    yields `0 ≤ -5 t < 0`. -/
theorem no_vertex_F06 {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (ht : 1 ≤ t) (h : FitsPaletteMask c v mask_F06) : False := by
  have hP14 := sum_OZ_pair_ne c v 1 4; have hP15 := sum_OZ_pair_ne c v 1 5
  have hP24 := sum_OZ_pair_ne c v 2 4; have hP25 := sum_OZ_pair_ne c v 2 5
  have hP34 := sum_OZ_pair_ne c v 3 4; have hP35 := sum_OZ_pair_ne c v 3 5
  have hP45 := sum_OZ_pair_ne c v 4 5
  have hD11 := sum_OZ_deg_eq c v 1 ht; have hD22 := sum_OZ_deg_eq c v 2 ht
  have hD33 := sum_OZ_deg_eq c v 3 ht; have hD44 := sum_OZ_deg_eq c v 4 ht
  have hD55 := sum_OZ_deg_eq c v 5 ht
  have hD40 := sum_OZ_deg_ne c v 4 0; have hD50 := sum_OZ_deg_ne c v 5 0
  -- Forbidden triples in F06
  have := OZ_zero_of_mask h 1 4 2; have := OZ_zero_of_mask h 1 4 3; have := OZ_zero_of_mask h 1 4 5
  have := OZ_zero_of_mask h 1 5 2; have := OZ_zero_of_mask h 1 5 3; have := OZ_zero_of_mask h 1 5 4
  have := OZ_zero_of_mask h 2 4 1; have := OZ_zero_of_mask h 2 4 3; have := OZ_zero_of_mask h 2 4 5
  have := OZ_zero_of_mask h 2 5 1; have := OZ_zero_of_mask h 2 5 3; have := OZ_zero_of_mask h 2 5 4
  have := OZ_zero_of_mask h 3 4 1; have := OZ_zero_of_mask h 3 4 2; have := OZ_zero_of_mask h 3 4 5
  have := OZ_zero_of_mask h 3 5 1; have := OZ_zero_of_mask h 3 5 2; have := OZ_zero_of_mask h 3 5 4
  have := OZ_zero_of_mask h 4 5 0; have := OZ_zero_of_mask h 4 5 1
  have := OZ_zero_of_mask h 4 5 2; have := OZ_zero_of_mask h 4 5 3
  simp only [OZ_symm c v 4 1, OZ_symm c v 5 1, OZ_symm c v 4 2, OZ_symm c v 5 2, OZ_symm c v 4 3, OZ_symm c v 5 3, OZ_symm c v 5 4] at hD11 hD22 hD33 hD44 hD55 hD40 hD50
  have hnn : ∀ a b k : Fin 6, 0 ≤ OZ c v a b k := OZ_nonneg c v
  have := hnn 1 0 1; have := hnn 1 1 1; have := hnn 1 2 1; have := hnn 1 3 1
  have := hnn 2 0 2; have := hnn 2 1 2; have := hnn 2 2 2; have := hnn 2 3 2
  have := hnn 3 0 3; have := hnn 3 1 3; have := hnn 3 2 3; have := hnn 3 3 3
  have := hnn 4 0 0; have := hnn 4 0 4; have := hnn 4 4 0; have := hnn 4 4 4
  have := hnn 5 0 0; have := hnn 5 0 5; have := hnn 5 5 0; have := hnn 5 5 5
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  linarith

/-- **Class F00 (`orb = 180`, under `M = 0`, `∀ t ≥ 1`)**:
    Exact integer Farkas combination yields `0 ≤ -9 t < 0`. -/
theorem no_vertex_F00_of_M0 {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (ht : 1 ≤ t) (hM0 : ¬ HasMonoTri c) (h : FitsPaletteMask c v mask_F00) : False := by
  have hP13 := sum_OZ_pair_ne c v 1 3; have hP14 := sum_OZ_pair_ne c v 1 4; have hP15 := sum_OZ_pair_ne c v 1 5
  have hP23 := sum_OZ_pair_ne c v 2 3; have hP24 := sum_OZ_pair_ne c v 2 4; have hP25 := sum_OZ_pair_ne c v 2 5
  have hP34 := sum_OZ_pair_ne c v 3 4; have hP35 := sum_OZ_pair_ne c v 3 5; have hP45 := sum_OZ_pair_ne c v 4 5
  have hD00 := sum_OZ_deg_eq c v 0 ht
  have hD10 := sum_OZ_deg_ne c v 1 0; have hD11 := sum_OZ_deg_eq c v 1 ht; have hD12 := sum_OZ_deg_ne c v 1 2
  have hD20 := sum_OZ_deg_ne c v 2 0; have hD21 := sum_OZ_deg_ne c v 2 1; have hD22 := sum_OZ_deg_eq c v 2 ht
  have hD30 := sum_OZ_deg_ne c v 3 0; have hD33 := sum_OZ_deg_eq c v 3 ht
  have hD40 := sum_OZ_deg_ne c v 4 0; have hD44 := sum_OZ_deg_eq c v 4 ht
  have hD50 := sum_OZ_deg_ne c v 5 0; have hD55 := sum_OZ_deg_eq c v 5 ht
  have hM00 := OZ_mono_zero hM0 (v := v) 0
  -- Forbidden triples in F00: (0,3,5),(0,4,5),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)
  have := OZ_zero_of_mask h 0 3 5; have := OZ_zero_of_mask h 0 4 5; have := OZ_zero_of_mask h 0 5 3; have := OZ_zero_of_mask h 0 5 4
  have := OZ_zero_of_mask h 1 2 5; have := OZ_zero_of_mask h 1 5 2; have := OZ_zero_of_mask h 2 5 1
  have := OZ_zero_of_mask h 1 3 4; have := OZ_zero_of_mask h 1 3 5
  have := OZ_zero_of_mask h 1 4 3; have := OZ_zero_of_mask h 1 4 5
  have := OZ_zero_of_mask h 1 5 3; have := OZ_zero_of_mask h 1 5 4
  have := OZ_zero_of_mask h 2 3 4; have := OZ_zero_of_mask h 2 3 5
  have := OZ_zero_of_mask h 2 4 3; have := OZ_zero_of_mask h 2 4 5
  have := OZ_zero_of_mask h 2 5 3; have := OZ_zero_of_mask h 2 5 4
  have := OZ_zero_of_mask h 3 4 1; have := OZ_zero_of_mask h 3 4 2; have := OZ_zero_of_mask h 3 4 5
  have := OZ_zero_of_mask h 3 5 0; have := OZ_zero_of_mask h 3 5 1; have := OZ_zero_of_mask h 3 5 2; have := OZ_zero_of_mask h 3 5 4
  have := OZ_zero_of_mask h 4 5 0; have := OZ_zero_of_mask h 4 5 1; have := OZ_zero_of_mask h 4 5 2; have := OZ_zero_of_mask h 4 5 3
  simp only [OZ_symm c v 1 0, OZ_symm c v 2 0, OZ_symm c v 3 0, OZ_symm c v 4 0, OZ_symm c v 5 0, OZ_symm c v 2 1, OZ_symm c v 3 1, OZ_symm c v 4 1, OZ_symm c v 5 1, OZ_symm c v 3 2, OZ_symm c v 4 2, OZ_symm c v 5 2, OZ_symm c v 4 3, OZ_symm c v 5 3, OZ_symm c v 5 4] at hD00 hD10 hD11 hD12 hD20 hD21 hD22 hD30 hD33 hD40 hD44 hD50 hD55
  have hnn : ∀ a b k : Fin 6, 0 ≤ OZ c v a b k := OZ_nonneg c v
  have := hnn 0 1 1; have := hnn 0 1 2; have := hnn 0 2 1; have := hnn 0 2 2
  have := hnn 0 3 3; have := hnn 0 4 4; have := hnn 0 5 5
  have := hnn 1 1 0; have := hnn 1 1 1; have := hnn 1 1 2
  have := hnn 1 2 0; have := hnn 1 2 1; have := hnn 1 2 2
  have := hnn 2 2 0; have := hnn 2 2 1; have := hnn 2 2 2
  have := hnn 3 3 0; have := hnn 3 3 3; have := hnn 4 4 0; have := hnn 4 4 4
  have := hnn 5 5 0; have := hnn 5 5 5
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  linarith

/-- **Class F07 (`orb = 60`, under `M = 0`, `∀ t ≥ 1`) — 3-Line Mantel Proof**:
    For each `a ∈ {2, 3, 4}`, color `5` is forbidden between `N_a` and every `N_b` (`b ≠ a, 5`),
    so `O(a, 5, 5) = t^2 - O(a, a, 5) ≥ t^2 / 2` by Mantel. Summing over `a ∈ {2, 3, 4}` gives
    `t^2 - t = D(5,5) ≥ 3 t^2 / 2`, i.e., `0 ≤ -t^2 - 2 t < 0`. -/
theorem no_vertex_F07_of_M0 {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (ht : 1 ≤ t) (hM0 : ¬ HasMonoTri c) (h : FitsPaletteMask c v mask_F07) : False := by
  have hD55 := sum_OZ_deg_eq c v 5 ht
  have hD25 := sum_OZ_deg_ne c v 2 5
  have hD35 := sum_OZ_deg_ne c v 3 5
  have hD45 := sum_OZ_deg_ne c v 4 5
  have hM25 := OZ_mantel (v := v) hM0 2 5
  have hM35 := OZ_mantel (v := v) hM0 3 5
  have hM45 := OZ_mantel (v := v) hM0 4 5
  -- Forbidden triples with color 5 and a ∈ {2,3,4} in F07
  have := OZ_zero_of_mask h 2 0 5; have := OZ_zero_of_mask h 2 1 5
  have := OZ_zero_of_mask h 2 3 5; have := OZ_zero_of_mask h 2 4 5
  have := OZ_zero_of_mask h 3 0 5; have := OZ_zero_of_mask h 3 1 5
  have := OZ_zero_of_mask h 3 2 5; have := OZ_zero_of_mask h 3 4 5
  have := OZ_zero_of_mask h 4 0 5; have := OZ_zero_of_mask h 4 1 5
  have := OZ_zero_of_mask h 4 2 5; have := OZ_zero_of_mask h 4 3 5
  simp only [OZ_symm c v 5 2, OZ_symm c v 5 3, OZ_symm c v 5 4] at hD55
  have hnn : ∀ a b k : Fin 6, 0 ≤ OZ c v a b k := OZ_nonneg c v
  have := hnn 5 0 5; have := hnn 5 1 5; have := hnn 5 5 5
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  nlinarith

/-- **Class F12 (`W_star6`, `orb = 6`, under `M = 0`, `∀ t ≥ 1`) — 3-Line Mantel Proof**:
    Color `5` never joins `N_a` to `N_b` (`0 ≤ a < b ≤ 4`), so `O(a, 5, 5) = t^2 - O(a, a, 5) ≥ t^2 / 2`
    for all `a ∈ {0..4}`. Summing yields `t^2 - t = D(5,5) ≥ 5 t^2 / 2`, i.e., `0 ≤ -3 t^2 - 2 t < 0`. -/
theorem no_vertex_F12_of_M0 {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (ht : 1 ≤ t) (hM0 : ¬ HasMonoTri c) (h : FitsPaletteMask c v mask_F12) : False := by
  have hD55 := sum_OZ_deg_eq c v 5 ht
  have hD05 := sum_OZ_deg_ne c v 0 5; have hD15 := sum_OZ_deg_ne c v 1 5
  have hD25 := sum_OZ_deg_ne c v 2 5; have hD35 := sum_OZ_deg_ne c v 3 5
  have hD45 := sum_OZ_deg_ne c v 4 5
  have hM05 := OZ_mantel (v := v) hM0 0 5; have hM15 := OZ_mantel (v := v) hM0 1 5
  have hM25 := OZ_mantel (v := v) hM0 2 5; have hM35 := OZ_mantel (v := v) hM0 3 5
  have hM45 := OZ_mantel (v := v) hM0 4 5
  have := OZ_zero_of_mask h 0 1 5; have := OZ_zero_of_mask h 0 2 5
  have := OZ_zero_of_mask h 0 3 5; have := OZ_zero_of_mask h 0 4 5
  have := OZ_zero_of_mask h 1 0 5; have := OZ_zero_of_mask h 1 2 5
  have := OZ_zero_of_mask h 1 3 5; have := OZ_zero_of_mask h 1 4 5
  have := OZ_zero_of_mask h 2 0 5; have := OZ_zero_of_mask h 2 1 5
  have := OZ_zero_of_mask h 2 3 5; have := OZ_zero_of_mask h 2 4 5
  have := OZ_zero_of_mask h 3 0 5; have := OZ_zero_of_mask h 3 1 5
  have := OZ_zero_of_mask h 3 2 5; have := OZ_zero_of_mask h 3 4 5
  have := OZ_zero_of_mask h 4 0 5; have := OZ_zero_of_mask h 4 1 5
  have := OZ_zero_of_mask h 4 2 5; have := OZ_zero_of_mask h 4 3 5
  simp only [OZ_symm c v 5 0, OZ_symm c v 5 1, OZ_symm c v 5 2, OZ_symm c v 5 3, OZ_symm c v 5 4] at hD55
  have := OZ_nonneg c v 5 5 5
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  nlinarith

/-! ### Section 6: `S_6` Recoloring Lift Covering ALL `332 / 1,024` Palette Families -/

/-- Recolor a balanced 6-coloring by a color permutation `σ : Equiv.Perm (Fin 6)`. -/
def recolorBalanced {n t : ℕ} (c : BalancedColoring n 6 t) (σ : Equiv.Perm (Fin 6)) :
    BalancedColoring n 6 t where
  color u v := σ (c.color u v)
  symm u v := by simp [c.symm]
  deg_eq u k := by
    have hset : Finset.univ.filter (fun v => v ≠ u ∧ σ (c.color u v) = k) =
        Finset.univ.filter (fun v => v ≠ u ∧ c.color u v = σ.symm k) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2]; simp⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; simp⟩
    rw [hset]
    exact c.deg_eq u (σ.symm k)

lemma not_hasMonoTri_recolor {n t : ℕ} {c : BalancedColoring n 6 t} (σ : Equiv.Perm (Fin 6))
    (hM0 : ¬ HasMonoTri c) : ¬ HasMonoTri (recolorBalanced c σ) := by
  rintro ⟨a, b, d, hab, had, hbd, h1, h2⟩
  exact hM0 ⟨a, b, d, hab, had, hbd, σ.injective h1, σ.injective h2⟩

/-- Vertex `v` fits some `S_6`-recolored copy of canonical mask `mask`. -/
def FitsPaletteClass {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (mask : ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 6), FitsPaletteMask (recolorBalanced c σ) v mask

/-- **Master Theorem (All `6/13` Classes = `332/1,024` Maximal Complement-Free Families, `∀ t ≥ 1`)**:
    In any balanced 6-coloring of `K_{6t+1}` (`t ≥ 1`) with no monochromatic triangle (`M = 0`),
    NO vertex can fit any `S_6`-copy of `F00, F06, F07, F08, F11, F12`. -/
theorem no_vertex_in_6_killed_classes_of_M0 {t : ℕ}
    (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (ht : 1 ≤ t) (hM0 : ¬ HasMonoTri c)
    (h : FitsPaletteClass c v mask_F00 ∨ FitsPaletteClass c v mask_F06 ∨
         FitsPaletteClass c v mask_F07 ∨ FitsPaletteClass c v mask_F08 ∨
         FitsPaletteClass c v mask_F11 ∨ FitsPaletteClass c v mask_F12) : False := by
  rcases h with ⟨σ, hf⟩ | ⟨σ, hf⟩ | ⟨σ, hf⟩ | ⟨σ, hf⟩ | ⟨σ, hf⟩ | ⟨σ, hf⟩
  · exact no_vertex_F00_of_M0 (recolorBalanced c σ) v ht (not_hasMonoTri_recolor σ hM0) hf
  · exact no_vertex_F06 (recolorBalanced c σ) v ht hf
  · exact no_vertex_F07_of_M0 (recolorBalanced c σ) v ht (not_hasMonoTri_recolor σ hM0) hf
  · exact no_vertex_F08 (recolorBalanced c σ) v ht hf
  · exact no_vertex_F11 (recolorBalanced c σ) v ht hf
  · exact no_vertex_F12_of_M0 (recolorBalanced c σ) v ht (not_hasMonoTri_recolor σ hM0) hf

/-! ### Section 7: `W_cut(3,3)` 1-Vertex `6/9 → 3/9` Rigidity Laws (`∀ t ≥ 1`) -/

/-- Clean `W_cut(3,3)` neighborhood support at vertex `v` (`C_in = {0,1,2}`, `C_out = {3,4,5}`):
    edges inside `C_in × C_in` and `C_out × C_out` have color in `C_in`;
    edges across `C_in × C_out` and `C_out × C_in` have color in `C_out`. -/
def IsWcutVertex {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1)) : Prop :=
  ∀ a b k : Fin 6,
    (a.val < 3 ∧ b.val < 3 ∧ 3 ≤ k.val → O c v a b k = 0) ∧
    (3 ≤ a.val ∧ 3 ≤ b.val ∧ 3 ≤ k.val → O c v a b k = 0) ∧
    (((a.val < 3 ∧ 3 ≤ b.val) ∨ (3 ≤ a.val ∧ b.val < 3)) ∧ k.val < 3 → O c v a b k = 0)

/-- Exact ordered-pair rainbow triangle count `tri_v(a, b, k)` at `v` for distinct colors `a, b, k`. -/
def triCount1v {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t) (v : Fin (6 * t + 1))
    (a b k : Fin 6) : ℕ :=
  O c v a b k + O c v a k b + O c v b k a

/-- The 9 `(1-in, 2-out)` rainbow triples `{c, e, f}` with `c ∈ {0,1,2}` and `e < f ∈ {3,4,5}`. -/
def inOutTriples : Finset (Fin 6 × Fin 6 × Fin 6) :=
  {(0, 3, 4), (0, 3, 5), (0, 4, 5),
   (1, 3, 4), (1, 3, 5), (1, 4, 5),
   (2, 3, 4), (2, 3, 5), (2, 4, 5)}

/-- **Unconditional `W_cut(3,3)` exact pair identity (`∀ t ≥ 0`)**:
    For every distinct pair `e, f ∈ {3, 4, 5}`,
    `∑_{c ∈ {0,1,2}} tri_v(c, e, f) = 3 * t^2`. -/
theorem wcut_sum_triCount_pair_eq {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t)
    (v : Fin (6 * t + 1)) (hw : IsWcutVertex c v)
    (e f : Fin 6) (he : 3 ≤ e.val) (hf : 3 ≤ f.val) (hef : e ≠ f) :
    triCount1v c v 0 e f + triCount1v c v 1 e f + triCount1v c v 2 e f = 3 * (t * t) := by
  have hP := sum_O_pair_ne c v hef
  have hDe := sum_O_deg_ne c v (a := e) (k := f) hef.symm
  have hDf := sum_O_deg_ne c v (a := f) (k := e) hef
  rw [Fin.sum_univ_six] at hP hDe hDf
  have hzP3 : O c v e f 3 = 0 := (hw e f 3).2.1 ⟨he, hf, by decide⟩
  have hzP4 : O c v e f 4 = 0 := (hw e f 4).2.1 ⟨he, hf, by decide⟩
  have hzP5 : O c v e f 5 = 0 := (hw e f 5).2.1 ⟨he, hf, by decide⟩
  have hzDe3 : O c v e 3 f = 0 := (hw e 3 f).2.1 ⟨he, by decide, hf⟩
  have hzDe4 : O c v e 4 f = 0 := (hw e 4 f).2.1 ⟨he, by decide, hf⟩
  have hzDe5 : O c v e 5 f = 0 := (hw e 5 f).2.1 ⟨he, by decide, hf⟩
  have hzDf3 : O c v f 3 e = 0 := (hw f 3 e).2.1 ⟨hf, by decide, he⟩
  have hzDf4 : O c v f 4 e = 0 := (hw f 4 e).2.1 ⟨hf, by decide, he⟩
  have hzDf5 : O c v f 5 e = 0 := (hw f 5 e).2.1 ⟨hf, by decide, he⟩
  rw [hzP3, hzP4, hzP5] at hP
  rw [hzDe3, hzDe4, hzDe5] at hDe
  rw [hzDf3, hzDf4, hzDf5] at hDf
  unfold triCount1v
  simp only [O_symm c v 0 e f, O_symm c v 0 f e, O_symm c v 1 e f, O_symm c v 1 f e,
             O_symm c v 2 e f, O_symm c v 2 f e]
  omega

/-- **Unconditional `W_cut(3,3)` `6/9` vanishing ceiling (`∀ t ≥ 1`)**:
    At least `3` of the `9` `(1-in, 2-out)` rainbow triples remain strictly positive at `v`
    (equivalently, at most `6/9` can vanish simultaneously). -/
theorem wcut_card_pos_inOut_ge_3 {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t)
    (v : Fin (6 * t + 1)) (ht : 1 ≤ t) (hw : IsWcutVertex c v) :
    3 ≤ (inOutTriples.filter (fun p => 0 < triCount1v c v p.1 p.2.1 p.2.2)).card := by
  let S := inOutTriples.filter (fun p => 0 < triCount1v c v p.1 p.2.1 p.2.2)
  have ht2 : 0 < 3 * (t * t) := by positivity
  have hmem_pair : ∀ (e f : Fin 6), 3 ≤ e.val → 3 ≤ f.val → e ≠ f →
      (0, e, f) ∈ inOutTriples → (1, e, f) ∈ inOutTriples → (2, e, f) ∈ inOutTriples →
      0 < triCount1v c v 0 e f ∨ 0 < triCount1v c v 1 e f ∨ 0 < triCount1v c v 2 e f := by
    intro e f he hf hef _ _ _
    have hs := wcut_sum_triCount_pair_eq c v hw e f he hf hef
    omega
  have h01 : 0 < triCount1v c v 0 3 4 ∨ 0 < triCount1v c v 1 3 4 ∨ 0 < triCount1v c v 2 3 4 :=
    hmem_pair 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h02 : 0 < triCount1v c v 0 3 5 ∨ 0 < triCount1v c v 1 3 5 ∨ 0 < triCount1v c v 2 3 5 :=
    hmem_pair 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 : 0 < triCount1v c v 0 4 5 ∨ 0 < triCount1v c v 1 4 5 ∨ 0 < triCount1v c v 2 4 5 :=
    hmem_pair 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hex : ∀ (e f : Fin 6),
      (0, e, f) ∈ inOutTriples → (1, e, f) ∈ inOutTriples → (2, e, f) ∈ inOutTriples →
      (0 < triCount1v c v 0 e f ∨ 0 < triCount1v c v 1 e f ∨ 0 < triCount1v c v 2 e f) →
      ∃ a : Fin 6, (a, e, f) ∈ S := by
    intro e f m0 m1 m2 hor
    rcases hor with h | h | h
    · exact ⟨0, Finset.mem_filter.mpr ⟨m0, h⟩⟩
    · exact ⟨1, Finset.mem_filter.mpr ⟨m1, h⟩⟩
    · exact ⟨2, Finset.mem_filter.mpr ⟨m2, h⟩⟩
  obtain ⟨a1, ha1⟩ := hex 3 4 (by decide) (by decide) (by decide) h01
  obtain ⟨a2, ha2⟩ := hex 3 5 (by decide) (by decide) (by decide) h02
  obtain ⟨a3, ha3⟩ := hex 4 5 (by decide) (by decide) (by decide) h12
  have hsub : ({(a1, 3, 4), (a2, 3, 5), (a3, 4, 5)} : Finset (Fin 6 × Fin 6 × Fin 6)) ⊆ S := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hcard : ({(a1, 3, 4), (a2, 3, 5), (a3, 4, 5)} : Finset (Fin 6 × Fin 6 × Fin 6)).card = 3 := by
    simp [Finset.card_insert_of_notMem]
  calc 3 = ({(a1, 3, 4), (a2, 3, 5), (a3, 4, 5)} : Finset (Fin 6 × Fin 6 × Fin 6)).card := hcard.symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- **Under `M = 0`, `W_cut(3,3)` exact Mantel lower bound (`∀ t ≥ 0`)**:
    For every `a ∈ {0, 1, 2}`,
    `3 * t^2 ≤ 4 * (O(3, 4, a) + O(3, 5, a) + O(4, 5, a))`
    (and hence `3 * t^2 ≤ 4 * (tri_v(a, 3, 4) + tri_v(a, 3, 5) + tri_v(a, 4, 5))`). -/
theorem wcut_M0_sum_O_color_ge {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t)
    (v : Fin (6 * t + 1)) (hM0 : ¬ HasMonoTri c) (hw : IsWcutVertex c v)
    (a : Fin 6) (ha : a.val < 3) :
    3 * (t * t) ≤ 4 * (O c v 3 4 a + O c v 3 5 a + O c v 4 5 a) ∧
    3 * (t * t) ≤ 4 * (triCount1v c v a 3 4 + triCount1v c v a 3 5 + triCount1v c v a 4 5) := by
  have hne3 : a ≠ 3 := by intro h; subst h; simp at ha
  have hne4 : a ≠ 4 := by intro h; subst h; simp at ha
  have hne5 : a ≠ 5 := by intro h; subst h; simp at ha
  have hD3 := sum_O_deg_ne c v (a := 3) (k := a) hne3
  have hD4 := sum_O_deg_ne c v (a := 4) (k := a) hne4
  have hD5 := sum_O_deg_ne c v (a := 5) (k := a) hne5
  rw [Fin.sum_univ_six] at hD3 hD4 hD5
  have hz : ∀ (e b : Fin 6), 3 ≤ e.val → b.val < 3 → O c v e b a = 0 :=
    fun e b he hb => (hw e b a).2.2 ⟨Or.inr ⟨he, hb⟩, ha⟩
  rw [hz 3 0 (by decide) (by decide), hz 3 1 (by decide) (by decide), hz 3 2 (by decide) (by decide)] at hD3
  rw [hz 4 0 (by decide) (by decide), hz 4 1 (by decide) (by decide), hz 4 2 (by decide) (by decide)] at hD4
  rw [hz 5 0 (by decide) (by decide), hz 5 1 (by decide) (by decide), hz 5 2 (by decide) (by decide)] at hD5
  have hM3 := mantel_O_le c v hM0 3 a
  have hM4 := mantel_O_le c v hM0 4 a
  have hM5 := mantel_O_le c v hM0 5 a
  simp only [O_symm c v 4 3 a, O_symm c v 5 3 a, O_symm c v 5 4 a] at hD4 hD5
  have hmain : 3 * (t * t) ≤ 4 * (O c v 3 4 a + O c v 3 5 a + O c v 4 5 a) := by omega
  refine ⟨hmain, ?_⟩
  unfold triCount1v
  simp only [O_symm c v 3 4 a, O_symm c v 3 5 a, O_symm c v 4 5 a] at hmain ⊢
  omega

/-- **Under `M = 0`, `W_cut(3,3)` `3/9` vanishing ceiling (`∀ t ≥ 1`)**:
    For every color `a ∈ {0, 1, 2}`, at most `1` of the `3` pairs `{3,4}, {3,5}, {4,5}` can vanish
    (otherwise two vanishing pairs share a vertex `e ∈ {3,4,5}`, forcing `O(e,e,a) = t^2` against
    Mantel `2 * O(e,e,a) ≤ t^2`). Hence at least `6` of the `9` `(1-in, 2-out)` rainbow triples
    remain strictly positive at `v` (equivalently, at most `3/9` can vanish simultaneously). -/
theorem wcut_M0_card_pos_inOut_ge_6 {t : ℕ} (c : BalancedColoring (6 * t + 1) 6 t)
    (v : Fin (6 * t + 1)) (ht : 1 ≤ t) (hM0 : ¬ HasMonoTri c) (hw : IsWcutVertex c v) :
    6 ≤ (inOutTriples.filter (fun p => 0 < triCount1v c v p.1 p.2.1 p.2.2)).card := by
  let S := inOutTriples.filter (fun p => 0 < triCount1v c v p.1 p.2.1 p.2.2)
  have ht2 : 0 < t * t := by positivity
  -- For each color a ∈ {0,1,2}, at least 2 of the 3 pairs have 0 < O c v e f a
  have hslice : ∀ (a : Fin 6), a.val < 3 →
      2 ≤ (({(a, 3, 4), (a, 3, 5), (a, 4, 5)} : Finset (Fin 6 × Fin 6 × Fin 6)).filter
            (fun p => 0 < triCount1v c v p.1 p.2.1 p.2.2)).card := by
    intro a ha
    have hne3 : a ≠ 3 := by intro h; subst h; simp at ha
    have hne4 : a ≠ 4 := by intro h; subst h; simp at ha
    have hne5 : a ≠ 5 := by intro h; subst h; simp at ha
    have hD3 := sum_O_deg_ne c v (a := 3) (k := a) hne3
    have hD4 := sum_O_deg_ne c v (a := 4) (k := a) hne4
    have hD5 := sum_O_deg_ne c v (a := 5) (k := a) hne5
    rw [Fin.sum_univ_six] at hD3 hD4 hD5
    have hz : ∀ (e b : Fin 6), 3 ≤ e.val → b.val < 3 → O c v e b a = 0 :=
      fun e b he hb => (hw e b a).2.2 ⟨Or.inr ⟨he, hb⟩, ha⟩
    rw [hz 3 0 (by decide) (by decide), hz 3 1 (by decide) (by decide), hz 3 2 (by decide) (by decide)] at hD3
    rw [hz 4 0 (by decide) (by decide), hz 4 1 (by decide) (by decide), hz 4 2 (by decide) (by decide)] at hD4
    rw [hz 5 0 (by decide) (by decide), hz 5 1 (by decide) (by decide), hz 5 2 (by decide) (by decide)] at hD5
    simp only [O_symm c v 4 3 a, O_symm c v 5 3 a, O_symm c v 5 4 a] at hD4 hD5
    have hM3 := mantel_O_le c v hM0 3 a
    have hM4 := mantel_O_le c v hM0 4 a
    have hM5 := mantel_O_le c v hM0 5 a
    have hno_both3 : 0 < O c v 3 4 a ∨ 0 < O c v 3 5 a := by omega
    have hno_both4 : 0 < O c v 3 4 a ∨ 0 < O c v 4 5 a := by omega
    have hno_both5 : 0 < O c v 3 5 a ∨ 0 < O c v 4 5 a := by omega
    have hle : ∀ e f : Fin 6, O c v e f a ≤ triCount1v c v a e f := by
      intro e f; unfold triCount1v; rw [O_symm c v a e f]; omega
    have ht1 : 0 < triCount1v c v a 3 4 ∨ 0 < triCount1v c v a 3 5 :=
      hno_both3.imp (fun h => lt_of_lt_of_le h (hle 3 4)) (fun h => lt_of_lt_of_le h (hle 3 5))
    have ht2' : 0 < triCount1v c v a 3 4 ∨ 0 < triCount1v c v a 4 5 :=
      hno_both4.imp (fun h => lt_of_lt_of_le h (hle 3 4)) (fun h => lt_of_lt_of_le h (hle 4 5))
    have ht3 : 0 < triCount1v c v a 3 5 ∨ 0 < triCount1v c v a 4 5 :=
      hno_both5.imp (fun h => lt_of_lt_of_le h (hle 3 5)) (fun h => lt_of_lt_of_le h (hle 4 5))
    by_cases p1 : 0 < triCount1v c v a 3 4 <;>
    by_cases p2 : 0 < triCount1v c v a 3 5 <;>
    by_cases p3 : 0 < triCount1v c v a 4 5
    all_goals simp_all [Finset.filter_insert, Finset.filter_singleton, Finset.card_insert_of_notMem]
  let P (a : Fin 6) : Finset (Fin 6 × Fin 6 × Fin 6) :=
    ({(a, 3, 4), (a, 3, 5), (a, 4, 5)} : Finset (Fin 6 × Fin 6 × Fin 6)).filter
      (fun p => 0 < triCount1v c v p.1 p.2.1 p.2.2)
  have hunion : P 0 ∪ P 1 ∪ P 2 = S := by
    ext p
    simp only [P, S, inOutTriples, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hdisj01 : Disjoint (P 0) (P 1) := by
    rw [Finset.disjoint_left]; intro p hp0 hp1
    simp only [P, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hp0 hp1
    rcases hp0.1 with rfl | rfl | rfl <;> simp at hp1
  have hdisj012 : Disjoint (P 0 ∪ P 1) (P 2) := by
    rw [Finset.disjoint_left]; intro p hp01 hp2
    simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hp01 hp2
    rcases hp2.1 with rfl | rfl | rfl <;> simp at hp01
  have h0 : 2 ≤ (P 0).card := hslice 0 (by decide)
  have h1 : 2 ≤ (P 1).card := hslice 1 (by decide)
  have h2 : 2 ≤ (P 2).card := hslice 2 (by decide)
  change 6 ≤ S.card
  rw [← hunion, Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01]
  omega

end Erdos811.BowtieOneVertexRigidity
