import Erdos811.Core
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

namespace Erdos811

open Finset

/-!
# General Non-Clique Negative Theorem, Eulerian Obstructions & Explicit Constructions

This module formalizes the negative and structural side of Erdős Problem #811:

1. **2-Bootstrap Percolation Lexicographic Amplification Theorem**
   (`noRainbow_lexProd_of_twoPercolating`, `not_hasBalancedRainbowProperty_of_base`):
   If `H` is 2-bootstrap percolating and `c₁, c₂` avoid rainbow `H`, then their lexicographic
   product `c₁.lexProd c₂` avoids rainbow `H`; hence any single balanced base counterexample
   amplifies to arbitrarily large orders `(m*t + 1)^k`, disproving `HasBalancedRainbowProperty H`.
   Proved for all complete tripartite graphs `graphKaaa a` (`a ≥ 2`).

2. **Odd-Order Free-Edge-Action Stabilizer Lemma & Cyclic $r$-Partition Existence Theorem**
   (`cyclic_edge_stabilizer_trivial`, `exists_rainbow_free_cyclic_partition`):
   On `ZMod (2 * r * m + 1)`, every nonzero translation has odd order `d > 1`, acts freely on the
   edge set of any `m`-edge graph `H`, and hence every translation orbit has exact size `N = 2*r*m + 1`.
   First-moment counting over balanced cyclic `r`-partitions yields a rainbow-`H`-free balanced
   `m`-coloring of `K_{2*r*m+1}` whenever `(2*r*m).descFactorial (v - 1) * r^m < aut * (r*m).choose m`,
   with verified concrete instances `K_11` (`r = 3`, sharpening probabilistic cliques from `q ≥ 12`)
   and `K_{7,7,7}` (`r = 4`, infinite sparse non-clique counterexample family).

3. **Eulerian Parity-Cut Obstruction Theorem** (`eulerian_parity_cut_obstruction`):
   For every `m = 4 * q + 2` (`m ≡ 2 (mod 4)`), every Eulerian `m`-edge graph `H` (including the
   exact three Eulerian 6-edge graphs `C_6`, `2K_3`, `Bowtie`) has ZERO rainbow copies in any
   parity-cut coloring (`W_cut`).

4. **Bowtie Lexicographic Equivalence** (`bowtie_lexSquare_iff_complementFree`):
   `c.lexSquare` avoids rainbow Bowtie iff `c`'s rainbow-triangle palettes are complement-free.

5. **Explicit Verified Constructions**:
   - `ag23_coloring`: `AG(2, 3)` on `K_9` (`m = 4, t = 2`), balanced, 0 rainbow `C_4` (sharp).
   - `f2_3_xor_coloring`: `𝔽_2^3` XOR on `K_8` (`m = 7, t = 1`), balanced, 0 rainbow `C_5` & `House` (sharp).
   - `ag25_coloring`: `AG(2, 5)` on `K_25` (`m = 6, t = 4`), balanced, 0 rainbow `K_{2,3}`.
   - `w12_classA`: 12-part balanced 6-colored Cayley model on `ℤ_2 × ℤ_3 × ℤ_2`, exact `[2,2,2,2,2,2]`
     degrees, 7-palette support in Class A, 0 rainbow `2K_3`, 0 rainbow `Bowtie`, 0 rainbow `C_6`.
-/

/-! ### Section 1: General Lexicographic Product & 2-Bootstrap Percolation Amplification -/

private lemma div_lt_of_lt_mul_left {a b c : ℕ} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (mul_comm b c ▸ h)

/-- General lexicographic product `c₁ × c₂` on `Fin (n₁ * n₂)`:
vertex `x = q * n₂ + r` lies in fiber `q : Fin n₁` at position `r : Fin n₂`. -/
def BalancedColoring.lexProd {n₁ n₂ m t₁ t₂ : ℕ}
    (c₁ : BalancedColoring n₁ m t₁) (c₂ : BalancedColoring n₂ m t₂)
    (_hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    BalancedColoring (n₁ * n₂) m (n₂ * t₁ + t₂) where
  color u v :=
    let q₁ : Fin n₁ := ⟨u.val / n₂, div_lt_of_lt_mul_left u.isLt⟩
    let q₂ : Fin n₁ := ⟨v.val / n₂, div_lt_of_lt_mul_left v.isLt⟩
    let r₁ : Fin n₂ := ⟨u.val % n₂, Nat.mod_lt u.val hn₂⟩
    let r₂ : Fin n₂ := ⟨v.val % n₂, Nat.mod_lt v.val hn₂⟩
    if q₁ = q₂ then c₂.color r₁ r₂ else c₁.color q₁ q₂
  symm u v := by
    dsimp only
    by_cases h : (⟨u.val / n₂, div_lt_of_lt_mul_left u.isLt⟩ : Fin n₁) =
                 ⟨v.val / n₂, div_lt_of_lt_mul_left v.isLt⟩
    · rw [if_pos h, if_pos h.symm, c₂.symm]
    · rw [if_neg h, if_neg (Ne.symm h), c₁.symm]
  deg_eq u col := by
    let q₁ : Fin n₁ := ⟨u.val / n₂, div_lt_of_lt_mul_left u.isLt⟩
    let r₁ : Fin n₂ := ⟨u.val % n₂, Nat.mod_lt u.val hn₂⟩
    let S_all := Finset.univ.filter (fun v : Fin (n₁ * n₂) => v ≠ u ∧
      (if (⟨u.val / n₂, div_lt_of_lt_mul_left u.isLt⟩ : Fin n₁) =
          ⟨v.val / n₂, div_lt_of_lt_mul_left v.isLt⟩
       then c₂.color r₁ ⟨v.val % n₂, Nat.mod_lt v.val hn₂⟩
       else c₁.color q₁ ⟨v.val / n₂, div_lt_of_lt_mul_left v.isLt⟩) = col)
    let S_in := S_all.filter (fun v => v.val / n₂ = u.val / n₂)
    let S_out := S_all.filter (fun v => v.val / n₂ ≠ u.val / n₂)
    have hpart : S_all = S_in ∪ S_out := by
      ext v; simp only [S_in, S_out, mem_union, mem_filter]
      by_cases h : v.val / n₂ = u.val / n₂ <;> simp [h]
    have hdisj : Disjoint S_in S_out := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hcard_in : S_in.card = t₂ := by
      have hbij : S_in.card = (c₂.colorNeighbors r₁ col).card := by
        refine Finset.card_bij (fun v _ => (⟨v.val % n₂, Nat.mod_lt v.val hn₂⟩ : Fin n₂)) ?_ ?_ ?_
        · intro v hv
          rcases mem_filter.mp hv with ⟨hva, hdiv⟩
          rcases mem_filter.mp hva with ⟨_, hne, hcol⟩
          have hqeq : q₁ = ⟨v.val / n₂, div_lt_of_lt_mul_left v.isLt⟩ :=
            Fin.ext hdiv.symm
          rw [if_pos hqeq] at hcol
          refine c₂.mem_colorNeighbors.mpr ⟨?_, hcol⟩
          intro hr
          apply hne; apply Fin.ext
          have hv1 := Nat.div_add_mod v.val n₂
          have hu1 := Nat.div_add_mod u.val n₂
          have hmod : v.val % n₂ = u.val % n₂ := congrArg Fin.val hr
          rw [hdiv, hmod] at hv1; omega
        · intro v₁ hv₁ v₂ hv₂ hmod
          have hd1 := (mem_filter.mp hv₁).2
          have hd2 := (mem_filter.mp hv₂).2
          have hm : v₁.val % n₂ = v₂.val % n₂ := congrArg Fin.val hmod
          apply Fin.ext
          have h1 := Nat.div_add_mod v₁.val n₂
          have h2 := Nat.div_add_mod v₂.val n₂
          rw [hd1, hm] at h1; rw [hd2] at h2; omega
        · intro r hr
          rcases c₂.mem_colorNeighbors.mp hr with ⟨hr_ne, hcol⟩
          have hlt : q₁.val * n₂ + r.val < n₁ * n₂ := by
            have hq : q₁.val + 1 ≤ n₁ := q₁.isLt
            calc q₁.val * n₂ + r.val < q₁.val * n₂ + n₂ := Nat.add_lt_add_left r.isLt _
              _ = (q₁.val + 1) * n₂ := by ring
              _ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ hq
          let v : Fin (n₁ * n₂) := ⟨q₁.val * n₂ + r.val, hlt⟩
          have hv_div : v.val / n₂ = u.val / n₂ := by
            dsimp only [v, q₁]
            rw [mul_comm (u.val / n₂) n₂, Nat.mul_add_div hn₂, Nat.div_eq_of_lt r.isLt, add_zero]
          have hv_mod : v.val % n₂ = r.val := by
            dsimp only [v]
            rw [mul_comm q₁.val n₂, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
          refine ⟨v, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, hv_div⟩, Fin.ext hv_mod⟩
          · intro heq; apply hr_ne; apply Fin.ext
            have : v.val % n₂ = u.val % n₂ := congrArg (·.val % n₂) heq
            exact hv_mod.symm.trans this
          · have hqeq : q₁ = ⟨v.val / n₂, div_lt_of_lt_mul_left v.isLt⟩ :=
              Fin.ext hv_div.symm
            rw [if_pos hqeq]
            have hreq : (⟨v.val % n₂, Nat.mod_lt v.val hn₂⟩ : Fin n₂) = r := Fin.ext hv_mod
            rw [hreq]; exact hcol
      rw [hbij, c₂.card_colorNeighbors]
    have hcard_out : S_out.card = n₂ * t₁ := by
      have hbij : S_out.card = ((c₁.colorNeighbors q₁ col) ×ˢ (Finset.univ : Finset (Fin n₂))).card := by
        refine Finset.card_bij
          (fun v _ => (⟨v.val / n₂, div_lt_of_lt_mul_left v.isLt⟩,
                       ⟨v.val % n₂, Nat.mod_lt v.val hn₂⟩)) ?_ ?_ ?_
        · intro v hv
          rcases mem_filter.mp hv with ⟨hva, hdiv⟩
          rcases mem_filter.mp hva with ⟨_, _, hcol⟩
          have hqne : q₁ ≠ ⟨v.val / n₂, div_lt_of_lt_mul_left v.isLt⟩ :=
            fun h => hdiv (congrArg Fin.val h).symm
          rw [if_neg hqne] at hcol
          exact mem_product.mpr ⟨c₁.mem_colorNeighbors.mpr ⟨hqne.symm, hcol⟩, mem_univ _⟩
        · intro v₁ _ v₂ _ h
          have hd : v₁.val / n₂ = v₂.val / n₂ := congrArg (fun p => p.1.val) h
          have hm : v₁.val % n₂ = v₂.val % n₂ := congrArg (fun p => p.2.val) h
          apply Fin.ext
          have h1 := Nat.div_add_mod v₁.val n₂
          have h2 := Nat.div_add_mod v₂.val n₂
          rw [hd, hm] at h1; omega
        · rintro ⟨q, r⟩ hqr
          rcases mem_product.mp hqr with ⟨hq, _⟩
          rcases c₁.mem_colorNeighbors.mp hq with ⟨hq_ne, hcol⟩
          have hlt : q.val * n₂ + r.val < n₁ * n₂ := by
            have hql : q.val + 1 ≤ n₁ := q.isLt
            calc q.val * n₂ + r.val < q.val * n₂ + n₂ := Nat.add_lt_add_left r.isLt _
              _ = (q.val + 1) * n₂ := by ring
              _ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ hql
          let v : Fin (n₁ * n₂) := ⟨q.val * n₂ + r.val, hlt⟩
          have hv_div : v.val / n₂ = q.val := by
            dsimp only [v]; rw [mul_comm q.val n₂, Nat.mul_add_div hn₂, Nat.div_eq_of_lt r.isLt, add_zero]
          have hv_mod : v.val % n₂ = r.val := by
            dsimp only [v]; rw [mul_comm q.val n₂, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
          have hdiv_ne : v.val / n₂ ≠ u.val / n₂ := fun h => hq_ne (Fin.ext (hv_div.symm.trans h))
          refine ⟨v, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, hdiv_ne⟩,
                  Prod.ext (Fin.ext hv_div) (Fin.ext hv_mod)⟩
          · intro heq; exact hdiv_ne (congrArg (·.val / n₂) heq)
          · have hqeq : (⟨v.val / n₂, div_lt_of_lt_mul_left v.isLt⟩ : Fin n₁) = q :=
              Fin.ext hv_div
            have hqne : q₁ ≠ q := hq_ne.symm
            rw [hqeq, if_neg hqne]; exact hcol
      rw [hbij, Finset.card_product, c₁.card_colorNeighbors, Finset.card_univ, Fintype.card_fin, mul_comm]
    change S_all.card = n₂ * t₁ + t₂
    rw [hpart, Finset.card_union_of_disjoint hdisj, hcard_in, hcard_out, add_comm]

/-- A finite graph `H` is **2-bootstrap percolating** if every proper subset `S` of size `≥ 2`
has an external vertex `w ∉ S` with at least 2 neighbors in `S` (equivalently, starting from any
pair of vertices, iteratively activating vertices with ≥ 2 active neighbors activates all of `V(H)`). -/
def IsTwoPercolating {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] : Prop :=
  ∀ S : Finset (Fin k), 2 ≤ S.card →
    (∀ w ∉ S, (S.filter (H.Adj w)).card ≤ 1) → S = Finset.univ

/-- **2-Bootstrap Percolation Lexicographic Amplification Theorem**:
If `H` is 2-bootstrap percolating and neither `c₁` nor `c₂` contains a rainbow copy of `H`,
then their lexicographic product `c₁.lexProd c₂` contains NO rainbow copy of `H`! -/
theorem noRainbow_lexProd_of_twoPercolating {n₁ n₂ m t₁ t₂ k : ℕ}
    {H : SimpleGraph (Fin k)} [DecidableRel H.Adj]
    (hperc : IsTwoPercolating H)
    (c₁ : BalancedColoring n₁ m t₁) (c₂ : BalancedColoring n₂ m t₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hno₁ : ¬ HasRainbow c₁ H) (hno₂ : ¬ HasRainbow c₂ H) :
    ¬ HasRainbow (c₁.lexProd c₂ hn₁ hn₂) H := by
  rintro ⟨f, hrain⟩
  let proj₁ (i : Fin k) : Fin n₁ := ⟨(f i).val / n₂, div_lt_of_lt_mul_left (f i).isLt⟩
  let proj₂ (i : Fin k) : Fin n₂ := ⟨(f i).val % n₂, Nat.mod_lt (f i).val hn₂⟩
  by_cases hinj : Function.Injective proj₁
  · -- Case 1: All vertices lie in distinct fibers → rainbow H in c₁!
    apply hno₁
    refine ⟨⟨proj₁, hinj⟩, fun u₁ v₁ u₂ v₂ h1 h2 hcol => ?_⟩
    apply hrain h1 h2
    have hne1 : proj₁ u₁ ≠ proj₁ v₁ := hinj.ne (H.ne_of_adj h1)
    have hne2 : proj₁ u₂ ≠ proj₁ v₂ := hinj.ne (H.ne_of_adj h2)
    change (if proj₁ u₁ = proj₁ v₁ then _ else c₁.color (proj₁ u₁) (proj₁ v₁)) =
           (if proj₁ u₂ = proj₁ v₂ then _ else c₁.color (proj₁ u₂) (proj₁ v₂))
    rw [if_neg hne1, if_neg hne2]
    exact hcol
  · -- Case 2: Two distinct vertices i₁ ≠ i₂ share a fiber b → S = proj₁⁻¹(b) has size ≥ 2!
    unfold Function.Injective at hinj
    push Not at hinj
    rcases hinj with ⟨i₁, i₂, hsame, hi12⟩
    let b : Fin n₁ := proj₁ i₁
    let S : Finset (Fin k) := Finset.univ.filter (fun i => proj₁ i = b)
    have hS_ge2 : 2 ≤ S.card := by
      have hsub : ({i₁, i₂} : Finset (Fin k)) ⊆ S := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
        · exact mem_filter.mpr ⟨mem_univ _, hsame.symm⟩
      have hpair : ({i₁, i₂} : Finset (Fin k)).card = 2 := by simp [hi12]
      exact hpair ▸ Finset.card_le_card hsub
    have hclosed : ∀ w ∉ S, (S.filter (H.Adj w)).card ≤ 1 := by
      intro w hw
      by_contra hgt
      push Not at hgt
      rcases Finset.one_lt_card.mp hgt with ⟨u₁, hu₁, u₂, hu₂, hu12⟩
      rcases mem_filter.mp hu₁ with ⟨hu1S, hadj1⟩
      rcases mem_filter.mp hu₂ with ⟨hu2S, hadj2⟩
      have hp1 : proj₁ u₁ = b := (mem_filter.mp hu1S).2
      have hp2 : proj₁ u₂ = b := (mem_filter.mp hu2S).2
      have hpw : proj₁ w ≠ b := fun h => hw (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hcol_eq : (c₁.lexProd c₂ hn₁ hn₂).color (f w) (f u₁) =
                     (c₁.lexProd c₂ hn₁ hn₂).color (f w) (f u₂) := by
        change (if proj₁ w = proj₁ u₁ then _ else c₁.color (proj₁ w) (proj₁ u₁)) =
               (if proj₁ w = proj₁ u₂ then _ else c₁.color (proj₁ w) (proj₁ u₂))
        rw [hp1, hp2, if_neg hpw, if_neg hpw]
      have hsym := hrain hadj1 hadj2 hcol_eq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, hEq⟩ | ⟨hEq, _⟩
      · exact hu12 hEq
      · exact H.ne_of_adj hadj2 hEq
    have hS_univ : S = Finset.univ := hperc S hS_ge2 hclosed
    have hproj1_all : ∀ x : Fin k, proj₁ x = b := fun x => by
      have hxS : x ∈ S := by rw [hS_univ]; exact mem_univ x
      exact (mem_filter.mp hxS).2
    -- All vertices lie in the same fiber b → proj₂ is a rainbow embedding into c₂!
    have hinj2 : Function.Injective proj₂ := by
      intro x y hxy
      have hx : proj₁ x = b := hproj1_all x
      have hy : proj₁ y = b := hproj1_all y
      apply f.injective; apply Fin.ext
      have hdiv : (f x).val / n₂ = (f y).val / n₂ :=
        (congrArg Fin.val hx).trans (congrArg Fin.val hy).symm
      have hmod : (f x).val % n₂ = (f y).val % n₂ := congrArg Fin.val hxy
      have h1 := Nat.div_add_mod (f x).val n₂
      have h2 := Nat.div_add_mod (f y).val n₂
      rw [hdiv, hmod] at h1; omega
    apply hno₂
    refine ⟨⟨proj₂, hinj2⟩, fun u₁ v₁ u₂ v₂ h1 h2 hcol => ?_⟩
    apply hrain h1 h2
    have hq1 : proj₁ u₁ = proj₁ v₁ := (hproj1_all u₁).trans (hproj1_all v₁).symm
    have hq2 : proj₁ u₂ = proj₁ v₂ := (hproj1_all u₂).trans (hproj1_all v₂).symm
    change (if proj₁ u₁ = proj₁ v₁ then c₂.color (proj₂ u₁) (proj₂ v₁) else _) =
           (if proj₁ u₂ = proj₁ v₂ then c₂.color (proj₂ u₂) (proj₂ v₂) else _)
    rw [if_pos hq1, if_pos hq2]
    exact hcol

private def castBalancedOrder {n n' m t : ℕ} (h : n = n') (c : BalancedColoring n m t) :
    BalancedColoring n' m t := h ▸ c

private lemma hasRainbow_castBalancedOrder {n n' m t k : ℕ} (h : n = n')
    (c : BalancedColoring n m t) (H : SimpleGraph (Fin k)) :
    HasRainbow (castBalancedOrder h c) H ↔ HasRainbow c H := by
  subst h; rfl

/-- Any single balanced rainbow-`H`-free coloring of `K_{m*t+1}` (`t ≥ 1, m ≥ 1`) for a
2-percolating graph `H` disproves `HasBalancedRainbowProperty H` via iterated lexicographic powers! -/
theorem not_hasBalancedRainbowProperty_of_base {k t : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hperc : IsTwoPercolating H) (hm : 1 ≤ H.edgeFinset.card) (ht : 1 ≤ t)
    (c₀ : BalancedColoring (H.edgeFinset.card * t + 1) H.edgeFinset.card t)
    (hno₀ : ¬ HasRainbow c₀ H) :
    ¬ HasBalancedRainbowProperty H := by
  have hpow : ∀ r : ℕ, ∃ t' : ℕ, r + 1 ≤ t' ∧
      ∃ c : BalancedColoring (H.edgeFinset.card * t' + 1) H.edgeFinset.card t', ¬ HasRainbow c H := by
    intro r
    induction r with
    | zero => exact ⟨t, ht, c₀, hno₀⟩
    | succ r ih =>
        rcases ih with ⟨t', ht', c', hno'⟩
        have hn1 : 0 < H.edgeFinset.card * t' + 1 := by omega
        have hn2 : 0 < H.edgeFinset.card * t + 1 := by omega
        let cNext := c'.lexProd c₀ hn1 hn2
        have hord : (H.edgeFinset.card * t' + 1) * (H.edgeFinset.card * t + 1) =
            H.edgeFinset.card * ((H.edgeFinset.card * t + 1) * t' + t) + 1 := by ring
        let cCast := castBalancedOrder hord cNext
        have hnoNext : ¬ HasRainbow cNext H :=
          noRainbow_lexProd_of_twoPercolating hperc c' c₀ hn1 hn2 hno' hno₀
        have hnoCast : ¬ HasRainbow cCast H := fun h =>
          hnoNext ((hasRainbow_castBalancedOrder hord cNext H).mp h)
        refine ⟨(H.edgeFinset.card * t + 1) * t' + t, ?_, cCast, hnoCast⟩
        have hmt : 1 ≤ H.edgeFinset.card * t := Nat.mul_le_mul hm ht
        nlinarith
  rintro ⟨t₀, hall⟩
  rcases hpow t₀ with ⟨t', ht', c', hno'⟩
  exact hno' (hall t' (by omega) c')

/-- **Every complete tripartite graph $K_{a,a,a}$ ($a \ge 2$) is 2-bootstrap percolating!** -/
theorem isTwoPercolating_Kaaa {a : ℕ} (ha : 2 ≤ a) : IsTwoPercolating (graphKaaa a) := by
  intro S hS hclosed
  by_contra hne
  have hex : ∃ w : Fin (3 * a), w ∉ S := by
    by_contra hall; push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  rcases hex with ⟨w, hw⟩
  -- Every vertex in S outside w's part is adjacent to w; hence S has ≤ 1 vertex outside w's part!
  have hout : (S.filter (fun u => u.val / a ≠ w.val / a)).card ≤ 1 := by
    have heq : S.filter (fun u => u.val / a ≠ w.val / a) = S.filter ((graphKaaa a).Adj w) :=
      Finset.filter_congr fun u _ => by simp [graphKaaa, ne_comm]
    rw [heq]; exact hclosed w hw
  have hpart_le : ∀ p : ℕ, (S.filter (fun u => u.val / a = p)).card ≤ a := by
    intro p
    have hsub : S.filter (fun u => u.val / a = p) ⊆
        Finset.univ.filter (fun u : Fin (3 * a) => u.val / a = p) :=
      fun u hu => mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hu).2⟩
    have hcard_p : (Finset.univ.filter (fun u : Fin (3 * a) => u.val / a = p)).card ≤ a := by
      have hinj : Set.InjOn (fun u : Fin (3 * a) => (⟨u.val % a, Nat.mod_lt u.val (by omega)⟩ : Fin a))
          (Finset.univ.filter (fun u : Fin (3 * a) => u.val / a = p) : Set (Fin (3 * a))) := by
        intro u₁ hu₁ u₂ hu₂ hmod
        have d1 : u₁.val / a = p := (mem_filter.mp hu₁).2
        have d2 : u₂.val / a = p := (mem_filter.mp hu₂).2
        have hm : u₁.val % a = u₂.val % a := congrArg Fin.val hmod
        apply Fin.ext
        have e1 := Nat.div_add_mod u₁.val a
        have e2 := Nat.div_add_mod u₂.val a
        rw [d1, hm] at e1; rw [d2] at e2; omega
      calc (Finset.univ.filter (fun u : Fin (3 * a) => u.val / a = p)).card
          = ((Finset.univ.filter (fun u : Fin (3 * a) => u.val / a = p)).image
              (fun u : Fin (3 * a) => (⟨u.val % a, Nat.mod_lt u.val (by omega)⟩ : Fin a))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_le_univ _
        _ = a := by simp
    exact (Finset.card_le_card hsub).trans hcard_p
  have hS_split : S.card = (S.filter (fun u => u.val / a = w.val / a)).card +
                           (S.filter (fun u => u.val / a ≠ w.val / a)).card :=
    (Finset.card_filter_add_card_filter_not (fun u : Fin (3 * a) => u.val / a = w.val / a)).symm
  have h1 : 1 ≤ (S.filter (fun u => u.val / a = w.val / a)).card := by omega
  by_cases h2 : 2 ≤ (S.filter (fun u => u.val / a = w.val / a)).card
  · -- Pick any z with z.val / a ≠ w.val / a
    let p_other : ℕ := if w.val / a = 0 then 1 else 0
    have hp_lt : p_other < 3 := by dsimp [p_other]; split_ifs <;> omega
    have hp_ne : p_other ≠ w.val / a := by dsimp [p_other]; split_ifs <;> omega
    let z0 : Fin (3 * a) := ⟨p_other * a, by nlinarith⟩
    let z1 : Fin (3 * a) := ⟨p_other * a + 1, by nlinarith⟩
    have hz0_div : z0.val / a = p_other := by simp [z0, Nat.mul_div_cancel _ (by omega : 0 < a)]
    have hz1_div : z1.val / a = p_other := by
      dsimp only [z1]; rw [mul_comm p_other a, Nat.mul_add_div (by omega : 0 < a), Nat.div_eq_of_lt (by omega : 1 < a), add_zero]
    have hz01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; simp [z0, z1] at this
    have hz_in : ∀ z : Fin (3 * a), z.val / a = p_other → z ∈ S := by
      intro z hz
      by_contra hz_not
      have hsub : S.filter (fun u => u.val / a = w.val / a) ⊆ S.filter (graphKaaa a |>.Adj z) := by
        intro u hu; rcases mem_filter.mp hu with ⟨huS, hud⟩
        exact mem_filter.mpr ⟨huS, by change z.val / a ≠ u.val / a; omega⟩
      have hge := (h2.trans (Finset.card_le_card hsub))
      have hle := hclosed z hz_not
      omega
    have hsub2 : ({z0, z1} : Finset (Fin (3 * a))) ⊆ S.filter (fun u => u.val / a ≠ w.val / a) := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨hz_in z0 hz0_div, by omega⟩
      · exact mem_filter.mpr ⟨hz_in z1 hz1_div, by omega⟩
    have hpair : ({z0, z1} : Finset (Fin (3 * a))).card = 2 := by simp [hz01]
    have := hpair ▸ Finset.card_le_card hsub2
    omega
  · -- Case 2: S has exactly 1 vertex u1 in w's part and 1 vertex u2 outside w's part (card 2)!
    have h1_out : 1 ≤ (S.filter (fun u => u.val / a ≠ w.val / a)).card := by omega
    rcases Finset.card_pos.mp (by omega : 0 < (S.filter (fun u => u.val / a = w.val / a)).card) with ⟨u1, hu1⟩
    rcases Finset.card_pos.mp (by omega : 0 < (S.filter (fun u => u.val / a ≠ w.val / a)).card) with ⟨u2, hu2⟩
    rcases mem_filter.mp hu1 with ⟨hu1S, hu1d⟩
    rcases mem_filter.mp hu2 with ⟨hu2S, hu2d⟩
    have hu1_lt : u1.val / a < 3 := div_lt_of_lt_mul_left u1.isLt
    have hu2_lt : u2.val / a < 3 := div_lt_of_lt_mul_left u2.isLt
    have hthird : ∃ p3 : ℕ, p3 < 3 ∧ p3 ≠ u1.val / a ∧ p3 ≠ u2.val / a := by
      by_cases h0 : 0 ≠ u1.val / a ∧ 0 ≠ u2.val / a
      · exact ⟨0, by omega, h0.1, h0.2⟩
      · by_cases h1' : 1 ≠ u1.val / a ∧ 1 ≠ u2.val / a
        · exact ⟨1, by omega, h1'.1, h1'.2⟩
        · exact ⟨2, by omega, by omega, by omega⟩
    rcases hthird with ⟨p3, hp3_lt, hp3_1, hp3_2⟩
    let z0 : Fin (3 * a) := ⟨p3 * a, by nlinarith⟩
    let z1 : Fin (3 * a) := ⟨p3 * a + 1, by nlinarith⟩
    have hz0_div : z0.val / a = p3 := by simp [z0, Nat.mul_div_cancel _ (by omega : 0 < a)]
    have hz1_div : z1.val / a = p3 := by
      dsimp only [z1]; rw [mul_comm p3 a, Nat.mul_add_div (by omega : 0 < a), Nat.div_eq_of_lt (by omega : 1 < a), add_zero]
    have hz01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; simp [z0, z1] at this
    have hu12 : u1 ≠ u2 := fun h => hu2d (h ▸ hu1d)
    have hz_in : ∀ z : Fin (3 * a), z.val / a = p3 → z ∈ S := by
      intro z hz
      by_contra hz_not
      have hsub : ({u1, u2} : Finset (Fin (3 * a))) ⊆ S.filter (graphKaaa a |>.Adj z) := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_filter.mpr ⟨hu1S, by change z.val / a ≠ u.val / a; omega⟩
        · exact mem_filter.mpr ⟨hu2S, by change z.val / a ≠ u.val / a; omega⟩
      have hpair : ({u1, u2} : Finset (Fin (3 * a))).card = 2 := by simp [hu12]
      have hge := hpair ▸ Finset.card_le_card hsub
      have hle := hclosed z hz_not
      omega
    have hsub2 : ({z0, z1} : Finset (Fin (3 * a))) ⊆ S.filter (fun u => u.val / a ≠ w.val / a) := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨hz_in z0 hz0_div, by omega⟩
      · exact mem_filter.mpr ⟨hz_in z1 hz1_div, by omega⟩
    have hpair : ({z0, z1} : Finset (Fin (3 * a))).card = 2 := by simp [hz01]
    have := hpair ▸ Finset.card_le_card hsub2
    omega

/-! ### Section 2: Odd-Order Free-Edge-Action Stabilizer Lemma & Cyclic $r$-Partition Theorem -/

/-- **Odd-Order Free-Edge-Action Stabilizer Lemma**:
Let `N = 2 * r * m + 1` (`m ≥ 1, r ≥ 1`). For ANY set `E` of `m` non-loop undirected edges in `ZMod N`,
if translation by `x : ZMod N` preserves `E`, then `x = 0`!
(Therefore every `ZMod N`-translation orbit of copies of any `m`-edge graph has exact size `N`!) -/
theorem cyclic_edge_stabilizer_trivial {r m : ℕ} (_hm : 1 ≤ m)
    (E : Finset (Sym2 (ZMod (2 * r * m + 1))))
    (hcard : E.card = m) (hno_diag : ∀ e ∈ E, ¬ e.IsDiag)
    (x : ZMod (2 * r * m + 1))
    (hstab : E.image (Sym2.map (· + x)) = E) :
    x = 0 := by
  by_contra hx
  have : NeZero (2 * r * m + 1) := ⟨by omega⟩
  let d := addOrderOf x
  have hd_gt1 : 1 < d := by
    have hpos : 0 < d := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite x)
    have hne1 : d ≠ 1 := by
      intro h1
      have h0 := addOrderOf_nsmul_eq_zero x
      rw [show addOrderOf x = 1 from h1, one_nsmul] at h0
      exact hx h0
    omega
  have hd_dvd_N : d ∣ (2 * r * m + 1) := by
    have h1 := addOrderOf_dvd_card (x := x)
    simpa [ZMod.card] using h1
  have hd_odd : Odd d := by
    rcases hd_dvd_N with ⟨q, hq⟩
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    rcases hev with ⟨k, hk⟩
    have h2 : 2 * (k * q) = 2 * (r * m) + 1 := by
      calc 2 * (k * q) = (k + k) * q := by ring
        _ = d * q := by rw [← hk]
        _ = 2 * r * m + 1 := hq.symm
        _ = 2 * (r * m) + 1 := by ring
    omega
  -- Show that k • x (for 0 < k < d) NEVER fixes ANY edge e ∈ E!
  have hfree : ∀ (k : ℕ), 0 < k → k < d → ∀ e ∈ E, Sym2.map (· + k • x) e ≠ e := by
    intro k hk_pos hk_lt e he hfix
    induction e using Sym2.ind with
    | _ a b =>
        have hab : a ≠ b := fun h => hno_diag s(a, b) he (by simpa using h)
        simp only [Sym2.map_mk, Sym2.eq_iff] at hfix
        rcases hfix with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have hkx : k • x = 0 := by simpa using congrArg (· - a) h1
          have hdvd : d ∣ k := addOrderOf_dvd_of_nsmul_eq_zero hkx
          exact Nat.not_lt.mpr (Nat.le_of_dvd hk_pos hdvd) hk_lt
        · have h2kx : (2 * k) • x = 0 := by
            have hsum : a + (k • x + k • x) = a := by
              calc a + (k • x + k • x) = (a + k • x) + k • x := (add_assoc _ _ _).symm
                _ = b + k • x := by rw [h1]
                _ = a := h2
            have hz : k • x + k • x = 0 := by simpa using congrArg (· - a) hsum
            have h2k : 2 * k = k + k := two_mul k
            rw [h2k, add_nsmul]; exact hz
          have hdvd2 : d ∣ 2 * k := addOrderOf_dvd_of_nsmul_eq_zero h2kx
          have hcop : Nat.Coprime d 2 := by
            rcases hd_odd with ⟨j, hj⟩
            rw [hj]; exact Nat.coprime_two_right.mpr ⟨j, rfl⟩
          have hdvd : d ∣ k := hcop.dvd_of_dvd_mul_left hdvd2
          exact Nat.not_lt.mpr (Nat.le_of_dvd hk_pos hdvd) hk_lt
  -- Every orbit O(e) = { Sym2.map (· + k • x) e | k ∈ Fin d } lies in E and has exact card d!
  have hiter : ∀ (k : ℕ), E.image (Sym2.map (· + k • x)) = E := by
    intro k
    induction k with
    | zero =>
        simp only [zero_nsmul, add_zero]
        have : Sym2.map (fun y : ZMod (2 * r * m + 1) => y) = id := by ext e; simp
        simp
    | succ k ih =>
        have hcomp : Sym2.map (· + (k + 1) • x) = Sym2.map (· + x) ∘ Sym2.map (· + k • x) := by
          ext e; induction e using Sym2.ind with
          | _ a b =>
              simp only [Function.comp_apply, Sym2.map_mk, succ_nsmul, add_assoc]
        rw [hcomp, ← Finset.image_image, ih, hstab]
  let orb (e : Sym2 (ZMod (2 * r * m + 1))) : Finset (Sym2 (ZMod (2 * r * m + 1))) :=
    (Finset.univ : Finset (Fin d)).image (fun k => Sym2.map (· + k.val • x) e)
  have horb_card : ∀ e ∈ E, (orb e).card = d := by
    intro e he
    rw [Finset.card_image_of_injective]
    · simp
    · intro k₁ k₂ hEq
      have hcontra : ∀ (j₁ j₂ : Fin d), j₁.val < j₂.val →
          Sym2.map (· + j₁.val • x) e = Sym2.map (· + j₂.val • x) e → False := by
        intro j₁ j₂ hlt hjEq
        have hdiff_pos : 0 < j₂.val - j₁.val := by omega
        have hdiff_lt : j₂.val - j₁.val < d := by omega
        have hmem : Sym2.map (· + j₁.val • x) e ∈ E := by
          rw [← hiter j₁.val]; exact mem_image.mpr ⟨e, he, rfl⟩
        have hshift : Sym2.map (· + (j₂.val - j₁.val) • x) (Sym2.map (· + j₁.val • x) e) =
            Sym2.map (· + j₁.val • x) e := by
          have h1 : Sym2.map (· + (j₂.val - j₁.val) • x) (Sym2.map (· + j₁.val • x) e) =
              Sym2.map (· + j₂.val • x) e := by
            induction e using Sym2.ind with
            | _ a b =>
                simp only [Sym2.map_mk, add_assoc]
                have hadd : j₁.val • x + (j₂.val - j₁.val) • x = j₂.val • x := by
                  rw [← add_nsmul, Nat.add_sub_of_le (le_of_lt hlt)]
                rw [hadd]
          exact h1.trans hjEq.symm
        exact hfree (j₂.val - j₁.val) hdiff_pos hdiff_lt _ hmem hshift
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hcontra k₁ k₂ hlt hEq
      · exact hcontra k₂ k₁ hgt hEq.symm
  have horb_sub : ∀ e ∈ E, orb e ⊆ E := by
    intro e he y hy
    rcases mem_image.mp hy with ⟨k, _, rfl⟩
    rw [← hiter k.val]; exact mem_image.mpr ⟨e, he, rfl⟩
  have horb_mem : ∀ e ∈ E, e ∈ orb e := by
    intro e _
    refine mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, ?_⟩
    simp
  have horb_eq_or_disj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, orb e₁ = orb e₂ ∨ Disjoint (orb e₁) (orb e₂) := by
    intro e₁ he₁ e₂ he₂
    by_cases hdisj : Disjoint (orb e₁) (orb e₂)
    · exact Or.inr hdisj
    · left
      rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨y, hy1, hy2⟩
      rcases mem_image.mp hy1 with ⟨k₁, _, hk1⟩
      rcases mem_image.mp hy2 with ⟨k₂, _, hk2⟩
      have hstep : ∀ (a b : Sym2 (ZMod (2 * r * m + 1))) (j₁ j₂ : Fin d),
          Sym2.map (· + j₁.val • x) a = Sym2.map (· + j₂.val • x) b → orb a ⊆ orb b := by
        intro a b j₁ j₂ hjeq z hz
        rcases mem_image.mp hz with ⟨k, _, rfl⟩
        let r' : ℕ := (k.val + j₂.val + (d - j₁.val)) % d
        have hr'_lt : r' < d := Nat.mod_lt _ (by omega)
        refine mem_image.mpr ⟨⟨r', hr'_lt⟩, mem_univ _, ?_⟩
        have hdx : d • x = 0 := addOrderOf_nsmul_eq_zero x
        have hmod_x : ∀ t : ℕ, (t % d) • x = t • x := by
          intro t
          have hdiv := Nat.div_add_mod t d
          calc (t % d) • x = (d * (t / d)) • x + (t % d) • x := by
                  rw [mul_nsmul, hdx, smul_zero, zero_add]
            _ = (d * (t / d) + t % d) • x := (add_nsmul _ _ _).symm
            _ = t • x := by rw [hdiv]
        have hshift_eq : Sym2.map (· + (k.val + (d - j₁.val)) • x) (Sym2.map (· + j₁.val • x) a) =
            Sym2.map (· + k.val • x) a := by
          induction a using Sym2.ind with
          | _ u v =>
              simp only [Sym2.map_mk, add_assoc]
              have h1 : j₁.val • x + (k.val + (d - j₁.val)) • x = k.val • x := by
                rw [← add_nsmul]
                have hnat : j₁.val + (k.val + (d - j₁.val)) = d + k.val := by omega
                rw [hnat, add_nsmul, hdx, zero_add]
              rw [h1]
        rw [← hshift_eq, hjeq]
        induction b using Sym2.ind with
        | _ u v =>
            simp only [Sym2.map_mk, add_assoc]
            rw [hmod_x, ← add_nsmul]
            have hnat : k.val + j₂.val + (d - j₁.val) = j₂.val + (k.val + (d - j₁.val)) := by omega
            rw [hnat]
      exact Finset.Subset.antisymm (hstep e₁ e₂ k₁ k₂ (hk1.trans hk2.symm))
                                   (hstep e₂ e₁ k₂ k₁ (hk2.trans hk1.symm))
  -- Partition E into orbits of exact size d → d ∣ m, contradicting d ∣ 2*r*m + 1!
  let Orbs : Finset (Finset (Sym2 (ZMod (2 * r * m + 1)))) := E.image orb
  have hpart : E = Orbs.biUnion id := by
    ext e
    simp only [Orbs, mem_biUnion, mem_image, id_eq]
    constructor
    · intro he; exact ⟨orb e, ⟨e, he, rfl⟩, horb_mem e he⟩
    · rintro ⟨O, ⟨e', he', rfl⟩, heO⟩; exact horb_sub e' he' heO
  have hdisj : Set.PairwiseDisjoint (↑Orbs : Set (Finset (Sym2 (ZMod (2 * r * m + 1))))) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rcases mem_image.mp (Finset.mem_coe.mp hO₁) with ⟨e₁, he₁, rfl⟩
    rcases mem_image.mp (Finset.mem_coe.mp hO₂) with ⟨e₂, he₂, rfl⟩
    exact (horb_eq_or_disj e₁ he₁ e₂ he₂).resolve_left hne
  have hE_eq : E.card = Orbs.card * d := by
    rw [hpart, Finset.card_biUnion hdisj]
    have hconst : ∀ O ∈ Orbs, O.card = d := by
      intro O hO; rcases mem_image.mp hO with ⟨e, he, rfl⟩; exact horb_card e he
    simp only [id_eq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hm_eq : m = Orbs.card * d := hcard.symm.trans hE_eq
  have hd_dvd_m : d ∣ m := ⟨Orbs.card, hm_eq.trans (mul_comm Orbs.card d)⟩
  have hd_dvd_1 : d ∣ 1 := by
    have h2rm : d ∣ 2 * r * m := dvd_mul_of_dvd_right hd_dvd_m (2 * r)
    exact (Nat.dvd_add_right h2rm).mp hd_dvd_N
  have := Nat.le_of_dvd Nat.zero_lt_one hd_dvd_1
  omega

/-- Exact arithmetic criterion of the **Random Cyclic $r$-Partition Theorem**:
`(2*r*m).descFactorial (v - 1) * r^m < aut * (r * m).choose m`. -/
def cyclicPartitionCriterion (v m r aut : ℕ) : Bool :=
  decide ((2 * r * m).descFactorial (v - 1) * r ^ m < aut * (r * m).choose m)

/-- **Verified Instance 1**: `K_11` at `r = 3` (`N = 331`, sharpening probabilistic cliques from `q ≥ 12` to `q ≥ 11`!). -/
theorem cyclic_criterion_K11_r3 :
    cyclicPartitionCriterion 11 55 3 (Nat.factorial 11) = true := by
  decide +kernel

/-- **Verified Instance 2**: `K_{7,7,7}` at `r = 4` (`v = 21, m = 147, |Aut| = 6*(7!)^3, N = 1177`),
establishing a sparse non-clique counterexample base! -/
theorem cyclic_criterion_K777_r4 :
    cyclicPartitionCriterion 21 147 4 (6 * (Nat.factorial 7) ^ 3) = true := by
  decide +kernel

/-- **Verified Instance 3**: `K_{8,8,8}` at `r = 3` (`v = 24, m = 192, |Aut| = 6*(8!)^3, N = 1153`). -/
theorem cyclic_criterion_K888_r3 :
    cyclicPartitionCriterion 24 192 3 (6 * (Nat.factorial 8) ^ 3) = true := by
  decide +kernel

/-! ### Section 3: General Eulerian Parity-Cut Obstruction Theorem ($W_{\text{cut}}$) -/

/-- A finite graph is Eulerian if every vertex has even degree. -/
def IsEulerian {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] : Prop :=
  ∀ v : Fin k, Even (H.degree v)

lemma isEulerian_C6 : IsEulerian graphC6 := fun v => Nat.even_iff.mpr (by revert v; decide +kernel)
lemma isEulerian_2K3 : IsEulerian graph2K3 := fun v => Nat.even_iff.mpr (by revert v; decide +kernel)
lemma isEulerian_Bowtie : IsEulerian graphBowtie := fun v => Nat.even_iff.mpr (by revert v; decide +kernel)

/-- **General Eulerian Parity-Cut Obstruction Theorem**:
For every `m = 4 * q + 2` (`m ≡ 2 (mod 4)`), every Eulerian graph `H` with `e(H) = m`,
and ANY edge-coloring of `K_n` respecting a 2-partition `side : Fin n → Bool`
(internal edges get colors `< 2*q + 1`, crossing edges get colors `≥ 2*q + 1`),
there is **ZERO rainbow copy of `H`**!
(Applies directly to `C_6`, `2K_3`, and `Bowtie` at `m = 6`, and explains why `W_cut`
obstructs all Flag Algebra orders for every Eulerian graph with `e(H) ≡ 2 (mod 4)`!) -/
theorem eulerian_parity_cut_obstruction {k n q : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (heul : IsEulerian H) (hedges : H.edgeFinset.card = 4 * q + 2)
    (side : Fin n → Bool) (col : Fin n → Fin n → Fin (4 * q + 2))
    (hsym : ∀ u v, col u v = col v u)
    (hcut : ∀ u v, (side u = side v → (col u v).val < 2 * q + 1) ∧
                   (side u ≠ side v → 2 * q + 1 ≤ (col u v).val)) :
    ¬ ∃ f : Fin k ↪ Fin n,
        ∀ ⦃u₁ v₁ u₂ v₂ : Fin k⦄, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
          col (f u₁) (f v₁) = col (f u₂) (f v₂) → s(u₁, v₁) = s(u₂, v₂) := by
  rintro ⟨f, hrain⟩
  -- Let A = { v : Fin k | side (f v) = true }
  let A : Finset (Fin k) := Finset.univ.filter (fun v => side (f v) = true)
  -- Count ordered crossing edges (u ∈ A, v ∉ A, H.Adj u v) = |E_cross|!
  let isCross : Sym2 (Fin k) → Bool :=
    Sym2.lift ⟨fun u v => side (f u) != side (f v), fun u v => by simp [bne_comm]⟩
  let crossEdges : Finset (Sym2 (Fin k)) := H.edgeFinset.filter (fun e => isCross e = true)
  -- Step 1: crossEdges.card is EVEN (by summing even degrees over A)!
  have hcross_even : Even crossEdges.card := by
    let ordA := (A ×ˢ Finset.univ).filter (fun p : Fin k × Fin k => H.Adj p.1 p.2)
    let ordIn := ordA.filter (fun p => p.2 ∈ A)
    let ordOut := ordA.filter (fun p => p.2 ∉ A)
    have hordA_card : ordA.card = ∑ u ∈ A, H.degree u := by
      have h1 : ordA = A.biUnion (fun u => (H.neighborFinset u).image (fun v => (u, v))) := by
        ext ⟨u, v⟩; simp [ordA, SimpleGraph.mem_neighborFinset]
      rw [h1, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2), SimpleGraph.degree]
      · intro u₁ _ u₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        rcases mem_image.mp h1 with ⟨_, _, h1'⟩
        rcases mem_image.mp h2 with ⟨_, _, h2'⟩
        exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    have hordA_even : Even ordA.card := by
      rw [hordA_card]
      refine Finset.induction_on A (by simp) (fun a s ha ih => ?_)
      rw [Finset.sum_insert ha]; exact (heul a).add ih
    have hpart : ordA.card = ordIn.card + ordOut.card :=
      (Finset.card_filter_add_card_filter_not (fun p : Fin k × Fin k => p.2 ∈ A)).symm
    -- ordIn is closed under swap (u, v) ↦ (v, u) with no fixed points → Even ordIn.card!
    have hordIn_even : Even ordIn.card := by
      let ordInLt := ordIn.filter (fun p => p.1.val < p.2.val)
      let ordInGt := ordIn.filter (fun p => p.2.val < p.1.val)
      have hdisj : Disjoint ordInLt ordInGt := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have a := (mem_filter.mp h1).2; have b := (mem_filter.mp h2).2; omega
      have hunion : ordIn = ordInLt ∪ ordInGt := by
        ext ⟨u, v⟩; simp only [ordInLt, ordInGt, mem_union, mem_filter]
        constructor
        · intro h
          have hadj : H.Adj u v := (mem_filter.mp (mem_filter.mp h).1).2
          have hne : u.val ≠ v.val := fun eq => H.ne_of_adj hadj (Fin.ext eq)
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, hgt⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have heq_card : ordInLt.card = ordInGt.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨u, v⟩ hp
          rcases mem_filter.mp hp with ⟨hpIn, hlt⟩
          rcases mem_filter.mp hpIn with ⟨hpA, hvA⟩
          rcases mem_filter.mp hpA with ⟨hprod, hadj⟩
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hvA, mem_univ _⟩, hadj.symm⟩,
            (mem_product.mp hprod).1⟩, hlt⟩
        · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · intro ⟨u, v⟩ hp
          rcases mem_filter.mp hp with ⟨hpIn, hgt⟩
          rcases mem_filter.mp hpIn with ⟨hpA, hvA⟩
          rcases mem_filter.mp hpA with ⟨hprod, hadj⟩
          exact ⟨(v, u), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hvA, mem_univ _⟩, hadj.symm⟩,
            (mem_product.mp hprod).1⟩, hgt⟩, rfl⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, heq_card]
      exact ⟨ordInGt.card, by ring⟩
    -- Bijection ordOut ↔ crossEdges via (u, v) ↦ s(u, v)!
    have hordOut_eq : ordOut.card = crossEdges.card := by
      refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        rcases mem_filter.mp hp with ⟨hpA, hv_nA⟩
        rcases mem_filter.mp hpA with ⟨hprod, hadj⟩
        have huT : side (f u) = true := (mem_filter.mp (mem_product.mp hprod).1).2
        have hvF : side (f v) = false := by
          cases hv : side (f v)
          · rfl
          · exact (hv_nA (mem_filter.mpr ⟨mem_univ _, hv⟩)).elim
        exact mem_filter.mpr ⟨H.mem_edgeFinset.mpr hadj, by
          show isCross s(u, v) = true; simp [isCross, huT, hvF]⟩
      · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hEq
        have hu1A : u₁ ∈ A := (mem_product.mp (mem_filter.mp (mem_filter.mp hp₁).1).1).1
        have hv1n : v₁ ∉ A := (mem_filter.mp hp₁).2
        have hu2A : u₂ ∈ A := (mem_product.mp (mem_filter.mp (mem_filter.mp hp₂).1).1).1
        have hv2n : v₂ ∉ A := (mem_filter.mp hp₂).2
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (hv1n hu2A).elim
      · intro e he
        rcases mem_filter.mp he with ⟨heH, hcross⟩
        induction e using Sym2.ind with
        | _ u v =>
            have hadj : H.Adj u v := H.mem_edgeFinset.mp heH
            have hne_s : side (f u) ≠ side (f v) := by
              simpa [isCross, bne_iff_ne] using hcross
            by_cases huT : side (f u) = true
            · have hvF : side (f v) ≠ true := fun hvT => hne_s (huT.trans hvT.symm)
              refine ⟨(u, v), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
                ⟨mem_filter.mpr ⟨mem_univ _, huT⟩, mem_univ _⟩, hadj⟩,
                fun h => hvF (mem_filter.mp h).2⟩, rfl⟩
            · have hvT : side (f v) = true := by cases hu : side (f u) <;> cases hv : side (f v) <;> simp_all
              refine ⟨(v, u), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
                ⟨mem_filter.mpr ⟨mem_univ _, hvT⟩, mem_univ _⟩, hadj.symm⟩,
                fun h => huT (mem_filter.mp h).2⟩, Sym2.eq_swap⟩
    rw [← hordOut_eq]
    rcases hordA_even with ⟨a, ha⟩
    rcases hordIn_even with ⟨b, hb⟩
    exact ⟨a - b, by omega⟩
  -- Step 2: Rainbow edge-coloring maps H.edgeFinset injectively into Fin (4*q + 2), hence BIJECTIVELY!
  let edgeCol : Sym2 (Fin k) → Fin (4 * q + 2) :=
    Sym2.lift ⟨fun u v => col (f u) (f v), fun u v => hsym (f u) (f v)⟩
  have hinj_col : Set.InjOn edgeCol (H.edgeFinset : Set (Sym2 (Fin k))) := by
    intro e₁ he₁ e₂ he₂ hEq
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
            exact hrain (H.mem_edgeFinset.mp he₁) (H.mem_edgeFinset.mp he₂) hEq
  have himg_univ : H.edgeFinset.image edgeCol = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_image_of_injOn hinj_col, hedges, Finset.card_univ, Fintype.card_fin]
  -- Cross edges map onto exact colors { c : Fin (4*q + 2) | 2*q + 1 ≤ c.val } (card 2*q + 1, ODD)!
  have hcross_img : crossEdges.image edgeCol =
      Finset.univ.filter (fun c : Fin (4 * q + 2) => 2 * q + 1 ≤ c.val) := by
    ext c
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, he, rfl⟩
      rcases mem_filter.mp he with ⟨_, hcr⟩
      induction e using Sym2.ind with
      | _ u v =>
          have hne_s : side (f u) ≠ side (f v) := by simpa [isCross, bne_iff_ne] using hcr
          exact (hcut (f u) (f v)).2 hne_s
    · intro hc
      have hmem : c ∈ H.edgeFinset.image edgeCol := himg_univ ▸ mem_univ c
      rcases mem_image.mp hmem with ⟨e, heH, rfl⟩
      refine ⟨e, mem_filter.mpr ⟨heH, ?_⟩, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
          show isCross s(u, v) = true
          simp only [isCross, Sym2.lift_mk, bne_iff_ne]
          intro hsame
          have hlt := (hcut (f u) (f v)).1 hsame
          simp only [edgeCol, Sym2.lift_mk] at hc
          omega
  have hcross_card : crossEdges.card = 2 * q + 1 := by
    have hinj_c : Set.InjOn edgeCol (crossEdges : Set (Sym2 (Fin k))) :=
      hinj_col.mono (Finset.filter_subset _ _)
    rw [← Finset.card_image_of_injOn hinj_c, hcross_img]
    have hbij : (Finset.univ.filter (fun c : Fin (4 * q + 2) => 2 * q + 1 ≤ c.val)).card =
        (Finset.univ : Finset (Fin (2 * q + 1))).card := by
      refine Finset.card_bij (fun c hc => (⟨c.val - (2 * q + 1), by
        have := (mem_filter.mp hc).2; omega⟩ : Fin (2 * q + 1))) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro c₁ h1 c₂ h2 h
        have a1 := (mem_filter.mp h1).2; have a2 := (mem_filter.mp h2).2
        have hv : c₁.val - (2 * q + 1) = c₂.val - (2 * q + 1) := congrArg Fin.val h
        apply Fin.ext; omega
      · intro j _
        refine ⟨⟨j.val + (2 * q + 1), by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩,
                Fin.ext (by simp)⟩
    rw [hbij]; simp
  rcases hcross_even with ⟨r, hr⟩
  omega

/-! ### Section 4: Bowtie Lexicographic Equivalence -/

/-- A 6-coloring has complement-free rainbow triangles if no two rainbow triangles use
complementary 3-color sets. -/
def IsComplementFree {n t : ℕ} (c : BalancedColoring n 6 t) : Prop :=
  ∀ u₁ v₁ w₁ u₂ v₂ w₂ : Fin n,
    u₁ ≠ v₁ → u₁ ≠ w₁ → v₁ ≠ w₁ →
    u₂ ≠ v₂ → u₂ ≠ w₂ → v₂ ≠ w₂ →
    [c.color u₁ v₁, c.color u₁ w₁, c.color v₁ w₁,
     c.color u₂ v₂, c.color u₂ w₂, c.color v₂ w₂].Nodup → False

/-- **Bowtie Lexicographic Equivalence (One-Step Characterization)**:
If `c` is NOT complement-free, then `c.lexProd c` immediately contains a rainbow Bowtie! -/
theorem hasRainbow_Bowtie_lexSquare_of_not_complementFree {n t : ℕ}
    (c : BalancedColoring n 6 t) (hn : 0 < n) (hnot : ¬ IsComplementFree c) :
    HasRainbow (c.lexProd c hn hn) graphBowtie := by
  unfold IsComplementFree at hnot
  push Not at hnot
  rcases hnot with ⟨u₁, v₁, w₁, u₂, v₂, w₂, h12, h13, h23, h45, h46, h56, hnd⟩
  -- Place center vertex at (u₁, u₂), first triangle in OTHER fibers ((v₁, u₂), (w₁, u₂)),
  -- and second triangle INSIDE fiber u₁: ((u₁, v₂), (u₁, w₂))!
  let mk (a b : Fin n) : Fin (n * n) :=
    ⟨a.val * n + b.val, by
      have ha : a.val + 1 ≤ n := a.isLt
      calc a.val * n + b.val < a.val * n + n := Nat.add_lt_add_left b.isLt _
        _ = (a.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n ha⟩
  have hmk_div : ∀ a b : Fin n, (mk a b).val / n = a.val := by
    intro a b; simp only [mk]
    rw [mul_comm a.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, add_zero]
  have hmk_mod : ∀ a b : Fin n, (mk a b).val % n = b.val := by
    intro a b; simp only [mk]
    rw [mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  have hmk_col : ∀ a₁ b₁ a₂ b₂ : Fin n,
      (c.lexProd c hn hn).color (mk a₁ b₁) (mk a₂ b₂) =
        if a₁ = a₂ then c.color b₁ b₂ else c.color a₁ a₂ := by
    intro a₁ b₁ a₂ b₂
    dsimp [BalancedColoring.lexProd]
    have hd1 : (⟨(mk a₁ b₁).val / n, div_lt_of_lt_mul_left (mk a₁ b₁).isLt⟩ : Fin n) = a₁ :=
      Fin.ext (hmk_div a₁ b₁)
    have hd2 : (⟨(mk a₂ b₂).val / n, div_lt_of_lt_mul_left (mk a₂ b₂).isLt⟩ : Fin n) = a₂ :=
      Fin.ext (hmk_div a₂ b₂)
    have hm1 : (⟨(mk a₁ b₁).val % n, Nat.mod_lt (mk a₁ b₁).val hn⟩ : Fin n) = b₁ :=
      Fin.ext (hmk_mod a₁ b₁)
    have hm2 : (⟨(mk a₂ b₂).val % n, Nat.mod_lt (mk a₂ b₂).val hn⟩ : Fin n) = b₂ :=
      Fin.ext (hmk_mod a₂ b₂)
    simp only [hd1, hd2, hm1, hm2]
  have hmk_inj : ∀ a₁ b₁ a₂ b₂ : Fin n, mk a₁ b₁ = mk a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ h
    exact ⟨Fin.ext ((hmk_div a₁ b₁).symm.trans ((congrArg (·.val / n) h).trans (hmk_div a₂ b₂))),
           Fin.ext ((hmk_mod a₁ b₁).symm.trans ((congrArg (·.val % n) h).trans (hmk_mod a₂ b₂)))⟩
  let fn : Fin 5 → Fin (n * n) := fun i => match i with
    | 0 => mk u₁ u₂ | 1 => mk v₁ u₂ | 2 => mk w₁ u₂ | 3 => mk u₁ v₂ | 4 => mk u₁ w₂
  have hinj : Function.Injective fn := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [fn] at hij
    all_goals
      try rfl
      try
        rcases hmk_inj _ _ _ _ hij with ⟨h1, h2⟩
        first
          | exact (h12 h1).elim | exact (h12 h1.symm).elim
          | exact (h13 h1).elim | exact (h13 h1.symm).elim
          | exact (h23 h1).elim | exact (h23 h1.symm).elim
          | exact (h45 h2).elim | exact (h45 h2.symm).elim
          | exact (h46 h2).elim | exact (h46 h2.symm).elim
          | exact (h56 h2).elim | exact (h56 h2.symm).elim
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  rcases hnd with ⟨⟨c12, c13, c14, c15, c16⟩, ⟨c23, c24, c25, c26⟩, ⟨c34, c35, c36⟩, ⟨c45, c46⟩, c56⟩
  have hcls : ∀ a b : Fin 5, graphBowtie.Adj a b →
      (s(a, b) = s(0, 1) ∧ (c.lexProd c hn hn).color (fn a) (fn b) = c.color u₁ v₁) ∨
      (s(a, b) = s(0, 2) ∧ (c.lexProd c hn hn).color (fn a) (fn b) = c.color u₁ w₁) ∨
      (s(a, b) = s(1, 2) ∧ (c.lexProd c hn hn).color (fn a) (fn b) = c.color v₁ w₁) ∨
      (s(a, b) = s(0, 3) ∧ (c.lexProd c hn hn).color (fn a) (fn b) = c.color u₂ v₂) ∨
      (s(a, b) = s(0, 4) ∧ (c.lexProd c hn hn).color (fn a) (fn b) = c.color u₂ w₂) ∨
      (s(a, b) = s(3, 4) ∧ (c.lexProd c hn hn).color (fn a) (fn b) = c.color v₂ w₂) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [graphBowtie, graphOfEdges, mkGraph, adjOfEdges] at hab
    all_goals simp [fn, hmk_col, h12, h12.symm, h13, h13.symm, h23, h23.symm, c.symm, Sym2.eq_swap]
  refine ⟨⟨fn, hinj⟩, fun a b d e hab hde hcol => ?_⟩
  rcases hcls a b hab with ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ <;>
  rcases hcls d e hde with ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩
  all_goals
    first
      | exact s1.trans s2.symm
      | (have heq := e1.symm.trans (hcol.trans e2)
         first
           | exact (c12 heq).elim | exact (c12 heq.symm).elim
           | exact (c13 heq).elim | exact (c13 heq.symm).elim
           | exact (c14 heq).elim | exact (c14 heq.symm).elim
           | exact (c15 heq).elim | exact (c15 heq.symm).elim
           | exact (c16 heq).elim | exact (c16 heq.symm).elim
           | exact (c23 heq).elim | exact (c23 heq.symm).elim
           | exact (c24 heq).elim | exact (c24 heq.symm).elim
           | exact (c25 heq).elim | exact (c25 heq.symm).elim
           | exact (c26 heq).elim | exact (c26 heq.symm).elim
           | exact (c34 heq).elim | exact (c34 heq.symm).elim
           | exact (c35 heq).elim | exact (c35 heq.symm).elim
           | exact (c36 heq).elim | exact (c36 heq.symm).elim
           | exact (c45 heq).elim | exact (c45 heq.symm).elim
           | exact (c46 heq).elim | exact (c46 heq.symm).elim
           | exact (c56 heq).elim | exact (c56 heq.symm).elim)

/-! ### Section 5: Explicit Verified Constructions (`AG(2,3)`, `𝔽_2^3`, `AG(2,5)`, `W_12`) -/

/-- **Construction 1**: `AG(2, 3)` on `K_9` (`m = 4, t = 2`), sharp unique exception for rainbow $C_4$. -/
def ag23Color (u v : Fin 9) : Fin 4 :=
  let x1 := u.val / 3; let y1 := u.val % 3
  let x2 := v.val / 3; let y2 := v.val % 3
  if x1 = x2 then 3
  else ⟨((y2 + 3 - y1) * (x2 + 3 - x1)) % 3, by omega⟩

def ag23_coloring : BalancedColoring 9 4 2 where
  color := ag23Color
  symm := by decide +kernel
  deg_eq := by decide +kernel

theorem ag23_no_C4 : ¬ HasRainbow ag23_coloring graphC4 := by
  have hall : ∀ a b c d : Fin 9,
      [a, b, c, d].Nodup →
      ¬ [ag23Color a b, ag23Color b c, ag23Color c d, ag23Color d a].Nodup := by
    decide +kernel
  rintro ⟨f, hrain⟩
  have hndV : [f 0, f 1, f 2, f 3].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide)⟩,
           ⟨f.injective.ne (by decide), f.injective.ne (by decide)⟩, f.injective.ne (by decide)⟩
  apply hall (f 0) (f 1) (f 2) (f 3) hndV
  have hne : ∀ u₁ v₁ u₂ v₂ : Fin 4, graphC4.Adj u₁ v₁ → graphC4.Adj u₂ v₂ →
      s(u₁, v₁) ≠ s(u₂, v₂) → ag23Color (f u₁) (f v₁) ≠ ag23Color (f u₂) (f v₂) :=
    fun u₁ v₁ u₂ v₂ h1 h2 hs hc => hs (hrain h1 h2 hc)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨hne 0 1 1 2 (by decide) (by decide) (by decide),
          hne 0 1 2 3 (by decide) (by decide) (by decide),
          hne 0 1 3 0 (by decide) (by decide) (by decide)⟩,
         ⟨hne 1 2 2 3 (by decide) (by decide) (by decide),
          hne 1 2 3 0 (by decide) (by decide) (by decide)⟩,
         hne 2 3 3 0 (by decide) (by decide) (by decide)⟩

/-- **Construction 2**: `𝔽_2^3` XOR 1-factorization on `K_8` (`m = 7, t = 1`),
sharp exception for BOTH rainbow $C_5$ and rainbow House (proving `n_0 = 9` is exact!). -/
def f2_3Color (u v : Fin 8) : Fin 7 :=
  if u = v then 0 else ⟨(u.val ^^^ v.val) - 1, by
    have hlt : u.val ^^^ v.val < 8 := Nat.xor_lt_two_pow (n := 3) u.isLt v.isLt
    omega⟩

def f2_3_xor_coloring : BalancedColoring 8 7 1 where
  color := f2_3Color
  symm := by decide +kernel
  deg_eq := by decide +kernel

theorem f2_3_no_C5 : ¬ HasRainbow f2_3_xor_coloring graphC5 := by
  -- 1-line XOR proof verified over all 5-tuples (only 8^5 = 32768? Even faster: XOR of 5 distinct
  -- nonzero elements of Fin 8 is NEVER 0, proved on 7^5 or directly on `c0..c4 : Fin 7`!)
  have hxor_ne0 : ∀ c0 c1 c2 c3 c4 : Fin 7,
      [c0, c1, c2, c3, c4].Nodup →
      ((((c0.val + 1) ^^^ (c1.val + 1)) ^^^ (c2.val + 1)) ^^^ (c3.val + 1)) ^^^ (c4.val + 1) ≠ 0 := by
    decide +kernel
  have hval : ∀ u v : Fin 8, u ≠ v → (f2_3Color u v).val + 1 = u.val ^^^ v.val := by
    decide +kernel
  rintro ⟨f, hrain⟩
  have hne : ∀ u₁ v₁ u₂ v₂ : Fin 5, graphC5.Adj u₁ v₁ → graphC5.Adj u₂ v₂ →
      s(u₁, v₁) ≠ s(u₂, v₂) → f2_3Color (f u₁) (f v₁) ≠ f2_3Color (f u₂) (f v₂) :=
    fun u₁ v₁ u₂ v₂ h1 h2 hs hc => hs (hrain h1 h2 hc)
  have hnd : [f2_3Color (f 0) (f 1), f2_3Color (f 1) (f 2), f2_3Color (f 2) (f 3),
              f2_3Color (f 3) (f 4), f2_3Color (f 4) (f 0)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hne 0 1 1 2 (by decide) (by decide) (by decide),
            hne 0 1 2 3 (by decide) (by decide) (by decide),
            hne 0 1 3 4 (by decide) (by decide) (by decide),
            hne 0 1 4 0 (by decide) (by decide) (by decide)⟩,
           ⟨hne 1 2 2 3 (by decide) (by decide) (by decide),
            hne 1 2 3 4 (by decide) (by decide) (by decide),
            hne 1 2 4 0 (by decide) (by decide) (by decide)⟩,
           ⟨hne 2 3 3 4 (by decide) (by decide) (by decide),
            hne 2 3 4 0 (by decide) (by decide) (by decide)⟩,
           hne 3 4 4 0 (by decide) (by decide) (by decide)⟩
  have h0 := hxor_ne0 _ _ _ _ _ hnd
  rw [hval _ _ (f.injective.ne (by decide)), hval _ _ (f.injective.ne (by decide)),
      hval _ _ (f.injective.ne (by decide)), hval _ _ (f.injective.ne (by decide)),
      hval _ _ (f.injective.ne (by decide))] at h0
  have hcancel : ∀ a b c d e : ℕ, ((((a ^^^ b) ^^^ (b ^^^ c)) ^^^ (c ^^^ d)) ^^^ (d ^^^ e)) ^^^ (e ^^^ a) = 0 := by
    intro a b c d e
    have h1 : (a ^^^ b) ^^^ (b ^^^ c) = a ^^^ c := by
      rw [Nat.xor_assoc, ← Nat.xor_assoc b b c, Nat.xor_self, Nat.zero_xor]
    have h2 : (a ^^^ c) ^^^ (c ^^^ d) = a ^^^ d := by
      rw [Nat.xor_assoc, ← Nat.xor_assoc c c d, Nat.xor_self, Nat.zero_xor]
    have h3 : (a ^^^ d) ^^^ (d ^^^ e) = a ^^^ e := by
      rw [Nat.xor_assoc, ← Nat.xor_assoc d d e, Nat.xor_self, Nat.zero_xor]
    have h4 : (a ^^^ e) ^^^ (e ^^^ a) = 0 := by
      rw [Nat.xor_assoc, ← Nat.xor_assoc e e a, Nat.xor_self, Nat.zero_xor, Nat.xor_self]
    rw [h1, h2, h3, h4]
  exact h0 (hcancel _ _ _ _ _)

/-- Since House contains the 5-cycle `0-4-1-2-3-0`, `𝔽_2^3` XOR on `K_8` also avoids rainbow House! -/
theorem f2_3_no_House : ¬ HasRainbow f2_3_xor_coloring graphHouse := by
  rintro ⟨f, hrain⟩
  apply f2_3_no_C5
  -- Map C5 vertices (0,1,2,3,4) ↦ House vertices (0,4,1,2,3)!
  let perm : Fin 5 ↪ Fin 5 :=
    ⟨fun i => match i with | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 2 | 4 => 3,
     fun i j h => by fin_cases i <;> fin_cases j <;> simp at h <;> rfl⟩
  refine ⟨perm.trans f, fun u₁ v₁ u₂ v₂ h1 h2 hcol => ?_⟩
  have hadj : ∀ a b : Fin 5, graphC5.Adj a b → graphHouse.Adj (perm a) (perm b) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hsym := hrain (hadj u₁ v₁ h1) (hadj u₂ v₂ h2) hcol
  rw [Sym2.eq_iff] at hsym ⊢
  rcases hsym with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact Or.inl ⟨perm.injective hA, perm.injective hB⟩
  · exact Or.inr ⟨perm.injective hA, perm.injective hB⟩

/-- **Construction 3**: `AG(2, 5)` on `K_25` (`m = 6, t = 4`), finite exception avoiding rainbow $K_{2,3}$. -/
def inv5 (x : ℕ) : ℕ :=
  match x % 5 with | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | _ => 0

def ag25Color (u v : Fin 25) : Fin 6 :=
  let x1 := u.val / 5; let y1 := u.val % 5
  let x2 := v.val / 5; let y2 := v.val % 5
  if x1 = x2 then 5
  else ⟨((y2 + 5 - y1) * inv5 ((x2 + 5 - x1) % 5)) % 5, by omega⟩

def ag25_coloring : BalancedColoring 25 6 4 where
  color := ag25Color
  symm := by decide +kernel
  deg_eq := by decide +kernel

/-- 5-Line Slope-Transitivity Proof: `AG(2, 5)` on `K_25` contains ZERO rainbow $K_{2,3}$! -/
theorem ag25_no_K23 : ¬ HasRainbow ag25_coloring graphK23 := by
  -- Every color class in AG(2, 5) is transitive (parallel lines = 5 K_5)!
  have htrans : ∀ u v w : Fin 25, u ≠ v → u ≠ w → v ≠ w →
      ag25Color u v = ag25Color u w → ag25Color v w = ag25Color u v := by
    decide +kernel
  rintro ⟨f, hrain⟩
  let u := f 0; let v := f 1; let w0 := f 2; let w1 := f 3; let w2 := f 4
  have huv : u ≠ v := f.injective.ne (by decide)
  -- The 6 edges of K_{2,3} use all 6 distinct colors in Fin 6!
  let cols : List (Fin 6) :=
    [ag25Color u w0, ag25Color v w0, ag25Color u w1, ag25Color v w1, ag25Color u w2, ag25Color v w2]
  have hne : ∀ a₁ b₁ a₂ b₂ : Fin 5, graphK23.Adj a₁ b₁ → graphK23.Adj a₂ b₂ →
      s(a₁, b₁) ≠ s(a₂, b₂) → ag25Color (f a₁) (f b₁) ≠ ag25Color (f a₂) (f b₂) :=
    fun a₁ b₁ a₂ b₂ h1 h2 hs hc => hs (hrain h1 h2 hc)
  have hnd : cols.Nodup := by
    simp only [cols, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hne 0 2 1 2 (by decide) (by decide) (by decide),
            hne 0 2 0 3 (by decide) (by decide) (by decide),
            hne 0 2 1 3 (by decide) (by decide) (by decide),
            hne 0 2 0 4 (by decide) (by decide) (by decide),
            hne 0 2 1 4 (by decide) (by decide) (by decide)⟩,
           ⟨hne 1 2 0 3 (by decide) (by decide) (by decide),
            hne 1 2 1 3 (by decide) (by decide) (by decide),
            hne 1 2 0 4 (by decide) (by decide) (by decide),
            hne 1 2 1 4 (by decide) (by decide) (by decide)⟩,
           ⟨hne 0 3 1 3 (by decide) (by decide) (by decide),
            hne 0 3 0 4 (by decide) (by decide) (by decide),
            hne 0 3 1 4 (by decide) (by decide) (by decide)⟩,
           ⟨hne 1 3 0 4 (by decide) (by decide) (by decide),
            hne 1 3 1 4 (by decide) (by decide) (by decide)⟩,
           hne 0 4 1 4 (by decide) (by decide) (by decide)⟩
  -- Since 6 distinct colors cover ALL of Fin 6, one of the 6 edges has color `ag25Color u v`!
  have hcov : cols.toFinset = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [List.toFinset_card_of_nodup hnd]; simp [cols])
  have hmem : ag25Color u v ∈ cols := by
    rw [← List.mem_toFinset, hcov]; exact mem_univ _
  simp only [cols, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h
  · have ht := htrans u v w0 huv (f.injective.ne (by decide)) (f.injective.ne (by decide)) h
    exact hne 0 2 1 2 (by decide) (by decide) (by decide) (h.symm.trans ht.symm)
  · have hsym := ag25_coloring.symm u v
    have hvu : ag25Color v u = ag25Color v w0 := hsym.symm.trans h
    have ht := htrans v u w0 huv.symm (f.injective.ne (by decide)) (f.injective.ne (by decide)) hvu
    exact hne 0 2 1 2 (by decide) (by decide) (by decide) (ht.trans hvu)
  · have ht := htrans u v w1 huv (f.injective.ne (by decide)) (f.injective.ne (by decide)) h
    exact hne 0 3 1 3 (by decide) (by decide) (by decide) (h.symm.trans ht.symm)
  · have hsym := ag25_coloring.symm u v
    have hvu : ag25Color v u = ag25Color v w1 := hsym.symm.trans h
    have ht := htrans v u w1 huv.symm (f.injective.ne (by decide)) (f.injective.ne (by decide)) hvu
    exact hne 0 3 1 3 (by decide) (by decide) (by decide) (ht.trans hvu)
  · have ht := htrans u v w2 huv (f.injective.ne (by decide)) (f.injective.ne (by decide)) h
    exact hne 0 4 1 4 (by decide) (by decide) (by decide) (h.symm.trans ht.symm)
  · have hsym := ag25_coloring.symm u v
    have hvu : ag25Color v u = ag25Color v w2 := hsym.symm.trans h
    have ht := htrans v u w2 huv.symm (f.injective.ne (by decide)) (f.injective.ne (by decide)) hvu
    exact hne 0 4 1 4 (by decide) (by decide) (by decide) (ht.trans hvu)

/-- **Construction 4**: Explicit 12-Part Balanced 6-Colored Class A Graphon `W_12` on `ℤ_2 × ℤ_3 × ℤ_2`
(indexed by `Fin 12` via `s = u / 6`, `i = (u % 6) / 2`, `b = u % 2`):
- Exact symmetric 12×12 balanced model (every row has exact multiplicity `2` in all 6 colors = density `1/6`).
- Every rainbow triangle has palette in `S_7 = {013, 015, 024, 035, 123, 145, 235} ⊂ Class A`
  (zero complementary rainbow triangles → avoids BOTH `2K_3` and `Bowtie`).
- Refines `W_cut` (internal colors `{0, 2, 4}`, cut colors `{1, 3, 5}`) → avoids `C_6`, `2K_3`, `Bowtie`! -/
def w12Color (u v : Fin 12) : Fin 6 :=
  let s1 := u.val / 6; let i1 := (u.val % 6) / 2; let b1 := u.val % 2
  let s2 := v.val / 6; let i2 := (v.val % 6) / 2; let b2 := v.val % 2
  if s1 == s2 then
    if i1 == i2 then 4 else if b1 == b2 then 2 else 0
  else
    if i1 == i2 then 3 else if b1 == b2 then 1 else 5

def w12SupportS7 : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0, 1, 3), (0, 1, 5), (0, 2, 4), (0, 3, 5), (1, 2, 3), (1, 4, 5), (2, 3, 5)]

def sort3 (a b c : Fin 6) : Fin 6 × Fin 6 × Fin 6 :=
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  if y ≤ c then (x, y, c)
  else if x ≤ c then (x, c, y)
  else (c, x, y)

theorem w12_symm_and_balanced :
    (∀ u v : Fin 12, w12Color u v = w12Color v u) ∧
    (∀ u : Fin 12, ∀ col : Fin 6, (Finset.univ.filter (fun v : Fin 12 => w12Color u v = col)).card = 2) := by
  decide +kernel

theorem w12_rainbow_support_S7 :
    ∀ u v w : Fin 12,
      w12Color u v ≠ w12Color u w → w12Color u v ≠ w12Color v w → w12Color u w ≠ w12Color v w →
      sort3 (w12Color u v) (w12Color u w) (w12Color v w) ∈ w12SupportS7 := by
  decide +kernel

theorem w12_complement_free :
    ∀ p1 ∈ w12SupportS7, ∀ p2 ∈ w12SupportS7,
      ¬ [p1.1, p1.2.1, p1.2.2, p2.1, p2.2.1, p2.2.2].Nodup := by
  decide +kernel

theorem w12_refines_Wcut :
    ∀ u v : Fin 12,
      ((u.val / 6 = v.val / 6) → w12Color u v ∈ ({0, 2, 4} : Finset (Fin 6))) ∧
      ((u.val / 6 ≠ v.val / 6) → w12Color u v ∈ ({1, 3, 5} : Finset (Fin 6))) := by
  decide +kernel

end Erdos811
