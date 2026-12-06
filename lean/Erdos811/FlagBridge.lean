import Erdos811.Core
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm

namespace Erdos811

open Finset

/-!
# Exact Finite-Graph Algebraic Bridge (Pure-Kernel Flag Algebras & Pure-LP)

This module proves the **exact finite-graph algebraic bridge** directly on finite balanced
edge-colorings `BalancedColoring n m t` (no measure theory, no Razborov limits, no rational
arithmetic, zero `native_decide`, zero custom axioms):

1. **Exact Rooted-$K_4$ Linear Balance Identity** (`sum_balance_eq_zero`):
   For any balanced $m$-coloring of $K_n$ ($n = mt + 1 \ge 5$) and any rooted-$K_4$ weight
   function `yW : Pat7 → ℤ`,
   $$\sum_{u \in U_5(n)} \big((n - 4) \cdot \mathrm{balA}_{120}(m, yW, u) - \mathrm{balB}_{120}(m, yW, u)\big) = 0.$$

2. **Exact `rain`-Block PSD Sum-of-Squares Identity** (`sum_rain_psd_nonneg`):
   For any balanced $5$-coloring of $K_n$ ($n \ge 5$) and any integer vector
   `vCut : Fin 5 → Fin 5 → Fin 5 → ℤ`,
   $$0 \le \sum_{u \in U_5(n)} \big((n - 4) \cdot \mathrm{rainS5}(vCut, u) + \mathrm{rainD4}(vCut, u)\big),$$
   derived directly from `sq_nonneg` over all ordered rainbow triangles and both color extensions.

3. **$S_5 \times S_m$ Canonicalization & Pure-Kernel RGS Completeness** (`exists_canon5`,
   `mem_of_checkRGSComplete`): Every valid 5-vertex pattern maps under $S_5 \times S_m$ to an
   $S_5$-minimal restricted growth string (RGS) checked once per $m \in \{5, 6, 7, 8\}$ by
   `decide +kernel` against the sorted orbit array.

4. **Master Certificate Bridge Theorems** (`hasRainbow_of_pureLP_cert`,
   `hasRainbow_of_rainPSD_cert`): Reduce asymptotic/all-$t$ rainbow existence to a single
   pure-kernel integer check over $\le 974$ canonical $K_5$ orbits.
-/

/-! ### Section 1: Restricted Growth Strings (RGS), `Pat5`, `Pat7`, and `canonR4` -/

/-- First index of `x` in `xs` (offset by `acc`), or `acc + xs.length` if absent. -/
def firstIdxAux : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | y :: ys, x, acc => if x == y then acc else firstIdxAux ys x (acc + 1)

lemma firstIdxAux_map_inj {f : ℕ → ℕ} (hf : Function.Injective f) :
    ∀ (xs : List ℕ) (x acc : ℕ), firstIdxAux (xs.map f) (f x) acc = firstIdxAux xs x acc
  | [], _, _ => rfl
  | y :: ys, x, acc => by
      simp only [List.map_cons, firstIdxAux]
      have hbeq : (f x == f y) = (x == y) := by
        by_cases h : x = y
        · subst h; simp
        · simp [h, hf.ne h]
      rw [hbeq]
      split_ifs
      · rfl
      · exact firstIdxAux_map_inj hf ys x (acc + 1)

lemma firstIdxAux_lt_of_mem : ∀ (xs : List ℕ) (x acc : ℕ),
    x ∈ xs → firstIdxAux xs x acc < acc + xs.length
  | [], _, _, h => by cases h
  | y :: ys, x, acc, h => by
      simp only [firstIdxAux, List.length_cons]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hbeq : (x == y) = false := beq_false_of_ne hxy
        rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hmem : x ∈ ys := by
          rcases List.mem_cons.mp h with rfl | h'
          · exact (hxy rfl).elim
          · exact h'
        have ih := firstIdxAux_lt_of_mem ys x (acc + 1) hmem
        omega

lemma firstIdxAux_append_of_mem : ∀ (xs zs : List ℕ) (x acc : ℕ),
    x ∈ xs → firstIdxAux (xs ++ zs) x acc = firstIdxAux xs x acc
  | [], _, _, _, h => by cases h
  | y :: ys, zs, x, acc, h => by
      simp only [List.cons_append, firstIdxAux]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hbeq : (x == y) = false := beq_false_of_ne hxy
        rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hmem : x ∈ ys := by
          rcases List.mem_cons.mp h with rfl | h'
          · exact (hxy rfl).elim
          · exact h'
        exact firstIdxAux_append_of_mem ys zs x (acc + 1) hmem

lemma firstIdxAux_append_self : ∀ (xs : List ℕ) (x acc : ℕ),
    x ∉ xs → firstIdxAux (xs ++ [x]) x acc = acc + xs.length
  | [], _, _, _ => by simp [firstIdxAux]
  | y :: ys, x, acc, h => by
      simp only [List.cons_append, firstIdxAux, List.length_cons]
      have hxy : x ≠ y := fun heq => h (heq ▸ List.mem_cons_self)
      have hbeq : (x == y) = false := beq_false_of_ne hxy
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : x ∉ ys := fun hm => h (List.mem_cons_of_mem y hm)
      have ih := firstIdxAux_append_self ys x (acc + 1) hnot
      omega

/-- Core RGS relabeling pass: replaces each value by its first-appearance index in `seen`. -/
def rgsListAux : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, seen =>
      if seen.elem x then
        firstIdxAux seen x 0 :: rgsListAux xs seen
      else
        seen.length :: rgsListAux xs (seen ++ [x])

/-- Full distinct-values list accumulated during `rgsListAux`. -/
def rgsSeenAux : List ℕ → List ℕ → List ℕ
  | [], seen => seen
  | x :: xs, seen =>
      if seen.elem x then rgsSeenAux xs seen else rgsSeenAux xs (seen ++ [x])

def rgsList (xs : List ℕ) : List ℕ := rgsListAux xs []

lemma rgsListAux_map_inj {f : ℕ → ℕ} (hf : Function.Injective f) :
    ∀ (xs seen : List ℕ), rgsListAux (xs.map f) (seen.map f) = rgsListAux xs seen
  | [], _ => rfl
  | x :: xs, seen => by
      simp only [List.map_cons, rgsListAux]
      have helem : (seen.map f).elem (f x) = seen.elem x := by
        simp only [List.elem_eq_mem, decide_eq_decide]
        exact ⟨fun h => by rcases List.mem_map.mp h with ⟨y, hy, hfy⟩; exact hf hfy ▸ hy,
               fun h => List.mem_map.mpr ⟨x, h, rfl⟩⟩
      rw [helem]
      split_ifs
      · rw [firstIdxAux_map_inj hf seen x 0, rgsListAux_map_inj hf xs seen]
      · rw [List.length_map]
        have happ : seen.map f ++ [f x] = (seen ++ [x]).map f := by simp
        rw [happ, rgsListAux_map_inj hf xs (seen ++ [x])]

lemma rgsList_map_inj {f : ℕ → ℕ} (hf : Function.Injective f) (xs : List ℕ) :
    rgsList (xs.map f) = rgsList xs :=
  rgsListAux_map_inj hf xs []

lemma rgsSeenAux_prefix : ∀ (xs seen : List ℕ), ∃ rest, rgsSeenAux xs seen = seen ++ rest
  | [], seen => ⟨[], by simp [rgsSeenAux]⟩
  | x :: xs, seen => by
      simp only [rgsSeenAux]
      split_ifs
      · exact rgsSeenAux_prefix xs seen
      · rcases rgsSeenAux_prefix xs (seen ++ [x]) with ⟨rest, hr⟩
        exact ⟨x :: rest, by rw [hr]; simp [List.append_assoc]⟩

lemma rgsSeenAux_nodup : ∀ (xs seen : List ℕ), seen.Nodup → (rgsSeenAux xs seen).Nodup
  | [], seen, h => h
  | x :: xs, seen, h => by
      simp only [rgsSeenAux]
      split_ifs with he
      · exact rgsSeenAux_nodup xs seen h
      · apply rgsSeenAux_nodup
        have hnot : x ∉ seen := by
          intro hm; exact he (List.elem_eq_true_of_mem hm)
        rw [List.nodup_append]
        exact ⟨h, List.nodup_singleton x, fun a ha b hb => by
          rw [List.mem_singleton] at hb; subst hb; exact fun hEq => hnot (hEq ▸ ha)⟩

lemma rgsSeenAux_mem_self : ∀ (xs seen : List ℕ) (a : ℕ),
    a ∈ seen → a ∈ rgsSeenAux xs seen := by
  intro xs seen a ha
  rcases rgsSeenAux_prefix xs seen with ⟨rest, hr⟩
  rw [hr]; exact List.mem_append_left rest ha

lemma rgsSeenAux_mem_xs : ∀ (xs seen : List ℕ) (a : ℕ),
    a ∈ xs → a ∈ rgsSeenAux xs seen
  | [], _, _, h => by cases h
  | x :: xs, seen, a, h => by
      simp only [rgsSeenAux]
      rcases List.mem_cons.mp h with rfl | hmem
      · split_ifs with he
        · exact rgsSeenAux_mem_self xs seen a (List.mem_of_elem_eq_true he)
        · exact rgsSeenAux_mem_self xs (seen ++ [a]) a (by simp)
      · split_ifs
        · exact rgsSeenAux_mem_xs xs seen a hmem
        · exact rgsSeenAux_mem_xs xs (seen ++ [x]) a hmem

lemma rgsSeenAux_subset : ∀ (xs seen : List ℕ) (a : ℕ),
    a ∈ rgsSeenAux xs seen → a ∈ xs ∨ a ∈ seen
  | [], seen, a, h => Or.inr h
  | x :: xs, seen, a, h => by
      simp only [rgsSeenAux] at h
      split_ifs at h with he
      · rcases rgsSeenAux_subset xs seen a h with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem x h1)
        · exact Or.inr h2
      · rcases rgsSeenAux_subset xs (seen ++ [x]) a h with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem x h1)
        · rcases List.mem_append.mp h2 with h3 | h4
          · exact Or.inr h3
          · rw [List.mem_singleton] at h4; exact Or.inl (h4 ▸ List.mem_cons_self)

/-- `rgsListAux xs seen` equals mapping `firstIdxAux (rgsSeenAux xs seen) · 0` over `xs`! -/
lemma rgsListAux_eq_map_firstIdx : ∀ (xs seen : List ℕ),
    rgsListAux xs seen = xs.map (fun a => firstIdxAux (rgsSeenAux xs seen) a 0)
  | [], _ => rfl
  | x :: xs, seen => by
      simp only [rgsListAux, rgsSeenAux, List.map_cons]
      split_ifs with he
      · congr 1
        · rcases rgsSeenAux_prefix xs seen with ⟨rest, hr⟩
          rw [hr, firstIdxAux_append_of_mem seen rest x 0 (List.mem_of_elem_eq_true he)]
        · exact rgsListAux_eq_map_firstIdx xs seen
      · have hnot : x ∉ seen := fun hm => he (List.elem_eq_true_of_mem hm)
        congr 1
        · rcases rgsSeenAux_prefix xs (seen ++ [x]) with ⟨rest, hr⟩
          rw [hr, firstIdxAux_append_of_mem (seen ++ [x]) rest x 0 (by simp),
              firstIdxAux_append_self seen x 0 hnot, Nat.zero_add]
        · exact rgsListAux_eq_map_firstIdx xs (seen ++ [x])

lemma rgsList_length (xs : List ℕ) : (rgsList xs).length = xs.length := by
  unfold rgsList; rw [rgsListAux_eq_map_firstIdx, List.length_map]

private lemma firstIdxAux_ge : ∀ (xs : List ℕ) (x acc : ℕ), acc ≤ firstIdxAux xs x acc
  | [], _, acc => le_refl acc
  | z :: zs, x, acc => by
      simp only [firstIdxAux]
      split_ifs
      · exact le_refl acc
      · exact le_trans (Nat.le_succ acc) (firstIdxAux_ge zs x (acc + 1))

lemma firstIdxAux_inj_on_nodup : ∀ (xs : List ℕ) (a b acc : ℕ),
    xs.Nodup → a ∈ xs → b ∈ xs → firstIdxAux xs a acc = firstIdxAux xs b acc → a = b
  | [], _, _, _, _, ha, _, _ => by cases ha
  | y :: ys, a, b, acc, hnd, ha, hb, heq => by
      rw [List.nodup_cons] at hnd
      simp only [firstIdxAux] at heq
      by_cases hay : a = y <;> by_cases hby : b = y
      · exact hay.trans hby.symm
      · subst hay
        have hbf : (b == a) = false := beq_false_of_ne hby
        simp only [beq_self_eq_true, ↓reduceIte, hbf, Bool.false_eq_true] at heq
        have hlt := firstIdxAux_ge ys b (acc + 1)
        omega
      · subst hby
        have haf : (a == b) = false := beq_false_of_ne hay
        simp only [beq_self_eq_true, ↓reduceIte, haf, Bool.false_eq_true] at heq
        have hlt := firstIdxAux_ge ys a (acc + 1)
        omega
      · have haf : (a == y) = false := beq_false_of_ne hay
        have hbf : (b == y) = false := beq_false_of_ne hby
        simp only [haf, hbf, Bool.false_eq_true, ↓reduceIte] at heq
        exact firstIdxAux_inj_on_nodup ys a b (acc + 1) hnd.2
          ((List.mem_cons.mp ha).resolve_left hay)
          ((List.mem_cons.mp hb).resolve_left hby) heq

/-- For any list `xs` of naturals `< m`, there exists a color permutation `σ : Equiv.Perm (Fin m)`
such that mapping `σ` over `xs` produces `rgsList xs`! -/
lemma exists_perm_rgsList {m : ℕ} (xs : List ℕ) (hvalid : ∀ a ∈ xs, a < m) :
    ∃ σ : Equiv.Perm (Fin m),
      xs.map (fun a => if h : a < m then (σ ⟨a, h⟩).val else a) = rgsList xs := by
  let seen := rgsSeenAux xs []
  have hnd : seen.Nodup := rgsSeenAux_nodup xs [] List.nodup_nil
  have hseen_lt : ∀ a ∈ seen, a < m := by
    intro a ha
    rcases rgsSeenAux_subset xs [] a ha with h | h
    · exact hvalid a h
    · cases h
  let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.val ∈ seen)
  have hS_card : S.card = seen.length := by
    have hbij : seen.attach.map (fun ⟨a, ha⟩ => (⟨a, hseen_lt a ha⟩ : Fin m)) |>.Nodup := by
      refine List.Nodup.map ?_ (List.nodup_attach.mpr hnd)
      intro ⟨a1, _⟩ ⟨a2, _⟩ h
      exact Subtype.ext (congrArg Fin.val h)
    have hto : (seen.attach.map (fun ⟨a, ha⟩ => (⟨a, hseen_lt a ha⟩ : Fin m))).toFinset = S := by
      ext i; simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
        Subtype.exists, S, mem_filter, mem_univ]
      exact ⟨fun ⟨a, ha, hi⟩ => hi ▸ ha, fun hi => ⟨i.val, hi, rfl⟩⟩
    rw [← hto, List.toFinset_card_of_nodup hbij, List.length_map, List.length_attach]
  have hlen_le : seen.length ≤ m := by
    rw [← hS_card]
    exact (Finset.card_le_univ S).trans (by simp)
  -- Target map on S: i ↦ firstIdxAux seen i.val 0 < seen.length ≤ m
  have hidx_lt : ∀ i ∈ S, firstIdxAux seen i.val 0 < m := by
    intro i hi
    have hmem : i.val ∈ seen := (mem_filter.mp hi).2
    have h1 := firstIdxAux_lt_of_mem seen i.val 0 hmem
    omega
  let fS : {i : Fin m // i ∈ S} → Fin m := fun ⟨i, hi⟩ => ⟨firstIdxAux seen i.val 0, hidx_lt i hi⟩
  have hfS_inj : Function.Injective fS := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hv : firstIdxAux seen i.val 0 = firstIdxAux seen j.val 0 := congrArg Fin.val heq
    have := firstIdxAux_inj_on_nodup seen i.val j.val 0 hnd
      (mem_filter.mp hi).2 (mem_filter.mp hj).2 hv
    exact Subtype.ext (Fin.ext this)
  let T : Finset (Fin m) := S.attach.image fS
  have hT_card : T.card = S.card := by
    rw [Finset.card_image_of_injective _ hfS_inj, Finset.card_attach]
  have hSc_card : (Finset.univ \ S).card = (Finset.univ \ T).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    omega
  have hEqc : Fintype.card {i : Fin m // i ∉ S} = Fintype.card {i : Fin m // i ∉ T} := by
    have h1 : Fintype.card {i : Fin m // i ∉ S} = (Finset.univ \ S).card := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
    have h2 : Fintype.card {i : Fin m // i ∉ T} = (Finset.univ \ T).card := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
    rw [h1, h2, hSc_card]
  let eComp : {i : Fin m // i ∉ S} ≃ {i : Fin m // i ∉ T} := Fintype.equivOfCardEq hEqc
  let g : Fin m → Fin m := fun i =>
    if h : i ∈ S then fS ⟨i, h⟩ else (eComp ⟨i, h⟩).val
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · dsimp only [g] at hij; rw [dif_pos hi, dif_pos hj] at hij
      exact congrArg Subtype.val (hfS_inj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hij)
    · dsimp only [g] at hij; rw [dif_pos hi, dif_neg hj] at hij
      have hmemT : fS ⟨i, hi⟩ ∈ T := Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
      exact ((eComp ⟨j, hj⟩).property (hij ▸ hmemT)).elim
    · dsimp only [g] at hij; rw [dif_neg hi, dif_pos hj] at hij
      have hmemT : fS ⟨j, hj⟩ ∈ T := Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩
      exact ((eComp ⟨i, hi⟩).property (hij.symm ▸ hmemT)).elim
    · dsimp only [g] at hij; rw [dif_neg hi, dif_neg hj] at hij
      exact congrArg Subtype.val (eComp.injective (Subtype.ext hij))
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨σ, ?_⟩
  unfold rgsList
  rw [rgsListAux_eq_map_firstIdx]
  apply List.map_congr_left
  intro a ha
  have hlt : a < m := hvalid a ha
  have hmemS : (⟨a, hlt⟩ : Fin m) ∈ S := mem_filter.mpr ⟨mem_univ _, rgsSeenAux_mem_xs xs [] a ha⟩
  simp [σ, g, hlt, hmemS, fS, seen]

/-- Extended permutation function on `ℕ` agreeing with `σ : Equiv.Perm (Fin m)` on `< m`. -/
def permFun {m : ℕ} (σ : Equiv.Perm (Fin m)) (a : ℕ) : ℕ :=
  if h : a < m then (σ ⟨a, h⟩).val else a

lemma permFun_injective {m : ℕ} (σ : Equiv.Perm (Fin m)) : Function.Injective (permFun σ) := by
  intro a b hab
  unfold permFun at hab
  by_cases ha : a < m <;> by_cases hb : b < m
  · simp only [ha, hb, ↓reduceDIte] at hab
    exact congrArg Fin.val (σ.injective (Fin.ext hab))
  · simp only [ha, hb, ↓reduceDIte] at hab
    exact (hb (hab ▸ (σ ⟨a, ha⟩).isLt)).elim
  · simp only [ha, hb, ↓reduceDIte] at hab
    exact (ha (hab.symm ▸ (σ ⟨b, hb⟩).isLt)).elim
  · simp only [ha, hb, ↓reduceDIte] at hab
    exact hab

lemma permFun_val {m : ℕ} (σ : Equiv.Perm (Fin m)) (c : Fin m) :
    permFun σ c.val = (σ c).val := by
  simp [permFun, c.isLt]

/-- Unboxed 10-edge coloring pattern of $K_5$: edges
`(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)`. -/
structure Pat5 where
  e0 : ℕ
  e1 : ℕ
  e2 : ℕ
  e3 : ℕ
  e4 : ℕ
  e5 : ℕ
  e6 : ℕ
  e7 : ℕ
  e8 : ℕ
  e9 : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Unboxed 7-tuple for rooted-$K_4$ + target color:
edges `(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)` + target color `a6`. -/
structure Pat7 where
  a0 : ℕ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  a4 : ℕ
  a5 : ℕ
  a6 : ℕ
  deriving DecidableEq, Repr, Inhabited

def Pat5.toList (p : Pat5) : List ℕ :=
  [p.e0, p.e1, p.e2, p.e3, p.e4, p.e5, p.e6, p.e7, p.e8, p.e9]

def Pat5.ofList : List ℕ → Pat5
  | [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] => ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

lemma Pat5.ofList_toList (p : Pat5) : Pat5.ofList p.toList = p := rfl

def Pat5.Valid (m : ℕ) (p : Pat5) : Prop :=
  p.e0 < m ∧ p.e1 < m ∧ p.e2 < m ∧ p.e3 < m ∧ p.e4 < m ∧
  p.e5 < m ∧ p.e6 < m ∧ p.e7 < m ∧ p.e8 < m ∧ p.e9 < m

lemma Pat5.valid_iff_forall_mem {m : ℕ} {p : Pat5} :
    p.Valid m ↔ ∀ a ∈ p.toList, a < m := by
  simp [Pat5.Valid, Pat5.toList]

/-- Symmetric edge lookup on `Pat5` for distinct vertices `i, j : Fin 5`. -/
def Pat5.edge (p : Pat5) (i j : Fin 5) : ℕ :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => p.e0
  | 0, 2 | 2, 0 => p.e1
  | 0, 3 | 3, 0 => p.e2
  | 0, 4 | 4, 0 => p.e3
  | 1, 2 | 2, 1 => p.e4
  | 1, 3 | 3, 1 => p.e5
  | 1, 4 | 4, 1 => p.e6
  | 2, 3 | 3, 2 => p.e7
  | 2, 4 | 4, 2 => p.e8
  | 3, 4 | 4, 3 => p.e9
  | _, _ => 0

lemma Pat5.edge_symm (p : Pat5) (i j : Fin 5) : p.edge i j = p.edge j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma Pat5.edge_lt {m : ℕ} {p : Pat5} (hp : p.Valid m) (i j : Fin 5) (hij : i ≠ j) :
    p.edge i j < m := by
  rcases hp with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | assumption

def Pat5.map (f : ℕ → ℕ) (p : Pat5) : Pat5 :=
  ⟨f p.e0, f p.e1, f p.e2, f p.e3, f p.e4, f p.e5, f p.e6, f p.e7, f p.e8, f p.e9⟩

lemma Pat5.map_toList (f : ℕ → ℕ) (p : Pat5) : (p.map f).toList = p.toList.map f := rfl

lemma Pat5.edge_map (f : ℕ → ℕ) (p : Pat5) {i j : Fin 5} (hij : i ≠ j) :
    (p.map f).edge i j = f (p.edge i j) := by
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl

/-- Permute vertices of `Pat5` by `π : Equiv.Perm (Fin 5)`. -/
def permPat5 (π : Equiv.Perm (Fin 5)) (p : Pat5) : Pat5 :=
  ⟨p.edge (π 0) (π 1), p.edge (π 0) (π 2), p.edge (π 0) (π 3), p.edge (π 0) (π 4),
   p.edge (π 1) (π 2), p.edge (π 1) (π 3), p.edge (π 1) (π 4),
   p.edge (π 2) (π 3), p.edge (π 2) (π 4), p.edge (π 3) (π 4)⟩

lemma permPat5_edge (π : Equiv.Perm (Fin 5)) (p : Pat5) {i j : Fin 5} (hij : i ≠ j) :
    (permPat5 π p).edge i j = p.edge (π i) (π j) := by
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | rfl
    | exact Pat5.edge_symm p _ _

lemma permPat5_valid {m : ℕ} (π : Equiv.Perm (Fin 5)) {p : Pat5} (hp : p.Valid m) :
    (permPat5 π p).Valid m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Pat5.edge_lt hp _ _ (π.injective.ne (by decide))

lemma permPat5_mul (π₁ π₂ : Equiv.Perm (Fin 5)) (p : Pat5) :
    permPat5 π₂ (permPat5 π₁ p) = permPat5 (π₁ * π₂) p := by
  have he : ∀ i j : Fin 5, i ≠ j →
      (permPat5 π₁ p).edge (π₂ i) (π₂ j) = p.edge ((π₁ * π₂) i) ((π₁ * π₂) j) := by
    intro i j hij
    rw [permPat5_edge π₁ p (π₂.injective.ne hij)]; rfl
  simp only [permPat5]
  congr 1 <;> exact he _ _ (by decide)

lemma permPat5_map (π : Equiv.Perm (Fin 5)) (f : ℕ → ℕ) (p : Pat5) :
    permPat5 π (p.map f) = (permPat5 π p).map f := by
  simp only [permPat5, Pat5.map]
  congr 1 <;> exact Pat5.edge_map f p (π.injective.ne (by decide))

lemma permPat5_one (p : Pat5) : permPat5 1 p = p := by
  cases p; rfl

/-- Fast boolean lexicographic `<` on `Pat5`. -/
def Pat5.blt (a b : Pat5) : Bool :=
  if a.e0 != b.e0 then a.e0 < b.e0
  else if a.e1 != b.e1 then a.e1 < b.e1
  else if a.e2 != b.e2 then a.e2 < b.e2
  else if a.e3 != b.e3 then a.e3 < b.e3
  else if a.e4 != b.e4 then a.e4 < b.e4
  else if a.e5 != b.e5 then a.e5 < b.e5
  else if a.e6 != b.e6 then a.e6 < b.e6
  else if a.e7 != b.e7 then a.e7 < b.e7
  else if a.e8 != b.e8 then a.e8 < b.e8
  else a.e9 < b.e9

/-- Fast boolean lexicographic `<` on `Pat7`. -/
def Pat7.blt (a b : Pat7) : Bool :=
  if a.a0 != b.a0 then a.a0 < b.a0
  else if a.a1 != b.a1 then a.a1 < b.a1
  else if a.a2 != b.a2 then a.a2 < b.a2
  else if a.a3 != b.a3 then a.a3 < b.a3
  else if a.a4 != b.a4 then a.a4 < b.a4
  else if a.a5 != b.a5 then a.a5 < b.a5
  else a.a6 < b.a6

def Pat7.min2 (a b : Pat7) : Pat7 := if Pat7.blt b a then b else a

private def listBlt : List ℕ → List ℕ → Bool
  | x :: xs, y :: ys => if x != y then decide (x < y) else listBlt xs ys
  | _, _ => false

private lemma listBlt_trans : ∀ {l1 l2 l3 : List ℕ},
    listBlt l1 l2 = true → listBlt l2 l3 = true → listBlt l1 l3 = true
  | x :: xs, y :: ys, z :: zs, h12, h23 => by
      simp only [listBlt] at h12 h23 ⊢
      by_cases hxy : x = y <;> by_cases hyz : y = z
      · subst hxy; subst hyz
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h12 h23 ⊢
        exact listBlt_trans h12 h23
      · subst hxy
        have hyz' : (x != z) = true := bne_iff_ne.mpr hyz
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hyz'] at h12 h23 ⊢
        exact h23
      · subst hyz
        have hxy' : (x != y) = true := bne_iff_ne.mpr hxy
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hxy'] at h12 h23 ⊢
        exact h12
      · have hxy' : (x != y) = true := bne_iff_ne.mpr hxy
        have hyz' : (y != z) = true := bne_iff_ne.mpr hyz
        simp only [hxy', hyz', ↓reduceIte, decide_eq_true_eq] at h12 h23
        have hxz : (x != z) = true := bne_iff_ne.mpr (by omega)
        simp only [hxz, ↓reduceIte, decide_eq_true_eq]; omega
  | [], _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, h => by cases h

private lemma bltStep (x y : ℕ) (r1 r2 : Bool) (h : r1 = r2) :
    (if x != y then decide (x < y) else r1) = (if x != y then decide (x < y) else r2) := by
  rw [h]

private lemma bltLast (x y : ℕ) :
    decide (x < y) = (if x != y then decide (x < y) else false) := by
  by_cases h : x = y
  · subst h; simp
  · simp [bne_iff_ne.mpr h]

private lemma Pat5.blt_eq_listBlt (a b : Pat5) : Pat5.blt a b = listBlt a.toList b.toList := by
  unfold Pat5.blt Pat5.toList listBlt
  simp only [listBlt]
  apply bltStep; apply bltStep; apply bltStep; apply bltStep; apply bltStep
  apply bltStep; apply bltStep; apply bltStep; apply bltStep; exact bltLast a.e9 b.e9

lemma Pat5.blt_irrefl (a : Pat5) : Pat5.blt a a = false := by
  simp [Pat5.blt]

lemma Pat5.blt_trans {a b c : Pat5} (hab : Pat5.blt a b = true) (hbc : Pat5.blt b c = true) :
    Pat5.blt a c = true := by
  rw [Pat5.blt_eq_listBlt] at hab hbc ⊢
  exact listBlt_trans hab hbc

private lemma listBlt_total : ∀ (l1 l2 : List ℕ), l1.length = l2.length →
    listBlt l1 l2 = true ∨ l1 = l2 ∨ listBlt l2 l1 = true
  | [], [], _ => Or.inr (Or.inl rfl)
  | x :: xs, y :: ys, hlen => by
      simp only [listBlt]
      by_cases hxy : x = y
      · subst hxy
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rcases listBlt_total xs ys (by simpa using hlen) with h | rfl | h
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · have h1 : (x != y) = true := bne_iff_ne.mpr hxy
        have h2 : (y != x) = true := bne_iff_ne.mpr (Ne.symm hxy)
        simp only [h1, h2, ↓reduceIte, decide_eq_true_eq]
        rcases Nat.lt_or_gt_of_ne hxy with hlt | hgt
        · exact Or.inl hlt
        · exact Or.inr (Or.inr hgt)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma Pat5.blt_total (a b : Pat5) : Pat5.blt a b = true ∨ a = b ∨ Pat5.blt b a = true := by
  rw [Pat5.blt_eq_listBlt a b, Pat5.blt_eq_listBlt b a]
  rcases listBlt_total a.toList b.toList rfl with h | heq | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by rw [← Pat5.ofList_toList a, ← Pat5.ofList_toList b, heq]))
  · exact Or.inr (Or.inr h)

lemma Pat5.blt_asym {a b : Pat5} (h : Pat5.blt a b = true) : Pat5.blt b a = false := by
  by_contra hba
  have hba' : Pat5.blt b a = true := by cases h1 : Pat5.blt b a <;> simp_all
  have := Pat5.blt_trans h hba'
  rw [Pat5.blt_irrefl] at this; cases this

/-- RGS normalization of a `Pat5`. -/
def rgsPat5 (p : Pat5) : Pat5 := Pat5.ofList (rgsList p.toList)

lemma rgsPat5_toList (p : Pat5) : (rgsPat5 p).toList = rgsList p.toList := by
  unfold rgsPat5
  have hlen : (rgsList p.toList).length = 10 := by rw [rgsList_length]; rfl
  rcases h : rgsList p.toList with _ | ⟨x0, r0⟩; · simp [h] at hlen
  rcases r0 with _ | ⟨x1, r1⟩; · simp [h] at hlen
  rcases r1 with _ | ⟨x2, r2⟩; · simp [h] at hlen
  rcases r2 with _ | ⟨x3, r3⟩; · simp [h] at hlen
  rcases r3 with _ | ⟨x4, r4⟩; · simp [h] at hlen
  rcases r4 with _ | ⟨x5, r5⟩; · simp [h] at hlen
  rcases r5 with _ | ⟨x6, r6⟩; · simp [h] at hlen
  rcases r6 with _ | ⟨x7, r7⟩; · simp [h] at hlen
  rcases r7 with _ | ⟨x8, r8⟩; · simp [h] at hlen
  rcases r8 with _ | ⟨x9, r9⟩; · simp [h] at hlen
  rcases r9 with _ | ⟨x10, r10⟩
  · rfl
  · simp [h] at hlen

lemma rgsPat5_map_inj {f : ℕ → ℕ} (hf : Function.Injective f) (p : Pat5) :
    rgsPat5 (p.map f) = rgsPat5 p := by
  unfold rgsPat5
  rw [Pat5.map_toList, rgsList_map_inj hf]

/-- Explicit characterization of being a Restricted Growth String of length 10. -/
def Pat5.IsRGS (p : Pat5) : Prop :=
  p.e0 = 0 ∧
  p.e1 ≤ 1 ∧
  p.e2 ≤ max 0 p.e1 + 1 ∧
  p.e3 ≤ max (max 0 p.e1) p.e2 + 1 ∧
  p.e4 ≤ max (max (max 0 p.e1) p.e2) p.e3 + 1 ∧
  p.e5 ≤ max (max (max (max 0 p.e1) p.e2) p.e3) p.e4 + 1 ∧
  p.e6 ≤ max (max (max (max (max 0 p.e1) p.e2) p.e3) p.e4) p.e5 + 1 ∧
  p.e7 ≤ max (max (max (max (max (max 0 p.e1) p.e2) p.e3) p.e4) p.e5) p.e6 + 1 ∧
  p.e8 ≤ max (max (max (max (max (max (max 0 p.e1) p.e2) p.e3) p.e4) p.e5) p.e6) p.e7 + 1 ∧
  p.e9 ≤ max (max (max (max (max (max (max (max 0 p.e1) p.e2) p.e3) p.e4) p.e5) p.e6) p.e7) p.e8 + 1

/-- Every output of `rgsListAux` with initial `seen` of length `k` satisfies the RGS growth bound. -/
private lemma rgsListAux_step_bound : ∀ (xs seen : List ℕ) (ys : List ℕ),
    rgsListAux xs seen = ys →
    ∀ (k : ℕ), seen.length = k →
      (match ys with
       | [] => True
       | y :: rest =>
           y ≤ k ∧
           (∀ i, (hi : i < rest.length) →
             rest[i] ≤ (List.foldl max (max k (y + 1)) (rest.take i |>.map (· + 1))))) := by
  intro xs seen ys h k hk
  cases xs with
  | nil => simp [rgsListAux] at h; subst h; trivial
  | cons x xs' =>
      simp only [rgsListAux] at h
      split_ifs at h with he
      · subst h
        have hlt : firstIdxAux seen x 0 < k := by
          have := firstIdxAux_lt_of_mem seen x 0 (List.mem_of_elem_eq_true he); omega
        refine ⟨by omega, ?_⟩
        -- Prove generally: every element of `rgsListAux xs' seen` at index `i` is ≤ `seen.length + ...`
        have hgen : ∀ (zs s : List ℕ) (j : ℕ) (hj : j < (rgsListAux zs s).length),
            (rgsListAux zs s)[j] ≤
              List.foldl max s.length (((rgsListAux zs s).take j).map (· + 1)) := by
          intro zs
          induction zs with
          | nil => intro s j hj; simp [rgsListAux] at hj
          | cons w ws ih =>
              intro s j hj
              simp only [rgsListAux] at hj ⊢
              split_ifs at hj ⊢ with hw
              · cases j with
                | zero =>
                    have := firstIdxAux_lt_of_mem s w 0 (List.mem_of_elem_eq_true hw); simp; omega
                | succ j' =>
                    simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.foldl_cons]
                    have hle : s.length ≤ max s.length (firstIdxAux s w 0 + 1) := le_max_left _ _
                    have hmono : ∀ (l : List ℕ) (a b : ℕ), a ≤ b → List.foldl max a l ≤ List.foldl max b l := by
                      intro l; induction l with
                      | nil => intro a b h; exact h
                      | cons u us ihl => intro a b h; exact ihl _ _ (max_le_max_right u h)
                    exact (ih s j' (by simpa using hj)).trans (hmono _ _ _ hle)
              · cases j with
                | zero => simp
                | succ j' =>
                    simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.foldl_cons]
                    have hlen : (s ++ [w]).length = s.length + 1 := by simp
                    have hmax : max s.length (s.length + 1) = s.length + 1 := by omega
                    rw [hmax, ← hlen]
                    exact ih (s ++ [w]) j' (by simpa using hj)
        intro i hi
        have h1 := hgen xs' seen i hi
        have hmono : ∀ (l : List ℕ) (a b : ℕ), a ≤ b → List.foldl max a l ≤ List.foldl max b l := by
          intro l; induction l with
          | nil => intro a b h; exact h
          | cons u us ihl => intro a b h; exact ihl _ _ (max_le_max_right u h)
        exact h1.trans (hmono _ _ _ (by omega))
      · subst h
        refine ⟨le_of_eq hk, ?_⟩
        have hgen : ∀ (zs s : List ℕ) (j : ℕ) (hj : j < (rgsListAux zs s).length),
            (rgsListAux zs s)[j] ≤
              List.foldl max s.length (((rgsListAux zs s).take j).map (· + 1)) := by
          intro zs
          induction zs with
          | nil => intro s j hj; simp [rgsListAux] at hj
          | cons w ws ih =>
              intro s j hj
              simp only [rgsListAux] at hj ⊢
              split_ifs at hj ⊢ with hw
              · cases j with
                | zero =>
                    have := firstIdxAux_lt_of_mem s w 0 (List.mem_of_elem_eq_true hw); simp; omega
                | succ j' =>
                    simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.foldl_cons]
                    have hle : s.length ≤ max s.length (firstIdxAux s w 0 + 1) := le_max_left _ _
                    have hmono : ∀ (l : List ℕ) (a b : ℕ), a ≤ b → List.foldl max a l ≤ List.foldl max b l := by
                      intro l; induction l with
                      | nil => intro a b h; exact h
                      | cons u us ihl => intro a b h; exact ihl _ _ (max_le_max_right u h)
                    exact (ih s j' (by simpa using hj)).trans (hmono _ _ _ hle)
              · cases j with
                | zero => simp
                | succ j' =>
                    simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.foldl_cons]
                    have hlen : (s ++ [w]).length = s.length + 1 := by simp
                    have hmax : max s.length (s.length + 1) = s.length + 1 := by omega
                    rw [hmax, ← hlen]
                    exact ih (s ++ [w]) j' (by simpa using hj)
        intro i hi
        have h1 := hgen xs' (seen ++ [x]) i hi
        have hlen : (seen ++ [x]).length = max k (seen.length + 1) := by simp [hk]
        rw [hlen] at h1
        exact h1

lemma rgsPat5_isRGS (p : Pat5) : (rgsPat5 p).IsRGS := by
  have h := rgsListAux_step_bound p.toList [] (rgsPat5 p).toList (rgsPat5_toList p).symm 0 rfl
  simp only [Pat5.toList] at h
  rcases h with ⟨h0, hrest⟩
  have he0 : (rgsPat5 p).e0 = 0 := by omega
  have h1 := hrest 0 (by simp)
  have h2 := hrest 1 (by simp)
  have h3 := hrest 2 (by simp)
  have h4 := hrest 3 (by simp)
  have h5 := hrest 4 (by simp)
  have h6 := hrest 5 (by simp)
  have h7 := hrest 6 (by simp)
  have h8 := hrest 7 (by simp)
  have h9 := hrest 8 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.take_zero, List.take_succ_cons,
    List.map_nil, List.map_cons, List.foldl_nil, List.foldl_cons, he0] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hmax_s : ∀ a b : ℕ, max (a + 1) (b + 1) = max a b + 1 := fun a b => by omega
  simp only [show max 0 1 = 1 from rfl, hmax_s] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨he0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

lemma rgsPat5_valid {m : ℕ} {p : Pat5} (hp : p.Valid m) : (rgsPat5 p).Valid m := by
  rw [Pat5.valid_iff_forall_mem, rgsPat5_toList]
  rcases exists_perm_rgsList p.toList (Pat5.valid_iff_forall_mem.mp hp) with ⟨σ, hσ⟩
  rw [← hσ]
  intro y hy
  rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩
  have hlt : a < m := Pat5.valid_iff_forall_mem.mp hp a ha
  simp [hlt]

/-- Straight-line RGS for 7-tuples `Pat7`. -/
def rgsPat7 (a0 a1 a2 a3 a4 a5 a6 : ℕ) : Pat7 :=
  match rgsList [a0, a1, a2, a3, a4, a5, a6] with
  | [b0, b1, b2, b3, b4, b5, b6] => ⟨b0, b1, b2, b3, b4, b5, b6⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

lemma rgsPat7_map_inj {f : ℕ → ℕ} (hf : Function.Injective f) (a0 a1 a2 a3 a4 a5 a6 : ℕ) :
    rgsPat7 (f a0) (f a1) (f a2) (f a3) (f a4) (f a5) (f a6) = rgsPat7 a0 a1 a2 a3 a4 a5 a6 := by
  unfold rgsPat7
  have h := rgsList_map_inj hf [a0, a1, a2, a3, a4, a5, a6]
  simp only [List.map_cons, List.map_nil] at h
  rw [h]

/-- Canonical $S_3 \times S_m$-representative of a rooted-$K_4$ coloring plus target color `c`. -/
def canonR4 (a0 a1 a2 a3 a4 a5 c : ℕ) : Pat7 :=
  let t0 := rgsPat7 a0 a1 a2 a3 a4 a5 c
  let t1 := rgsPat7 a0 a2 a1 a4 a3 a5 c
  let t2 := rgsPat7 a1 a0 a2 a3 a5 a4 c
  let t3 := rgsPat7 a1 a2 a0 a5 a3 a4 c
  let t4 := rgsPat7 a2 a0 a1 a4 a5 a3 c
  let t5 := rgsPat7 a2 a1 a0 a5 a4 a3 c
  Pat7.min2 (Pat7.min2 (Pat7.min2 t0 t1) (Pat7.min2 t2 t3)) (Pat7.min2 t4 t5)

lemma canonR4_map_inj {f : ℕ → ℕ} (hf : Function.Injective f) (a0 a1 a2 a3 a4 a5 c : ℕ) :
    canonR4 (f a0) (f a1) (f a2) (f a3) (f a4) (f a5) (f c) = canonR4 a0 a1 a2 a3 a4 a5 c := by
  unfold canonR4
  simp only [rgsPat7_map_inj hf]

private lemma Pat7.blt_irrefl (a : Pat7) : Pat7.blt a a = false := by simp [Pat7.blt]

private lemma Pat7.blt_eq_listBlt (a b : Pat7) :
    Pat7.blt a b = listBlt [a.a0, a.a1, a.a2, a.a3, a.a4, a.a5, a.a6]
                           [b.a0, b.a1, b.a2, b.a3, b.a4, b.a5, b.a6] := by
  unfold Pat7.blt listBlt
  simp only [listBlt]
  apply bltStep; apply bltStep; apply bltStep; apply bltStep; apply bltStep
  apply bltStep; exact bltLast a.a6 b.a6

private lemma Pat7.blt_trans {a b c : Pat7} (hab : Pat7.blt a b = true) (hbc : Pat7.blt b c = true) :
    Pat7.blt a c = true := by
  rw [Pat7.blt_eq_listBlt] at hab hbc ⊢
  exact listBlt_trans hab hbc

private lemma Pat7.blt_asym {a b : Pat7} (h : Pat7.blt a b = true) : Pat7.blt b a = false := by
  by_contra hc
  have hc' : Pat7.blt b a = true := by cases h1 : Pat7.blt b a <;> simp_all
  have := Pat7.blt_trans h hc'; rw [Pat7.blt_irrefl] at this; cases this

private lemma Pat7.blt_total (a b : Pat7) : Pat7.blt a b = true ∨ a = b ∨ Pat7.blt b a = true := by
  rw [Pat7.blt_eq_listBlt a b, Pat7.blt_eq_listBlt b a]
  rcases listBlt_total [a.a0, a.a1, a.a2, a.a3, a.a4, a.a5, a.a6]
                       [b.a0, b.a1, b.a2, b.a3, b.a4, b.a5, b.a6] rfl with h | heq | h
  · exact Or.inl h
  · cases a; cases b; simp only [List.cons.injEq, and_true] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr h)

private lemma Pat7.min2_comm (a b : Pat7) : Pat7.min2 a b = Pat7.min2 b a := by
  unfold Pat7.min2
  rcases Pat7.blt_total a b with h | rfl | h
  · simp [h, Pat7.blt_asym h]
  · simp
  · simp [h, Pat7.blt_asym h]

private lemma Pat7.min2_assoc (a b c : Pat7) :
    Pat7.min2 (Pat7.min2 a b) c = Pat7.min2 a (Pat7.min2 b c) := by
  unfold Pat7.min2
  rcases Pat7.blt_total a b with hab | hab | hba
  · rcases Pat7.blt_total b c with hbc | hbc | hcb
    · have hac := Pat7.blt_trans hab hbc
      simp [Pat7.blt_asym hab, Pat7.blt_asym hbc, Pat7.blt_asym hac]
    · subst hbc; simp [Pat7.blt_asym hab, Pat7.blt_irrefl]
    · simp [Pat7.blt_asym hab, hcb]
  · subst hab
    rcases Pat7.blt_total a c with hac | hac | hca
    · simp [Pat7.blt_irrefl, Pat7.blt_asym hac]
    · subst hac; simp [Pat7.blt_irrefl]
    · simp [Pat7.blt_irrefl, hca]
  · rcases Pat7.blt_total b c with hbc | hbc | hcb
    · simp [hba, Pat7.blt_asym hbc]
    · subst hbc; simp [hba, Pat7.blt_irrefl]
    · have hca := Pat7.blt_trans hcb hba
      simp [hba, hcb, hca]

lemma canonR4_s3_swap12 (a0 a1 a2 a3 a4 a5 c : ℕ) :
    canonR4 a1 a0 a2 a3 a5 a4 c = canonR4 a0 a1 a2 a3 a4 a5 c := by
  unfold canonR4; dsimp only
  set t0 := rgsPat7 a0 a1 a2 a3 a4 a5 c
  set t1 := rgsPat7 a0 a2 a1 a4 a3 a5 c
  set t2 := rgsPat7 a1 a0 a2 a3 a5 a4 c
  set t3 := rgsPat7 a1 a2 a0 a5 a3 a4 c
  set t4 := rgsPat7 a2 a0 a1 a4 a5 a3 c
  set t5 := rgsPat7 a2 a1 a0 a5 a4 a3 c
  rw [Pat7.min2_comm (Pat7.min2 t2 t3) (Pat7.min2 t0 t1), Pat7.min2_comm t5 t4]

lemma canonR4_s3_swap23 (a0 a1 a2 a3 a4 a5 c : ℕ) :
    canonR4 a0 a2 a1 a4 a3 a5 c = canonR4 a0 a1 a2 a3 a4 a5 c := by
  unfold canonR4; dsimp only
  set t0 := rgsPat7 a0 a1 a2 a3 a4 a5 c
  set t1 := rgsPat7 a0 a2 a1 a4 a3 a5 c
  set t2 := rgsPat7 a1 a0 a2 a3 a5 a4 c
  set t3 := rgsPat7 a1 a2 a0 a5 a3 a4 c
  set t4 := rgsPat7 a2 a0 a1 a4 a5 a3 c
  set t5 := rgsPat7 a2 a1 a0 a5 a4 a3 c
  have hl : Pat7.min2 (Pat7.min2 t1 t0) (Pat7.min2 t4 t5) =
      Pat7.min2 (Pat7.min2 t0 t1) (Pat7.min2 t4 t5) := by rw [Pat7.min2_comm t1 t0]
  rw [hl, Pat7.min2_assoc, Pat7.min2_comm (Pat7.min2 t4 t5) (Pat7.min2 t2 t3),
      ← Pat7.min2_assoc]

/-! ### Section 2: Exact $S_5 \times S_m$ Canonicalization Theorem -/

/-- A pattern `q` is $S_5$-minimal if no vertex permutation yields a strictly smaller RGS. -/
def Pat5.IsS5Min (q : Pat5) : Prop :=
  ∀ τ : Equiv.Perm (Fin 5), Pat5.blt (rgsPat5 (permPat5 τ q)) q = false

/-- Every valid `Pat5` is $(S_5 \times S_m)$-equivalent to a valid, $S_5$-minimal RGS `q`. -/
theorem exists_canon5 {m : ℕ} (p : Pat5) (hp : p.Valid m) :
    ∃ (π : Equiv.Perm (Fin 5)) (σ : Equiv.Perm (Fin m)),
      let q := (permPat5 π p).map (permFun σ)
      q.Valid m ∧ q.IsRGS ∧ q.IsS5Min := by
  -- Choose π₀ minimizing rgsPat5 (permPat5 π p) over the finite nonempty set of all π ∈ S₅
  have hmin : ∃ π₀ : Equiv.Perm (Fin 5), ∀ π : Equiv.Perm (Fin 5),
      Pat5.blt (rgsPat5 (permPat5 π p)) (rgsPat5 (permPat5 π₀ p)) = false := by
    let S : Finset (Equiv.Perm (Fin 5)) := Finset.univ
    have hne : S.Nonempty := ⟨1, Finset.mem_univ 1⟩
    suffices ∀ (T : Finset (Equiv.Perm (Fin 5))), T.Nonempty →
        ∃ π₀ ∈ T, ∀ π ∈ T, Pat5.blt (rgsPat5 (permPat5 π p)) (rgsPat5 (permPat5 π₀ p)) = false by
      rcases this S hne with ⟨π₀, _, hπ₀⟩
      exact ⟨π₀, fun π => hπ₀ π (Finset.mem_univ π)⟩
    intro T
    induction T using Finset.induction_on with
    | empty => intro h; exact (Finset.not_nonempty_empty h).elim
    | @insert a s ha ih =>
        intro _
        by_cases hs : s.Nonempty
        · rcases ih hs with ⟨b, hbs, hb⟩
          by_cases hab : Pat5.blt (rgsPat5 (permPat5 a p)) (rgsPat5 (permPat5 b p)) = true
          · refine ⟨a, mem_insert_self a s, fun π hπ => ?_⟩
            rcases mem_insert.mp hπ with rfl | hπs
            · exact Pat5.blt_irrefl _
            · by_contra hc
              have hc' : Pat5.blt (rgsPat5 (permPat5 π p)) (rgsPat5 (permPat5 a p)) = true := by
                cases h1 : Pat5.blt (rgsPat5 (permPat5 π p)) (rgsPat5 (permPat5 a p)) <;> simp_all
              have hlt := Pat5.blt_trans hc' hab
              rw [hb π hπs] at hlt; cases hlt
          · refine ⟨b, mem_insert_of_mem hbs, fun π hπ => ?_⟩
            rcases mem_insert.mp hπ with rfl | hπs
            · cases h1 : Pat5.blt (rgsPat5 (permPat5 π p)) (rgsPat5 (permPat5 b p)) <;> simp_all
            · exact hb π hπs
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          exact ⟨a, mem_singleton_self a, fun π hπ => by rw [mem_singleton.mp hπ]; exact Pat5.blt_irrefl _⟩
  rcases hmin with ⟨π₀, hπ₀⟩
  have hval0 : (permPat5 π₀ p).Valid m := permPat5_valid π₀ hp
  rcases exists_perm_rgsList (permPat5 π₀ p).toList (Pat5.valid_iff_forall_mem.mp hval0) with ⟨σ, hσ⟩
  refine ⟨π₀, σ, ?_⟩
  have hq_eq : (permPat5 π₀ p).map (permFun σ) = rgsPat5 (permPat5 π₀ p) := by
    have htl : ((permPat5 π₀ p).map (permFun σ)).toList = (rgsPat5 (permPat5 π₀ p)).toList := by
      rw [Pat5.map_toList, rgsPat5_toList]
      exact hσ
    rw [← Pat5.ofList_toList ((permPat5 π₀ p).map (permFun σ)), htl, Pat5.ofList_toList]
  rw [hq_eq]
  refine ⟨rgsPat5_valid hval0, rgsPat5_isRGS _, fun τ => ?_⟩
  rw [← hq_eq, permPat5_map, rgsPat5_map_inj (permFun_injective σ), permPat5_mul, hq_eq]
  exact hπ₀ (π₀ * τ)

/-! ### Section 3: Pure-Kernel RGS Completeness Checker -/

/-- Apply an explicit 10-element edge-index permutation (represented as 10 indices in `0..9`). -/
def Pat5.getIdx (p : Pat5) : ℕ → ℕ
  | 0 => p.e0 | 1 => p.e1 | 2 => p.e2 | 3 => p.e3 | 4 => p.e4
  | 5 => p.e5 | 6 => p.e6 | 7 => p.e7 | 8 => p.e8 | _ => p.e9

/-- Fast `rgsPat5` for kernel evaluation (identical to `rgsPat5`, proven equal below!). -/
def fastRgs5 (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℕ) : Pat5 :=
  let c0 := 0; let n1 := 1
  let c1 := if e1 == e0 then 0 else n1
  let n2 := if e1 == e0 then n1 else n1 + 1
  let c2 := if e2 == e0 then 0 else if e2 == e1 then c1 else n2
  let n3 := if e2 == e0 || e2 == e1 then n2 else n2 + 1
  let c3 := if e3 == e0 then 0 else if e3 == e1 then c1 else if e3 == e2 then c2 else n3
  let n4 := if e3 == e0 || e3 == e1 || e3 == e2 then n3 else n3 + 1
  let c4 := if e4 == e0 then 0 else if e4 == e1 then c1 else if e4 == e2 then c2 else if e4 == e3 then c3 else n4
  let n5 := if e4 == e0 || e4 == e1 || e4 == e2 || e4 == e3 then n4 else n4 + 1
  let c5 := if e5 == e0 then 0 else if e5 == e1 then c1 else if e5 == e2 then c2 else if e5 == e3 then c3 else if e5 == e4 then c4 else n5
  let n6 := if e5 == e0 || e5 == e1 || e5 == e2 || e5 == e3 || e5 == e4 then n5 else n5 + 1
  let c6 := if e6 == e0 then 0 else if e6 == e1 then c1 else if e6 == e2 then c2 else if e6 == e3 then c3 else if e6 == e4 then c4 else if e6 == e5 then c5 else n6
  let n7 := if e6 == e0 || e6 == e1 || e6 == e2 || e6 == e3 || e6 == e4 || e6 == e5 then n6 else n6 + 1
  let c7 := if e7 == e0 then 0 else if e7 == e1 then c1 else if e7 == e2 then c2 else if e7 == e3 then c3 else if e7 == e4 then c4 else if e7 == e5 then c5 else if e7 == e6 then c6 else n7
  let n8 := if e7 == e0 || e7 == e1 || e7 == e2 || e7 == e3 || e7 == e4 || e7 == e5 || e7 == e6 then n7 else n7 + 1
  let c8 := if e8 == e0 then 0 else if e8 == e1 then c1 else if e8 == e2 then c2 else if e8 == e3 then c3 else if e8 == e4 then c4 else if e8 == e5 then c5 else if e8 == e6 then c6 else if e8 == e7 then c7 else n8
  let n9 := if e8 == e0 || e8 == e1 || e8 == e2 || e8 == e3 || e8 == e4 || e8 == e5 || e8 == e6 || e8 == e7 then n8 else n8 + 1
  let c9 := if e9 == e0 then 0 else if e9 == e1 then c1 else if e9 == e2 then c2 else if e9 == e3 then c3 else if e9 == e4 then c4 else if e9 == e5 then c5 else if e9 == e6 then c6 else if e9 == e7 then c7 else if e9 == e8 then c8 else n9
  ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩

/-- Edge index `(i, j)` in `0..9` for distinct `i, j < 5`. -/
def edgeIdx5 (i j : ℕ) : ℕ :=
  let a := if i < j then i else j
  let b := if i < j then j else i
  match a, b with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3
  | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 6
  | 2, 3 => 7 | 2, 4 => 8 | _, _ => 9

/-- Compute the 10-element edge permutation induced by a 5-vertex permutation `[v0, v1, v2, v3, v4]`. -/
def vpermToEperm (v0 v1 v2 v3 v4 : ℕ) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (edgeIdx5 v0 v1, edgeIdx5 v0 v2, edgeIdx5 v0 v3, edgeIdx5 v0 v4,
   edgeIdx5 v1 v2, edgeIdx5 v1 v3, edgeIdx5 v1 v4,
   edgeIdx5 v2 v3, edgeIdx5 v2 v4, edgeIdx5 v3 v4)

/-- All 120 vertex permutations of `{0,1,2,3,4}` ordered with transpositions first for fast rejection. -/
def allVPerms5 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  -- Transpositions (10) first for near-instant pruning of non-minimal RGS patterns
  let trans : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) := [
    (1,0,2,3,4), (2,1,0,3,4), (3,1,2,0,4), (4,1,2,3,0),
    (0,2,1,3,4), (0,3,2,1,4), (0,4,2,3,1),
    (0,1,3,2,4), (0,1,4,3,2), (0,1,2,4,3)
  ]
  let all5 : List (Fin 5) := [0, 1, 2, 3, 4]
  let rest := all5.flatMap fun a =>
    all5.flatMap fun b => if b == a then [] else
    all5.flatMap fun c => if c == a || c == b then [] else
    all5.flatMap fun d => if d == a || d == b || d == c then [] else
    all5.flatMap fun e => if e == a || e == b || e == c || e == d then [] else
    [(a, b, c, d, e)]
  trans ++ rest

/-- Apply a 5-tuple vertex permutation and take RGS via `rgsPat5`. -/
def applyVPermRgs (vp : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) (p : Pat5) : Pat5 :=
  let (v0, v1, v2, v3, v4) := vp
  rgsPat5 ⟨p.edge v0 v1, p.edge v0 v2, p.edge v0 v3, p.edge v0 v4,
           p.edge v1 v2, p.edge v1 v3, p.edge v1 v4,
           p.edge v2 v3, p.edge v2 v4, p.edge v3 v4⟩

/-- Apply a 5-tuple vertex permutation and take RGS via `fastRgs5`. -/
def applyVPermFast (vp : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) (p : Pat5) : Pat5 :=
  let (v0, v1, v2, v3, v4) := vp
  fastRgs5 (p.edge v0 v1) (p.edge v0 v2) (p.edge v0 v3) (p.edge v0 v4)
           (p.edge v1 v2) (p.edge v1 v3) (p.edge v1 v4)
           (p.edge v2 v3) (p.edge v2 v4) (p.edge v3 v4)

/-- Fast boolean test: no permutation in `allVPerms5` gives a strictly smaller RGS. -/
def isS5MinBool (p : Pat5) : Bool :=
  allVPerms5.all (fun vp => !(Pat5.blt (applyVPermRgs vp p) p))

/-- Every 5-tuple in `allVPerms5` corresponds to an actual `Equiv.Perm (Fin 5)`. -/
noncomputable def vpToPerm (vp : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)
    (hnd : [vp.1, vp.2.1, vp.2.2.1, vp.2.2.2.1, vp.2.2.2.2].Nodup) : Equiv.Perm (Fin 5) :=
  let f : Fin 5 → Fin 5 := fun i => match i with
    | 0 => vp.1 | 1 => vp.2.1 | 2 => vp.2.2.1 | 3 => vp.2.2.2.1 | 4 => vp.2.2.2.2
  have hinj : Function.Injective f := by
    intro i j hij
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> tauto
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

private lemma vpToPerm_0 (vp : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)
    (hnd : [vp.1, vp.2.1, vp.2.2.1, vp.2.2.2.1, vp.2.2.2.2].Nodup) : vpToPerm vp hnd 0 = vp.1 := rfl
private lemma vpToPerm_1 (vp : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)
    (hnd : [vp.1, vp.2.1, vp.2.2.1, vp.2.2.2.1, vp.2.2.2.2].Nodup) : vpToPerm vp hnd 1 = vp.2.1 := rfl
private lemma vpToPerm_2 (vp : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)
    (hnd : [vp.1, vp.2.1, vp.2.2.1, vp.2.2.2.1, vp.2.2.2.2].Nodup) : vpToPerm vp hnd 2 = vp.2.2.1 := rfl
private lemma vpToPerm_3 (vp : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)
    (hnd : [vp.1, vp.2.1, vp.2.2.1, vp.2.2.2.1, vp.2.2.2.2].Nodup) : vpToPerm vp hnd 3 = vp.2.2.2.1 := rfl
private lemma vpToPerm_4 (vp : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)
    (hnd : [vp.1, vp.2.1, vp.2.2.1, vp.2.2.2.1, vp.2.2.2.2].Nodup) : vpToPerm vp hnd 4 = vp.2.2.2.2 := rfl

lemma allVPerms5_nodup : ∀ vp ∈ allVPerms5,
    [vp.1, vp.2.1, vp.2.2.1, vp.2.2.2.1, vp.2.2.2.2].Nodup := by
  decide +kernel

lemma isS5MinBool_of_isS5Min {p : Pat5} (hmin : p.IsS5Min) : isS5MinBool p = true := by
  unfold isS5MinBool
  rw [List.all_eq_true]
  intro vp hvp
  have hnd := allVPerms5_nodup vp hvp
  let τ := vpToPerm vp hnd
  have hτ : applyVPermRgs vp p = rgsPat5 (permPat5 τ p) := by
    simp [applyVPermRgs, permPat5, τ, vpToPerm]
  rw [hτ, hmin τ]; rfl

/-- Canonical 4-edge prefix type for an incident color multiset `(a, b, c, d)`:
`(0,0,0,0)` (code 0), `(0,0,0,1)` (code 1), `(0,0,1,1)` (code 2), `(0,0,1,2)` (code 3), `(0,1,2,3)` (code 4). -/
def profileCode4 (a b c d : ℕ) : ℕ :=
  let ca := 1 + (if a == b then 1 else 0) + (if a == c then 1 else 0) + (if a == d then 1 else 0)
  let cb := (if b == a then 1 else 0) + 1 + (if b == c then 1 else 0) + (if b == d then 1 else 0)
  let cc := (if c == a then 1 else 0) + (if c == b then 1 else 0) + 1 + (if c == d then 1 else 0)
  let cd := (if d == a then 1 else 0) + (if d == b then 1 else 0) + (if d == c then 1 else 0) + 1
  let mx := max (max ca cb) (max cc cd)
  if mx == 4 then 0
  else if mx == 3 then 1
  else if mx == 2 then
    -- Distinguish [2,2] (sum of counts = 8) vs [2,1,1] (sum = 6)
    if ca + cb + cc + cd == 8 then 2 else 3
  else 4

private lemma profileCode4_lt5 (a b c d : ℕ) : profileCode4 a b c d < 5 := by
  unfold profileCode4
  dsimp only
  generalize max (max (1 + (if a == b then 1 else 0) + (if a == c then 1 else 0) + (if a == d then 1 else 0))
    ((if b == a then 1 else 0) + 1 + (if b == c then 1 else 0) + (if b == d then 1 else 0)))
    (max ((if c == a then 1 else 0) + (if c == b then 1 else 0) + 1 + (if c == d then 1 else 0))
      ((if d == a then 1 else 0) + (if d == b then 1 else 0) + (if d == c then 1 else 0) + 1)) = mx
  generalize (1 + (if a == b then 1 else 0) + (if a == c then 1 else 0) + (if a == d then 1 else 0)) +
    ((if b == a then 1 else 0) + 1 + (if b == c then 1 else 0) + (if b == d then 1 else 0)) +
    ((if c == a then 1 else 0) + (if c == b then 1 else 0) + 1 + (if c == d then 1 else 0)) +
    ((if d == a then 1 else 0) + (if d == b then 1 else 0) + (if d == c then 1 else 0) + 1) = sm
  split_ifs <;> omega

/-- Fast necessary condition for `Pat5.IsS5Min`:
vertex 0's prefix `(e0, e1, e2, e3)` is one of the 5 canonical prefixes AND has `profileCode4`
less than or equal to every other vertex `1, 2, 3, 4`! -/
def degProfileOk (p : Pat5) : Bool :=
  let c0 := profileCode4 p.e0 p.e1 p.e2 p.e3
  let c1 := profileCode4 p.e0 p.e4 p.e5 p.e6
  let c2 := profileCode4 p.e1 p.e4 p.e7 p.e8
  let c3 := profileCode4 p.e2 p.e5 p.e7 p.e9
  let c4 := profileCode4 p.e3 p.e6 p.e8 p.e9
  (c0 <= c1) && (c0 <= c2) && (c0 <= c3) && (c0 <= c4)

/-- Given ANY 4 natural numbers `a b c d`, there is a permutation of `(a,b,c,d)` whose 4-element RGS
equals the canonical 4-tuple for `profileCode4 a b c d`. -/
def codeToPrefix4 : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 0)
  | 1 => (0, 0, 0, 1)
  | 2 => (0, 0, 1, 1)
  | 3 => (0, 0, 1, 2)
  | _ => (0, 1, 2, 3)

/-- The exact 120 `Nodup` 5-tuples of `Fin 5` (avoiding slow `Fintype (Equiv.Perm (Fin 5))` in `decide`). -/
def allPerms5Exact : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  let all5 : List (Fin 5) := [0, 1, 2, 3, 4]
  all5.flatMap fun a =>
    all5.flatMap fun b => if b == a then [] else
    all5.flatMap fun c => if c == a || c == b then [] else
    all5.flatMap fun d => if d == a || d == b || d == c then [] else
    all5.flatMap fun e => if e == a || e == b || e == c || e == d then [] else
    [(a, b, c, d, e)]

private lemma allPerms5Exact_nodup : allPerms5Exact.Nodup := by decide +kernel

private lemma allPerms5Exact_mem_iff (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :
    t ∈ allPerms5Exact ↔ [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2].Nodup := by
  rcases t with ⟨a, b, c, d, e⟩
  have hmem5 : ∀ x : Fin 5, x ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := fun x => by fin_cases x <;> simp
  unfold allPerms5Exact
  simp only [List.mem_flatMap, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, hmem5, true_and]
  constructor
  · rintro ⟨a', b', hb'⟩
    by_cases h1 : (b' == a') = true
    · simp [h1] at hb'
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, hmem5, true_and] at hb'
      rcases hb' with ⟨c', hc'⟩
      by_cases h2 : (c' == a' || c' == b') = true
      · simp [h2] at hc'
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, hmem5, true_and] at hc'
        rcases hc' with ⟨d', hd'⟩
        by_cases h3 : (d' == a' || d' == b' || d' == c') = true
        · simp [h3] at hd'
        · simp only [h3, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, hmem5, true_and] at hd'
          rcases hd' with ⟨e', he'⟩
          by_cases h4 : (e' == a' || e' == b' || e' == c' || e' == d') = true
          · simp [h4] at he'
          · simp only [h4, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at he'
            rcases he' with ⟨rfl, rfl, rfl, rfl, rfl⟩
            simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h1 h2 h3 h4
            exact ⟨⟨Ne.symm h1, Ne.symm h2.1, Ne.symm h3.1.1, Ne.symm h4.1.1.1⟩,
                   ⟨Ne.symm h2.2, Ne.symm h3.1.2, Ne.symm h4.1.1.2⟩,
                   ⟨Ne.symm h3.2, Ne.symm h4.1.2⟩, Ne.symm h4.2⟩
  · intro hnd
    have hba : (b == a) = false := beq_false_of_ne (Ne.symm hnd.1.1)
    have hcab : (c == a || c == b) = false := by
      simp [beq_false_of_ne (Ne.symm hnd.1.2.1), beq_false_of_ne (Ne.symm hnd.2.1.1)]
    have hdabc : (d == a || d == b || d == c) = false := by
      simp [beq_false_of_ne (Ne.symm hnd.1.2.2.1), beq_false_of_ne (Ne.symm hnd.2.1.2.1),
            beq_false_of_ne (Ne.symm hnd.2.2.1.1)]
    have heabcd : (e == a || e == b || e == c || e == d) = false := by
      simp [beq_false_of_ne (Ne.symm hnd.1.2.2.2), beq_false_of_ne (Ne.symm hnd.2.1.2.2),
            beq_false_of_ne (Ne.symm hnd.2.2.1.2), beq_false_of_ne (Ne.symm hnd.2.2.2)]
    refine ⟨a, b, ?_⟩
    simp only [hba, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, hmem5, true_and]
    refine ⟨c, ?_⟩
    simp only [hcab, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, hmem5, true_and]
    refine ⟨d, ?_⟩
    simp only [hdabc, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, hmem5, true_and]
    refine ⟨e, ?_⟩
    simp [heabcd]

private lemma perm5_nodup (π : Equiv.Perm (Fin 5)) :
    [π 0, π 1, π 2, π 3, π 4].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide)⟩,
         ⟨π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide)⟩,
         ⟨π.injective.ne (by decide), π.injective.ne (by decide)⟩, π.injective.ne (by decide)⟩

/-- Exact bijection between `Equiv.Perm (Fin 5)` and `allPerms5Exact` for summing! -/
private lemma sum_perm5_eq_list {β : Type*} [AddCommMonoid β]
    (F : (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) → β) :
    (∑ π : Equiv.Perm (Fin 5), F (π 0, π 1, π 2, π 3, π 4)) = (allPerms5Exact.map F).sum := by
  rw [← List.sum_toFinset _ allPerms5Exact_nodup]
  refine Finset.sum_nbij (fun π : Equiv.Perm (Fin 5) => (π 0, π 1, π 2, π 3, π 4)) ?_ ?_ ?_ ?_
  · intro π _; exact List.mem_toFinset.mpr ((allPerms5Exact_mem_iff _).mpr (perm5_nodup π))
  · intro π₁ _ π₂ _ h
    apply Equiv.ext; intro i; fin_cases i
    · exact (Prod.mk.inj h).1
    · exact (Prod.mk.inj (Prod.mk.inj h).2).1
    · exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
    · exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).1
    · exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).2
  · intro t ht
    have hnd := (allPerms5Exact_mem_iff t).mp (List.mem_toFinset.mp ht)
    exact ⟨vpToPerm t hnd, mem_univ _, rfl⟩
  · intro _ _; rfl

/-- The 24 permutations of `Fin 4`. -/
def perms4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  let all4 : List (Fin 4) := [0, 1, 2, 3]
  all4.flatMap fun a =>
    all4.flatMap fun b => if b == a then [] else
    all4.flatMap fun c => if c == a || c == b then [] else
    all4.flatMap fun d => if d == a || d == b || d == c then [] else
    [(a, b, c, d)]

private lemma perms4_nodup_all : ∀ q ∈ perms4, [q.1, q.2.1, q.2.2.1, q.2.2.2].Nodup := by
  decide +kernel

private lemma rgs4_eq_of_code_fin4 : ∀ (a b c d : Fin 4),
    ∃ q ∈ perms4,
      let f : Fin 4 → ℕ := fun i => match i with | 0 => a.val | 1 => b.val | 2 => c.val | 3 => d.val
      let t := codeToPrefix4 (profileCode4 a.val b.val c.val d.val)
      rgsList [f q.1, f q.2.1, f q.2.2.1, f q.2.2.2] = [t.1, t.2.1, t.2.2.1, t.2.2.2] := by
  decide +kernel

private lemma prefix4_blt_of_code_lt : ∀ (a b c d : Fin 4) (k : Fin 5),
    k.val < profileCode4 a.val b.val c.val d.val →
    let t := codeToPrefix4 k.val
    let r := rgsList [a.val, b.val, c.val, d.val]
    (t.1 < r[0]! ∨ (t.1 = r[0]! ∧ (t.2.1 < r[1]! ∨ (t.2.1 = r[1]! ∧
      (t.2.2.1 < r[2]! ∨ (t.2.2.1 = r[2]! ∧ t.2.2.2 < r[3]!)))))) := by
  decide +kernel

private lemma canon_prefix4_mem_five : ∀ (a b c d : Fin 4),
    (∀ q ∈ perms4,
      let f : Fin 4 → ℕ := fun i => match i with | 0 => a.val | 1 => b.val | 2 => c.val | 3 => d.val
      let r := rgsList [f q.1, f q.2.1, f q.2.2.1, f q.2.2.2]
      ¬(r[0]! < a.val ∨ (r[0]! = a.val ∧ (r[1]! < b.val ∨ (r[1]! = b.val ∧
        (r[2]! < c.val ∨ (r[2]! = c.val ∧ r[3]! < d.val))))))) →
    (a.val, b.val, c.val, d.val) = codeToPrefix4 (profileCode4 a.val b.val c.val d.val) := by
  decide +kernel

/-- Auxiliary lemma: `rgsList` of a 10-element list starts with `rgsList` of its first 4 elements. -/
private lemma rgsList_take4 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℕ) :
    (rgsList [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]).take 4 = rgsList [x0, x1, x2, x3] := by
  have haux : ∀ (l1 l2 s : List ℕ), (rgsListAux (l1 ++ l2) s).take l1.length = rgsListAux l1 s := by
    intro l1
    induction l1 with
    | nil => intro l2 s; simp [rgsListAux]
    | cons a as ih =>
        intro l2 s
        simp only [List.cons_append, rgsListAux, List.length_cons]
        split_ifs
        · simp only [List.take_succ_cons]; congr 1; exact ih l2 s
        · simp only [List.take_succ_cons]; congr 1; exact ih l2 (s ++ [a])
  exact haux [x0, x1, x2, x3] [x4, x5, x6, x7, x8, x9] []

private lemma Pat5.blt_of_prefix4_lt {a b : Pat5}
    (h : a.e0 < b.e0 ∨ (a.e0 = b.e0 ∧ (a.e1 < b.e1 ∨ (a.e1 = b.e1 ∧
      (a.e2 < b.e2 ∨ (a.e2 = b.e2 ∧ a.e3 < b.e3)))))) :
    Pat5.blt a b = true := by
  unfold Pat5.blt
  rcases h with h0 | ⟨h0, h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩⟩
  · have hne : (a.e0 != b.e0) = true := bne_iff_ne.mpr (by omega)
    simp [hne, h0]
  · have hne : (a.e1 != b.e1) = true := bne_iff_ne.mpr (by omega)
    simp [h0, hne, h1]
  · have hne : (a.e2 != b.e2) = true := bne_iff_ne.mpr (by omega)
    simp [h0, h1, hne, h2]
  · have hne : (a.e3 != b.e3) = true := bne_iff_ne.mpr (by omega)
    simp [h0, h1, h2, hne, h3]

lemma profileCode4_map_inj {f : ℕ → ℕ} (hf : Function.Injective f) (a b c d : ℕ) :
    profileCode4 (f a) (f b) (f c) (f d) = profileCode4 a b c d := by
  have heq : ∀ x y, (f x == f y) = (x == y) := fun x y => by
    by_cases h : x = y
    · subst h; simp
    · simp [h, hf.ne h]
  simp only [profileCode4, heq]

/-- Every $S_5$-minimal RGS has `(e0,e1,e2,e3)` equal to one of the 5 canonical prefixes AND
passes `degProfileOk`! -/
lemma isS5Min_prefix_and_degProfile {p : Pat5} (hrgs : p.IsRGS) (hmin : p.IsS5Min) :
    ((p.e0, p.e1, p.e2, p.e3) = (0, 0, 0, 0) ∨
     (p.e0, p.e1, p.e2, p.e3) = (0, 0, 0, 1) ∨
     (p.e0, p.e1, p.e2, p.e3) = (0, 0, 1, 1) ∨
     (p.e0, p.e1, p.e2, p.e3) = (0, 0, 1, 2) ∨
     (p.e0, p.e1, p.e2, p.e3) = (0, 1, 2, 3)) ∧
    degProfileOk p = true := by
  -- From hrgs, e0 = 0, e1 ≤ 1, e2 ≤ 2, e3 ≤ 3, so all four are < 4!
  have hlt0 : p.e0 < 4 := by rcases hrgs with ⟨h0, _⟩; omega
  have hlt1 : p.e1 < 4 := by rcases hrgs with ⟨h0, h1, _⟩; omega
  have hlt2 : p.e2 < 4 := by rcases hrgs with ⟨h0, h1, h2, _⟩; omega
  have hlt3 : p.e3 < 4 := by rcases hrgs with ⟨h0, h1, h2, h3, _⟩; omega
  let a0 : Fin 4 := ⟨p.e0, hlt0⟩
  let a1 : Fin 4 := ⟨p.e1, hlt1⟩
  let a2 : Fin 4 := ⟨p.e2, hlt2⟩
  let a3 : Fin 4 := ⟨p.e3, hlt3⟩
  -- Step 1: (e0,e1,e2,e3) = codeToPrefix4 (profileCode4 e0 e1 e2 e3)
  have hp0_eq : (p.e0, p.e1, p.e2, p.e3) = codeToPrefix4 (profileCode4 p.e0 p.e1 p.e2 p.e3) := by
    apply canon_prefix4_mem_five a0 a1 a2 a3
    intro q hq
    dsimp only
    intro hlt
    have hnd := perms4_nodup_all q hq
    rcases q with ⟨p1, p2, p3, p4⟩
    let v1 : Fin 5 := ⟨p1.val + 1, by omega⟩
    let v2 : Fin 5 := ⟨p2.val + 1, by omega⟩
    let v3 : Fin 5 := ⟨p3.val + 1, by omega⟩
    let v4 : Fin 5 := ⟨p4.val + 1, by omega⟩
    have hnd5 : [(0 : Fin 5), v1, v2, v3, v4].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hnd ⊢
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
        intro heq <;> have hv := congrArg Fin.val heq <;> simp [v1, v2, v3, v4] at hv <;> omega
    let τ := vpToPerm (0, v1, v2, v3, v4) hnd5
    let fa : Fin 4 → ℕ := fun i => match i with | 0 => a0.val | 1 => a1.val | 2 => a2.val | 3 => a3.val
    have hq_edge : ∀ (j : Fin 4), p.edge 0 ⟨j.val + 1, by omega⟩ = fa j := by
      intro j; fin_cases j <;> rfl
    have htake : (rgsPat5 (permPat5 τ p)).toList.take 4 = rgsList [fa p1, fa p2, fa p3, fa p4] := by
      rw [rgsPat5_toList]
      simp only [permPat5, Pat5.toList, τ, vpToPerm_0, vpToPerm_1, vpToPerm_2, vpToPerm_3, vpToPerm_4]
      rw [rgsList_take4, hq_edge p1, hq_edge p2, hq_edge p3, hq_edge p4]
    have heq0 : (rgsPat5 (permPat5 τ p)).e0 = (rgsList [fa p1, fa p2, fa p3, fa p4])[0]! := by
      have := congrArg (fun l => l[0]!) htake; simpa [Pat5.toList] using this
    have heq1 : (rgsPat5 (permPat5 τ p)).e1 = (rgsList [fa p1, fa p2, fa p3, fa p4])[1]! := by
      have := congrArg (fun l => l[1]!) htake; simpa [Pat5.toList] using this
    have heq2 : (rgsPat5 (permPat5 τ p)).e2 = (rgsList [fa p1, fa p2, fa p3, fa p4])[2]! := by
      have := congrArg (fun l => l[2]!) htake; simpa [Pat5.toList] using this
    have heq3 : (rgsPat5 (permPat5 τ p)).e3 = (rgsList [fa p1, fa p2, fa p3, fa p4])[3]! := by
      have := congrArg (fun l => l[3]!) htake; simpa [Pat5.toList] using this
    have hblt := Pat5.blt_of_prefix4_lt (a := rgsPat5 (permPat5 τ p)) (b := p) (by
      rw [heq0, heq1, heq2, heq3]; exact hlt)
    rw [hmin τ] at hblt; cases hblt
  -- Step 2: For any vertex v ∈ {1,2,3,4} with neighbors (u1,u2,u3,u4), profileCode4(0) ≤ profileCode4(v)!
  have hcode_le : ∀ (v u1 u2 u3 u4 : Fin 5), [v, u1, u2, u3, u4].Nodup →
      profileCode4 p.e0 p.e1 p.e2 p.e3 ≤
      profileCode4 (p.edge v u1) (p.edge v u2) (p.edge v u3) (p.edge v u4) := by
    intro v u1 u2 u3 u4 hndv
    by_contra hgt
    push Not at hgt
    -- Normalize the 4 incident colors at v into Fin 4 via rgsList!
    let r4 := rgsList [p.edge v u1, p.edge v u2, p.edge v u3, p.edge v u4]
    have hlen_r4 : r4.length = 4 := by rw [rgsList_length]; rfl
    rcases hr4_eq : r4 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> try (simp [hr4_eq] at hlen_r4)
    have hseen4 : (rgsSeenAux [p.edge v u1, p.edge v u2, p.edge v u3, p.edge v u4] []).length ≤ 4 := by
      have hsub : ∀ (xs s : List ℕ), (rgsSeenAux xs s).length ≤ s.length + xs.length := by
        intro xs; induction xs with
        | nil => intro s; simp [rgsSeenAux]
        | cons z zs ih =>
            intro s; simp only [rgsSeenAux, List.length_cons]
            split_ifs
            · have := ih s; omega
            · have := ih (s ++ [z]); simp at this; omega
      exact hsub _ []
    have hlt_r4 : ∀ z ∈ r4, z < 4 := by
      intro z hz
      unfold r4 rgsList at hz
      rw [rgsListAux_eq_map_firstIdx] at hz
      rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
      have h1 := firstIdxAux_lt_of_mem _ a 0 (rgsSeenAux_mem_xs _ [] a ha)
      omega
    have hx0 : x0 < 4 := hlt_r4 x0 (by rw [hr4_eq]; simp)
    have hx1 : x1 < 4 := hlt_r4 x1 (by rw [hr4_eq]; simp)
    have hx2 : x2 < 4 := hlt_r4 x2 (by rw [hr4_eq]; simp)
    have hx3 : x3 < 4 := hlt_r4 x3 (by rw [hr4_eq]; simp)
    -- Get permutation σ mapping [p.edge v u1..u4] to [x0,x1,x2,x3] ONCE and reuse for BOTH hcode_eq and hrgs_same!
    let M := max (max (p.edge v u1) (p.edge v u2)) (max (p.edge v u3) (p.edge v u4)) + 4
    rcases exists_perm_rgsList [p.edge v u1, p.edge v u2, p.edge v u3, p.edge v u4]
      (m := M) (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl <;> omega) with ⟨σ, hσ⟩
    have hσ_eq : [permFun σ (p.edge v u1), permFun σ (p.edge v u2), permFun σ (p.edge v u3), permFun σ (p.edge v u4)] =
        [x0, x1, x2, x3] := by
      rw [← hr4_eq]; exact hσ
    simp only [List.cons.injEq, and_true] at hσ_eq
    rcases hσ_eq with ⟨s1, s2, s3, s4⟩
    have hcode_eq : profileCode4 x0 x1 x2 x3 =
        profileCode4 (p.edge v u1) (p.edge v u2) (p.edge v u3) (p.edge v u4) := by
      rw [← s1, ← s2, ← s3, ← s4, profileCode4_map_inj (permFun_injective σ)]
    rcases rgs4_eq_of_code_fin4 ⟨x0, hx0⟩ ⟨x1, hx1⟩ ⟨x2, hx2⟩ ⟨x3, hx3⟩ with ⟨q, hq_mem, hq_rgs⟩
    have hndq := perms4_nodup_all q hq_mem
    rcases q with ⟨q1, q2, q3, q4⟩
    let pick : Fin 4 → Fin 5 := fun i => match i with | 0 => u1 | 1 => u2 | 2 => u3 | 3 => u4
    have hpick_nd : [v, pick q1, pick q2, pick q3, pick q4].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hndv hndq ⊢
      rcases hndv with ⟨⟨hvu1, hvu2, hvu3, hvu4⟩, ⟨hu12, hu13, hu14⟩, ⟨hu23, hu24⟩, hu34⟩
      have hinj_p : Function.Injective pick := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp only [pick] at hij
        all_goals
          first
            | rfl
            | exact (hu12 hij).elim | exact (hu12 hij.symm).elim
            | exact (hu13 hij).elim | exact (hu13 hij.symm).elim
            | exact (hu14 hij).elim | exact (hu14 hij.symm).elim
            | exact (hu23 hij).elim | exact (hu23 hij.symm).elim
            | exact (hu24 hij).elim | exact (hu24 hij.symm).elim
            | exact (hu34 hij).elim | exact (hu34 hij.symm).elim
      have hne_v : ∀ i : Fin 4, v ≠ pick i := by
        intro i; fin_cases i
        · exact hvu1
        · exact hvu2
        · exact hvu3
        · exact hvu4
      exact ⟨⟨hne_v q1, hne_v q2, hne_v q3, hne_v q4⟩,
             ⟨hinj_p.ne hndq.1.1, hinj_p.ne hndq.1.2.1, hinj_p.ne hndq.1.2.2⟩,
             ⟨hinj_p.ne hndq.2.1.1, hinj_p.ne hndq.2.1.2⟩,
             hinj_p.ne hndq.2.2⟩
    let τ := vpToPerm (v, pick q1, pick q2, pick q3, pick q4) hpick_nd
    let fx : Fin 4 → ℕ := fun i => match i with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
    have hrgs_same : rgsList [p.edge v (pick q1), p.edge v (pick q2), p.edge v (pick q3), p.edge v (pick q4)] =
        rgsList [fx q1, fx q2, fx q3, fx q4] := by
      have hval : ∀ i : Fin 4, permFun σ (p.edge v (pick i)) = fx i := by
        intro i; fin_cases i <;> simp [pick, fx, s1, s2, s3, s4]
      rw [← rgsList_map_inj (permFun_injective σ)]
      simp only [List.map_cons, List.map_nil, hval]
    have htake : (rgsPat5 (permPat5 τ p)).toList.take 4 =
        let t := codeToPrefix4 (profileCode4 x0 x1 x2 x3)
        [t.1, t.2.1, t.2.2.1, t.2.2.2] := by
      rw [rgsPat5_toList]
      simp only [permPat5, Pat5.toList, τ, vpToPerm_0, vpToPerm_1, vpToPerm_2, vpToPerm_3, vpToPerm_4]
      rw [rgsList_take4, hrgs_same]
      exact hq_rgs
    have hcode_lt : profileCode4 x0 x1 x2 x3 < 5 := profileCode4_lt5 x0 x1 x2 x3
    have hlt_pre := prefix4_blt_of_code_lt a0 a1 a2 a3 ⟨profileCode4 x0 x1 x2 x3, hcode_lt⟩
      (by dsimp only [a0, a1, a2, a3]; omega)
    have hrb : rgsList [a0.val, a1.val, a2.val, a3.val] = [p.e0, p.e1, p.e2, p.e3] := by
      have hc5 : profileCode4 p.e0 p.e1 p.e2 p.e3 < 5 := profileCode4_lt5 p.e0 p.e1 p.e2 p.e3
      have hcases : profileCode4 p.e0 p.e1 p.e2 p.e3 = 0 ∨ profileCode4 p.e0 p.e1 p.e2 p.e3 = 1 ∨
          profileCode4 p.e0 p.e1 p.e2 p.e3 = 2 ∨ profileCode4 p.e0 p.e1 p.e2 p.e3 = 3 ∨
          profileCode4 p.e0 p.e1 p.e2 p.e3 = 4 := by omega
      rcases hcases with h | h | h | h | h <;> rw [h] at hp0_eq <;>
        simp only [codeToPrefix4, Prod.mk.injEq] at hp0_eq <;>
        rcases hp0_eq with ⟨h0, h1, h2, h3⟩ <;>
        simp only [a0, a1, a2, a3, h0, h1, h2, h3] <;> rfl
    rw [hrb] at hlt_pre
    have heq0 : (rgsPat5 (permPat5 τ p)).e0 = (codeToPrefix4 (profileCode4 x0 x1 x2 x3)).1 := by
      have := congrArg (fun l => l[0]!) htake; simpa [Pat5.toList] using this
    have heq1 : (rgsPat5 (permPat5 τ p)).e1 = (codeToPrefix4 (profileCode4 x0 x1 x2 x3)).2.1 := by
      have := congrArg (fun l => l[1]!) htake; simpa [Pat5.toList] using this
    have heq2 : (rgsPat5 (permPat5 τ p)).e2 = (codeToPrefix4 (profileCode4 x0 x1 x2 x3)).2.2.1 := by
      have := congrArg (fun l => l[2]!) htake; simpa [Pat5.toList] using this
    have heq3 : (rgsPat5 (permPat5 τ p)).e3 = (codeToPrefix4 (profileCode4 x0 x1 x2 x3)).2.2.2 := by
      have := congrArg (fun l => l[3]!) htake; simpa [Pat5.toList] using this
    have hblt := Pat5.blt_of_prefix4_lt (a := rgsPat5 (permPat5 τ p)) (b := p) (by
      rw [heq0, heq1, heq2, heq3]; simpa using hlt_pre)
    rw [hmin τ] at hblt; cases hblt
  -- Assemble the 5 prefix cases + degProfileOk
  constructor
  · have hc5lt : profileCode4 p.e0 p.e1 p.e2 p.e3 < 5 := profileCode4_lt5 p.e0 p.e1 p.e2 p.e3
    have hc5 : profileCode4 p.e0 p.e1 p.e2 p.e3 = 0 ∨ profileCode4 p.e0 p.e1 p.e2 p.e3 = 1 ∨
        profileCode4 p.e0 p.e1 p.e2 p.e3 = 2 ∨ profileCode4 p.e0 p.e1 p.e2 p.e3 = 3 ∨
        profileCode4 p.e0 p.e1 p.e2 p.e3 = 4 := by omega
    rcases hc5 with h | h | h | h | h <;> rw [h] at hp0_eq <;> simp [codeToPrefix4] at hp0_eq <;> simp [hp0_eq]
  · have h1 := hcode_le 1 0 2 3 4 (by decide)
    have h2 := hcode_le 2 0 1 3 4 (by decide)
    have h3 := hcode_le 3 0 1 2 4 (by decide)
    have h4 := hcode_le 4 0 1 2 3 (by decide)
    change profileCode4 p.e0 p.e1 p.e2 p.e3 ≤ profileCode4 p.e0 p.e4 p.e5 p.e6 at h1
    change profileCode4 p.e0 p.e1 p.e2 p.e3 ≤ profileCode4 p.e1 p.e4 p.e7 p.e8 at h2
    change profileCode4 p.e0 p.e1 p.e2 p.e3 ≤ profileCode4 p.e2 p.e5 p.e7 p.e9 at h3
    change profileCode4 p.e0 p.e1 p.e2 p.e3 ≤ profileCode4 p.e3 p.e6 p.e8 p.e9 at h4
    unfold degProfileOk
    simp [h1, h2, h3, h4]

/-- Fast binary search in a sorted `Array Pat5`. -/
def binSearchPat5Aux (arr : Array Pat5) (target : Pat5) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
      if hi <= lo then false
      else
        let mid := (lo + hi) / 2
        let cur := arr[mid]!
        if cur == target then true
        else if Pat5.blt cur target then binSearchPat5Aux arr target fuel (mid + 1) hi
        else binSearchPat5Aux arr target fuel lo mid

def binSearchPat5 (arr : Array Pat5) (target : Pat5) : Bool :=
  binSearchPat5Aux arr target 16 0 arr.size

lemma mem_of_binSearchPat5Aux (arr : Array Pat5) (target : Pat5) :
    ∀ fuel lo hi, binSearchPat5Aux arr target fuel lo hi = true →
      hi ≤ arr.size → target ∈ arr.toList
  | 0, _, _, h, _ => by cases h
  | fuel + 1, lo, hi, h, hhi => by
      simp only [binSearchPat5Aux] at h
      split_ifs at h with hle heq hlt
      · have hmid : (lo + hi) / 2 < arr.size := by omega
        have heq' : arr[(lo + hi) / 2]! = target := beq_iff_eq.mp heq
        rw [← heq']
        have hget : arr[(lo + hi) / 2]! = arr[(lo + hi) / 2] := getElem!_pos arr ((lo + hi) / 2) hmid
        rw [hget]
        exact Array.getElem_mem_toList hmid
      · exact mem_of_binSearchPat5Aux arr target fuel ((lo + hi) / 2 + 1) hi h hhi
      · exact mem_of_binSearchPat5Aux arr target fuel lo ((lo + hi) / 2) h (by omega)

lemma mem_of_binSearchPat5 (arr : Array Pat5) (target : Pat5) (h : binSearchPat5 arr target = true) :
    target ∈ arr.toList :=
  mem_of_binSearchPat5Aux arr target 16 0 arr.size h (le_refl _)

/-- Bounded universal quantifier over `c < bound`. -/
def forallLt (bound : ℕ) (f : ℕ → Bool) : Bool :=
  match bound with
  | 0 => true
  | k + 1 => f k && forallLt k f

lemma of_forallLt {bound : ℕ} {f : ℕ → Bool} (h : forallLt bound f = true) :
    ∀ c < bound, f c = true := by
  induction bound with
  | zero => intro c hc; omega
  | succ k ih =>
      simp only [forallLt, Bool.and_eq_true] at h
      intro c hc
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
      · exact ih h.2 c hlt
      · exact h.1

/-- Complete kernel checker: every valid RGS completion of the 5 canonical prefixes with `< m` colors
that passes `degProfileOk` and `isS5MinBool` is found in `orbits`! -/
def checkRGSCompletePrefix (m : ℕ) (orbits : Array Pat5) (e0 e1 e2 e3 mx3 : ℕ) : Bool :=
  forallLt (min m (mx3 + 2)) fun e4 =>
    let mx4 := max mx3 e4
    forallLt (min m (mx4 + 2)) fun e5 =>
      let mx5 := max mx4 e5
      forallLt (min m (mx5 + 2)) fun e6 =>
        let mx6 := max mx5 e6
        forallLt (min m (mx6 + 2)) fun e7 =>
          let mx7 := max mx6 e7
          forallLt (min m (mx7 + 2)) fun e8 =>
            let mx8 := max mx7 e8
            forallLt (min m (mx8 + 2)) fun e9 =>
              let p : Pat5 := ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
              if degProfileOk p then
                if binSearchPat5 orbits p then true else !isS5MinBool p
              else true

def checkRGSComplete (m : ℕ) (orbits : Array Pat5) : Bool :=
  checkRGSCompletePrefix m orbits 0 0 0 0 0 &&
  checkRGSCompletePrefix m orbits 0 0 0 1 1 &&
  checkRGSCompletePrefix m orbits 0 0 1 1 1 &&
  checkRGSCompletePrefix m orbits 0 0 1 2 2 &&
  checkRGSCompletePrefix m orbits 0 1 2 3 3

/-- Soundness of `checkRGSComplete`: a single `decide +kernel` call proves `orbits` contains
EVERY valid $S_5$-minimal RGS with `< m` colors! -/
theorem mem_of_checkRGSComplete {m : ℕ} {orbits : Array Pat5}
    (hcheck : checkRGSComplete m orbits = true)
    (p : Pat5) (hval : p.Valid m) (hrgs : p.IsRGS) (hmin : p.IsS5Min) :
    p ∈ orbits.toList := by
  rcases isS5Min_prefix_and_degProfile hrgs hmin with ⟨hpre, hdeg⟩
  have hminB : isS5MinBool p = true := isS5MinBool_of_isS5Min hmin
  unfold checkRGSComplete at hcheck
  simp only [Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩
  rcases hval with ⟨_, _, _, _, hv4, hv5, hv6, hv7, hv8, hv9⟩
  rcases hrgs with ⟨_, _, _, _, hr4, hr5, hr6, hr7, hr8, hr9⟩
  have hfinish : ∀ (e0 e1 e2 e3 mx3 : ℕ),
      p.e0 = e0 → p.e1 = e1 → p.e2 = e2 → p.e3 = e3 →
      max (max (max 0 p.e1) p.e2) p.e3 = mx3 →
      checkRGSCompletePrefix m orbits e0 e1 e2 e3 mx3 = true →
      p ∈ orbits.toList := by
    intro e0 e1 e2 e3 mx3 he0 he1 he2 he3 hmx3 hcp
    have h4 := of_forallLt hcp p.e4 (by omega)
    have h5 := of_forallLt h4 p.e5 (by omega)
    have h6 := of_forallLt h5 p.e6 (by omega)
    have h7 := of_forallLt h6 p.e7 (by omega)
    have h8 := of_forallLt h7 p.e8 (by omega)
    have h9 := of_forallLt h8 p.e9 (by omega)
    have hp_eq : (⟨e0, e1, e2, e3, p.e4, p.e5, p.e6, p.e7, p.e8, p.e9⟩ : Pat5) = p := by
      cases p; simp only at he0 he1 he2 he3; subst he0 he1 he2 he3; rfl
    dsimp only at h9
    rw [hp_eq, hdeg, hminB] at h9
    by_cases hb : binSearchPat5 orbits p = true
    · exact mem_of_binSearchPat5 orbits p hb
    · simp [hb] at h9
  rcases hpre with h | h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;> rcases h with ⟨h0, h1, h2, h3⟩
  · exact hfinish 0 0 0 0 0 h0 h1 h2 h3 (by simp [h1, h2, h3]) hc0
  · exact hfinish 0 0 0 1 1 h0 h1 h2 h3 (by simp [h1, h2, h3]) hc1
  · exact hfinish 0 0 1 1 1 h0 h1 h2 h3 (by simp [h1, h2, h3]) hc2
  · exact hfinish 0 0 1 2 2 h0 h1 h2 h3 (by simp [h1, h2, h3]) hc3
  · exact hfinish 0 1 2 3 3 h0 h1 h2 h3 (by simp [h1, h2, h3]) hc4

/-! ### Section 4: Exact Finite-Graph Algebraic Identities (Balance + `rain`-PSD) -/

/-- Ordered 5-tuples of pairwise distinct vertices in `Fin n`. -/
def U5 (n : ℕ) : Finset (Fin 5 → Fin n) :=
  Finset.univ.filter (fun u => Function.Injective u)

/-- Extract the `Pat5` coloring induced by an injective 5-tuple `u : Fin 5 → Fin n`. -/
def extractPat5 {n m t : ℕ} (c : BalancedColoring n m t) (u : Fin 5 → Fin n) : Pat5 :=
  ⟨(c.color (u 0) (u 1)).val, (c.color (u 0) (u 2)).val, (c.color (u 0) (u 3)).val, (c.color (u 0) (u 4)).val,
   (c.color (u 1) (u 2)).val, (c.color (u 1) (u 3)).val, (c.color (u 1) (u 4)).val,
   (c.color (u 2) (u 3)).val, (c.color (u 2) (u 4)).val, (c.color (u 3) (u 4)).val⟩

lemma extractPat5_valid {n m t : ℕ} (c : BalancedColoring n m t) (u : Fin 5 → Fin n) :
    (extractPat5 c u).Valid m :=
  ⟨(c.color _ _).isLt, (c.color _ _).isLt, (c.color _ _).isLt, (c.color _ _).isLt,
   (c.color _ _).isLt, (c.color _ _).isLt, (c.color _ _).isLt, (c.color _ _).isLt,
   (c.color _ _).isLt, (c.color _ _).isLt⟩

lemma extractPat5_edge {n m t : ℕ} (c : BalancedColoring n m t) (u : Fin 5 → Fin n)
    {i j : Fin 5} (hij : i ≠ j) :
    (extractPat5 c u).edge i j = (c.color (u i) (u j)).val := by
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | rfl
    | exact congrArg Fin.val (c.symm _ _)

lemma extractPat5_comp {n m t : ℕ} (c : BalancedColoring n m t) (u : Fin 5 → Fin n)
    (π : Equiv.Perm (Fin 5)) :
    extractPat5 c (u ∘ π) = permPat5 π (extractPat5 c u) := by
  simp only [extractPat5, permPat5, Function.comp_apply]
  congr 1 <;> exact (extractPat5_edge c u (π.injective.ne (by decide))).symm

lemma card_U5_pos {n : ℕ} (hn5 : 5 ≤ n) : (U5 n).Nonempty := by
  let u : Fin 5 → Fin n := fun i => ⟨i.val, by omega⟩
  exact ⟨u, by
    unfold U5
    exact mem_filter.mpr ⟨mem_univ u, fun i j h => Fin.ext (by simpa [u] using congrArg Fin.val h)⟩⟩

/-- Permuting the coordinates of `u ∈ U5 n` preserves sums over `U5 n`. -/
lemma sum_U5_comp {n : ℕ} (π : Equiv.Perm (Fin 5)) (f : (Fin 5 → Fin n) → ℤ) :
    ∑ u ∈ U5 n, f (u ∘ π) = ∑ u ∈ U5 n, f u := by
  refine Finset.sum_nbij (fun u => u ∘ π) ?_ ?_ ?_ ?_
  · intro u hu
    rw [U5, mem_filter] at hu ⊢
    exact ⟨mem_univ _, hu.2.comp π.injective⟩
  · intro u₁ _ u₂ _ h
    funext i
    have := congrFun h (π.symm i)
    simpa using this
  · intro v hv
    rw [Finset.mem_coe, U5, mem_filter] at hv
    refine ⟨v ∘ π.symm, Finset.mem_coe.mpr (by unfold U5; exact mem_filter.mpr ⟨mem_univ _, hv.2.comp π.symm.injective⟩), ?_⟩
    funext i; simp
  · intro _ _; rfl

/-- Single-term balance contribution on a `Pat5` (root 0, extension vertex 4, neighbors 1,2,3). -/
def balAOne (m : ℕ) (yW : Pat7 → ℤ) (q : Pat5) : ℤ :=
  ∑ col : Fin m,
    yW (canonR4 q.e0 q.e1 q.e2 q.e4 q.e5 q.e7 col.val) *
      (if q.e3 = col.val then (m : ℤ) - 1 else -1)

def balBOne (m : ℕ) (yW : Pat7 → ℤ) (q : Pat5) : ℤ :=
  ∑ col : Fin m,
    yW (canonR4 q.e0 q.e1 q.e2 q.e4 q.e5 q.e7 col.val) *
      (3 - (m : ℤ) * ((if q.e0 = col.val then 1 else 0) +
                      (if q.e1 = col.val then 1 else 0) +
                      (if q.e2 = col.val then 1 else 0)))

/-- Symmetrized ($S_5$-summed) exact balance functionals `balA120`, `balB120`. -/
def balA120 (m : ℕ) (yW : Pat7 → ℤ) (p : Pat5) : ℤ :=
  ∑ π : Equiv.Perm (Fin 5), balAOne m yW (permPat5 π p)

def balB120 (m : ℕ) (yW : Pat7 → ℤ) (p : Pat5) : ℤ :=
  ∑ π : Equiv.Perm (Fin 5), balBOne m yW (permPat5 π p)

lemma balA120_perm (m : ℕ) (yW : Pat7 → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    balA120 m yW (permPat5 τ p) = balA120 m yW p := by
  unfold balA120
  simp_rw [permPat5_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => balAOne m yW (permPat5 π p))

lemma balB120_perm (m : ℕ) (yW : Pat7 → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    balB120 m yW (permPat5 τ p) = balB120 m yW p := by
  unfold balB120
  simp_rw [permPat5_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => balBOne m yW (permPat5 π p))

lemma balAOne_recolor {m : ℕ} (yW : Pat7 → ℤ) (σ : Equiv.Perm (Fin m)) (q : Pat5) :
    balAOne m yW (q.map (permFun σ)) = balAOne m yW q := by
  unfold balAOne
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun col _ => ?_
  simp only [Pat5.map, ← permFun_val σ col, canonR4_map_inj (permFun_injective σ)]
  congr 1
  have hiff : (permFun σ q.e3 = permFun σ col.val) ↔ (q.e3 = col.val) :=
    (permFun_injective σ).eq_iff
  simp [hiff]

lemma balBOne_recolor {m : ℕ} (yW : Pat7 → ℤ) (σ : Equiv.Perm (Fin m)) (q : Pat5) :
    balBOne m yW (q.map (permFun σ)) = balBOne m yW q := by
  unfold balBOne
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun col _ => ?_
  simp only [Pat5.map, ← permFun_val σ col, canonR4_map_inj (permFun_injective σ)]
  congr 1
  have h0 : (permFun σ q.e0 = permFun σ col.val) ↔ (q.e0 = col.val) := (permFun_injective σ).eq_iff
  have h1 : (permFun σ q.e1 = permFun σ col.val) ↔ (q.e1 = col.val) := (permFun_injective σ).eq_iff
  have h2 : (permFun σ q.e2 = permFun σ col.val) ↔ (q.e2 = col.val) := (permFun_injective σ).eq_iff
  simp [h0, h1, h2]

lemma balA120_recolor {m : ℕ} (yW : Pat7 → ℤ) (σ : Equiv.Perm (Fin m)) (p : Pat5) :
    balA120 m yW (p.map (permFun σ)) = balA120 m yW p := by
  unfold balA120
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [permPat5_map, balAOne_recolor]

lemma balB120_recolor {m : ℕ} (yW : Pat7 → ℤ) (σ : Equiv.Perm (Fin m)) (p : Pat5) :
    balB120 m yW (p.map (permFun σ)) = balB120 m yW p := by
  unfold balB120
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [permPat5_map, balBOne_recolor]

/-- **Exact Finite-Graph Rooted-$K_4$ Linear Balance Identity** (Zero Fractions, Zero Limits!). -/
theorem sum_balance_eq_zero {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hn5 : 5 ≤ n) (yW : Pat7 → ℤ) :
    ∑ u ∈ U5 n, ((n - 4 : ℤ) * balA120 m yW (extractPat5 c u) -
                 balB120 m yW (extractPat5 c u)) = 0 := by
  -- First prove the single-permutation identity (π = 1)
  have hsingle : ∑ u ∈ U5 n, ((n - 4 : ℤ) * balAOne m yW (extractPat5 c u) -
                              balBOne m yW (extractPat5 c u)) = 0 := by
    let U4 := (Finset.univ : Finset (Fin 4 → Fin n)).filter (fun w => Function.Injective w)
    let rem (w : Fin 4 → Fin n) : Finset (Fin n) :=
      Finset.univ.filter (fun v4 => v4 ≠ w 0 ∧ v4 ≠ w 1 ∧ v4 ≠ w 2 ∧ v4 ≠ w 3)
    let combine (w : Fin 4 → Fin n) (v4 : Fin n) : Fin 5 → Fin n := fun i =>
      if h : i.val < 4 then w ⟨i.val, h⟩ else v4
    -- Reindex U5 n as sigma over w ∈ U4 and v4 ∈ rem w
    have hsplit : ∑ u ∈ U5 n, ((n - 4 : ℤ) * balAOne m yW (extractPat5 c u) -
                               balBOne m yW (extractPat5 c u)) =
        ∑ w ∈ U4, ∑ v4 ∈ rem w,
          ((n - 4 : ℤ) * balAOne m yW (extractPat5 c (combine w v4)) -
           balBOne m yW (extractPat5 c (combine w v4))) := by
      conv_rhs =>
        rw [Finset.sum_sigma' U4 rem (fun w v4 =>
          (n - 4 : ℤ) * balAOne m yW (extractPat5 c (combine w v4)) -
          balBOne m yW (extractPat5 c (combine w v4)))]
      refine Finset.sum_nbij (fun u => ⟨fun i : Fin 4 => u ⟨i.val, by omega⟩, u 4⟩) ?_ ?_ ?_ ?_
      · intro u hu
        rw [U5, mem_filter] at hu
        rw [Finset.mem_sigma]
        refine ⟨mem_filter.mpr ⟨mem_univ _, fun i j h => Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) (hu.2 h))⟩,
                mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_, ?_⟩⟩ <;>
          exact hu.2.ne (Fin.ne_of_val_ne (by simp))
      · intro u1 _ u2 _ h
        have h1 : (fun i : Fin 4 => u1 ⟨i.val, by omega⟩) = (fun i : Fin 4 => u2 ⟨i.val, by omega⟩) :=
          congrArg Sigma.fst h
        have h2 : u1 4 = u2 4 := by
          have := congrArg Sigma.snd h; simpa using this
        funext i; fin_cases i
        · exact congrFun h1 0
        · exact congrFun h1 1
        · exact congrFun h1 2
        · exact congrFun h1 3
        · exact h2
      · intro ⟨w, v4⟩ hwv
        rw [Finset.mem_coe, Finset.mem_sigma] at hwv
        rcases mem_filter.mp hwv.1 with ⟨_, hw_inj⟩
        rcases mem_filter.mp hwv.2 with ⟨_, h0, h1, h2, h3⟩
        have hcomb_inj : Function.Injective (combine w v4) := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp only [combine] at hij
          all_goals
            first | rfl | exact (h0 hij.symm).elim | exact (h1 hij.symm).elim |
                    exact (h2 hij.symm).elim | exact (h3 hij.symm).elim |
                    exact (h0 hij).elim | exact (h1 hij).elim |
                    exact (h2 hij).elim | exact (h3 hij).elim |
                    (have h' := hw_inj hij; simp at h')
        refine ⟨combine w v4, Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hcomb_inj⟩), ?_⟩
        refine Sigma.ext ?_ (heq_of_eq (by simp [combine]))
        funext i; simp [combine]
      · intro u _
        have hcomb : combine (fun i : Fin 4 => u ⟨i.val, by omega⟩) (u 4) = u := by
          funext i; fin_cases i <;> rfl
        rw [hcomb]
    rw [hsplit]
    refine Finset.sum_eq_zero fun w hw => ?_
    rcases mem_filter.mp hw with ⟨_, hw_inj⟩
    -- Swap sums: sum over col : Fin m outside, v4 ∈ rem w inside!
    have hrem_card : (rem w).card = n - 4 := by
      have hset : rem w = Finset.univ \ ({w 0, w 1, w 2, w 3} : Finset (Fin n)) := by
        ext v; simp [rem, not_or]
      have h4_card : ({w 0, w 1, w 2, w 3} : Finset (Fin n)).card = 4 := by
        have hnd : [w 0, w 1, w 2, w 3].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨hw_inj.ne (by decide), hw_inj.ne (by decide), hw_inj.ne (by decide)⟩,
                 ⟨hw_inj.ne (by decide), hw_inj.ne (by decide)⟩, hw_inj.ne (by decide)⟩
        have hto : ({w 0, w 1, w 2, w 3} : Finset (Fin n)) = [w 0, w 1, w 2, w 3].toFinset := by
          ext x; simp
        rw [hto, List.toFinset_card_of_nodup hnd]; rfl
      rw [hset]
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({w 0, w 1, w 2, w 3} : Finset (Fin n)))
      rw [Finset.card_univ, Fintype.card_fin, h4_card] at this
      omega
    -- Rewrite integrand as sum over col : Fin m
    have hrew : ∀ v4 ∈ rem w,
        (n - 4 : ℤ) * balAOne m yW (extractPat5 c (combine w v4)) -
        balBOne m yW (extractPat5 c (combine w v4)) =
        ∑ col : Fin m,
          yW (canonR4 (c.color (w 0) (w 1)).val (c.color (w 0) (w 2)).val (c.color (w 0) (w 3)).val
                      (c.color (w 1) (w 2)).val (c.color (w 1) (w 3)).val (c.color (w 2) (w 3)).val col.val) *
          ((n - 4 : ℤ) * (if (c.color (w 0) v4).val = col.val then (m : ℤ) - 1 else -1) -
           (3 - (m : ℤ) * ((if (c.color (w 0) (w 1)).val = col.val then 1 else 0) +
                           (if (c.color (w 0) (w 2)).val = col.val then 1 else 0) +
                           (if (c.color (w 0) (w 3)).val = col.val then 1 else 0)))) := by
      intro v4 _
      have hc0 : combine w v4 0 = w 0 := rfl
      have hc1 : combine w v4 1 = w 1 := rfl
      have hc2 : combine w v4 2 = w 2 := rfl
      have hc3 : combine w v4 3 = w 3 := rfl
      have hc4 : combine w v4 4 = v4 := rfl
      unfold balAOne balBOne extractPat5
      simp only [hc0, hc1, hc2, hc3, hc4, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun col _ => by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_eq_zero fun col _ => ?_
    rw [← Finset.mul_sum]
    suffices hzero : ∑ v4 ∈ rem w,
        ((n - 4 : ℤ) * (if (c.color (w 0) v4).val = col.val then (m : ℤ) - 1 else -1) -
         (3 - (m : ℤ) * ((if (c.color (w 0) (w 1)).val = col.val then 1 else 0) +
                         (if (c.color (w 0) (w 2)).val = col.val then 1 else 0) +
                         (if (c.color (w 0) (w 3)).val = col.val then 1 else 0)))) = 0 by
      rw [hzero, mul_zero]
    -- Count hits of color `col` inside `rem w`: exact `t - deg3`!
    let hits := (rem w).filter (fun v4 => (c.color (w 0) v4).val = col.val)
    let excl := ({w 1, w 2, w 3} : Finset (Fin n)).filter (fun v => (c.color (w 0) v).val = col.val)
    have hexcl_sub : excl ⊆ c.colorNeighbors (w 0) col := by
      intro v hv
      rcases mem_filter.mp hv with ⟨hvm, hvc⟩
      refine c.mem_colorNeighbors.mpr ⟨?_, Fin.ext hvc⟩
      simp only [mem_insert, mem_singleton] at hvm
      rcases hvm with rfl | rfl | rfl <;> exact hw_inj.ne (by decide)
    have hhits_eq : hits = c.colorNeighbors (w 0) col \ excl := by
      have hcol_iff : ∀ u : Fin n, c.color (w 0) u = col ↔ (c.color (w 0) u).val = col.val :=
        fun _ => Fin.ext_iff
      ext v
      simp only [hits, rem, excl, mem_filter, mem_univ, true_and, mem_sdiff, c.mem_colorNeighbors,
        mem_insert, mem_singleton, hcol_iff]
      constructor
      · rintro ⟨⟨h0, h1, h2, h3⟩, hc⟩
        refine ⟨⟨h0, hc⟩, fun h => ?_⟩
        rcases h.1 with h' | h' | h'
        · exact h1 h'
        · exact h2 h'
        · exact h3 h'
      · rintro ⟨⟨h0, hc⟩, hnot⟩
        refine ⟨⟨h0, ?_, ?_, ?_⟩, hc⟩
        · intro heq; exact hnot ⟨Or.inl heq, hc⟩
        · intro heq; exact hnot ⟨Or.inr (Or.inl heq), hc⟩
        · intro heq; exact hnot ⟨Or.inr (Or.inr heq), hc⟩
    have hexcl_card : (excl.card : ℤ) =
        (if (c.color (w 0) (w 1)).val = col.val then 1 else 0) +
        (if (c.color (w 0) (w 2)).val = col.val then 1 else 0) +
        (if (c.color (w 0) (w 3)).val = col.val then 1 else 0) := by
      have h12 : w 1 ≠ w 2 := hw_inj.ne (by decide)
      have h13 : w 1 ≠ w 3 := hw_inj.ne (by decide)
      have h23 : w 2 ≠ w 3 := hw_inj.ne (by decide)
      have hnat : excl.card = ∑ v ∈ ({w 1, w 2, w 3} : Finset (Fin n)),
          if (c.color (w 0) v).val = col.val then 1 else 0 := by
        rw [Finset.card_filter]
      rw [hnat, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton]
      push_cast; ring
    have hhits_card : (hits.card : ℤ) + (excl.card : ℤ) = (t : ℤ) := by
      have hnat := Finset.card_sdiff_add_card_eq_card hexcl_sub
      rw [← hhits_eq, c.card_colorNeighbors] at hnat
      exact_mod_cast hnat
    have hsum_if : ∑ v4 ∈ rem w, (if (c.color (w 0) v4).val = col.val then (m : ℤ) - 1 else -1) =
        (m : ℤ) * (hits.card : ℤ) - ((rem w).card : ℤ) := by
      have hsplit2 : ∑ v4 ∈ rem w, (if (c.color (w 0) v4).val = col.val then (m : ℤ) - 1 else -1) =
          ∑ v4 ∈ rem w, ((if (c.color (w 0) v4).val = col.val then (m : ℤ) else 0) - 1) := by
        refine Finset.sum_congr rfl fun v4 _ => by split_ifs <;> ring
      rw [hsplit2, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      change (hits.card : ℤ) * (m : ℤ) - ((rem w).card : ℤ) = _
      ring
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_if, Finset.sum_const, nsmul_eq_mul]
    have hremZ : ((rem w).card : ℤ) = (n : ℤ) - 4 := by
      rw [hrem_card]; omega
    have hnZ : (n : ℤ) = (m : ℤ) * (t : ℤ) + 1 := by exact_mod_cast hn
    rw [hremZ, ← hexcl_card]
    have hmt : (m : ℤ) * ((hits.card : ℤ) + (excl.card : ℤ)) = (n : ℤ) - 1 := by
      rw [hhits_card]; linarith
    calc (n - 4 : ℤ) * ((m : ℤ) * (hits.card : ℤ) - ((n : ℤ) - 4)) -
          (n - 4 : ℤ) * (3 - (m : ℤ) * (excl.card : ℤ))
        = (n - 4 : ℤ) * ((m : ℤ) * ((hits.card : ℤ) + (excl.card : ℤ)) - ((n : ℤ) - 1)) := by ring
      _ = 0 := by rw [hmt]; ring
  -- Sum the single-permutation identity over all π ∈ S₅ using `sum_U5_comp`!
  calc ∑ u ∈ U5 n, ((n - 4 : ℤ) * balA120 m yW (extractPat5 c u) - balB120 m yW (extractPat5 c u))
      = ∑ u ∈ U5 n, ∑ π : Equiv.Perm (Fin 5),
          ((n - 4 : ℤ) * balAOne m yW (permPat5 π (extractPat5 c u)) -
           balBOne m yW (permPat5 π (extractPat5 c u))) := by
        refine Finset.sum_congr rfl fun u _ => by
          simp only [balA120, balB120, Finset.mul_sum, Finset.sum_sub_distrib]
    _ = ∑ π : Equiv.Perm (Fin 5), ∑ u ∈ U5 n,
          ((n - 4 : ℤ) * balAOne m yW (extractPat5 c (u ∘ π)) -
           balBOne m yW (extractPat5 c (u ∘ π))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun u _ => by
          rw [extractPat5_comp]
    _ = ∑ _π : Equiv.Perm (Fin 5), (0 : ℤ) := by
        refine Finset.sum_congr rfl fun π _ =>
          (sum_U5_comp π (fun u =>
            (n - 4 : ℤ) * balAOne m yW (extractPat5 c u) -
            balBOne m yW (extractPat5 c u))).trans hsingle
    _ = 0 := by simp

/-! #### Fast 20-Pair Balance Evaluator (6× Faster in Lean Kernel, Proved `balA120 = 6 * balA20`) -/

/-- The 20 canonical `(v0, v1, v2, v3, v4)` vertex orderings (each `(v0, v4)` with `v1 < v2 < v3`). -/
def pairs20 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  let all5 : List (Fin 5) := [0, 1, 2, 3, 4]
  all5.flatMap fun v4 =>
    (all5.filter (· != v4)).map fun v0 =>
      match all5.filter (fun v => v != v4 && v != v0) with
      | [v1, v2, v3] => (v0, v1, v2, v3, v4)
      | _ => (0, 1, 2, 3, 4)

/-- Top-level tail-recursive sum accumulator `acc + ∑_{k < col} f k`. -/
def sumLoop (f : ℕ → ℤ) : ℕ → ℤ → ℤ
  | 0, s => s
  | k + 1, s => sumLoop f k (s + f k)

private lemma sumLoop_eq_sum_fin (f : ℕ → ℤ) :
    ∀ (k : ℕ) (acc : ℤ), sumLoop f k acc = acc + ∑ i : Fin k, f i.val
  | 0, acc => by simp [sumLoop]
  | j + 1, acc => by
      simp only [sumLoop]
      rw [sumLoop_eq_sum_fin f j (acc + f j), Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring

def balA20Step (m : ℕ) (yW : Pat7 → ℤ) (p : Pat5) (vp : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) (acc : ℤ) : ℤ :=
  let (v0, v1, v2, v3, v4) := vp
  let a0 := p.edge v0 v1; let a1 := p.edge v0 v2; let a2 := p.edge v0 v3
  let a3 := p.edge v1 v2; let a4 := p.edge v1 v3; let a5 := p.edge v2 v3
  let ce := p.edge v0 v4
  sumLoop (fun k =>
    let yv := yW (canonR4 a0 a1 a2 a3 a4 a5 k)
    if yv == 0 then 0 else yv * (if ce == k then (m : ℤ) - 1 else -1)) m acc

def balB20Step (m : ℕ) (yW : Pat7 → ℤ) (p : Pat5) (vp : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) (acc : ℤ) : ℤ :=
  let (v0, v1, v2, v3, _) := vp
  let a0 := p.edge v0 v1; let a1 := p.edge v0 v2; let a2 := p.edge v0 v3
  let a3 := p.edge v1 v2; let a4 := p.edge v1 v3; let a5 := p.edge v2 v3
  sumLoop (fun k =>
    let yv := yW (canonR4 a0 a1 a2 a3 a4 a5 k)
    let deg : ℤ := (if a0 == k then 1 else 0) + (if a1 == k then 1 else 0) + (if a2 == k then 1 else 0)
    if yv == 0 then 0 else yv * (3 - (m : ℤ) * deg)) m acc

def balA20Fast (m : ℕ) (yW : Pat7 → ℤ) (p : Pat5) : ℤ :=
  pairs20.foldl (fun acc vp => balA20Step m yW p vp acc) 0

def balB20Fast (m : ℕ) (yW : Pat7 → ℤ) (p : Pat5) : ℤ :=
  pairs20.foldl (fun acc vp => balB20Step m yW p vp acc) 0

private lemma perm_fix04_cases (σ : Equiv.Perm (Fin 5)) (hσ0 : σ 0 = 0) (hσ4 : σ 4 = 4) :
    (σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3) ∨ (σ 1 = 1 ∧ σ 2 = 3 ∧ σ 3 = 2) ∨
    (σ 1 = 2 ∧ σ 2 = 1 ∧ σ 3 = 3) ∨ (σ 1 = 2 ∧ σ 2 = 3 ∧ σ 3 = 1) ∨
    (σ 1 = 3 ∧ σ 2 = 1 ∧ σ 3 = 2) ∨ (σ 1 = 3 ∧ σ 2 = 2 ∧ σ 3 = 1) := by
  have h1 : σ 1 ≠ 0 ∧ σ 1 ≠ 4 := ⟨by rw [← hσ0]; exact σ.injective.ne (by decide), by rw [← hσ4]; exact σ.injective.ne (by decide)⟩
  have h2 : σ 2 ≠ 0 ∧ σ 2 ≠ 4 := ⟨by rw [← hσ0]; exact σ.injective.ne (by decide), by rw [← hσ4]; exact σ.injective.ne (by decide)⟩
  have h3 : σ 3 ≠ 0 ∧ σ 3 ≠ 4 := ⟨by rw [← hσ0]; exact σ.injective.ne (by decide), by rw [← hσ4]; exact σ.injective.ne (by decide)⟩
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
  have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  have h1v : (σ 1).val = 1 ∨ (σ 1).val = 2 ∨ (σ 1).val = 3 := by
    have ha : (σ 1).val ≠ 0 := fun h => h1.1 (Fin.ext h)
    have hb : (σ 1).val ≠ 4 := fun h => h1.2 (Fin.ext h)
    omega
  have h2v : (σ 2).val = 1 ∨ (σ 2).val = 2 ∨ (σ 2).val = 3 := by
    have ha : (σ 2).val ≠ 0 := fun h => h2.1 (Fin.ext h)
    have hb : (σ 2).val ≠ 4 := fun h => h2.2 (Fin.ext h)
    omega
  have h3v : (σ 3).val = 1 ∨ (σ 3).val = 2 ∨ (σ 3).val = 3 := by
    have ha : (σ 3).val ≠ 0 := fun h => h3.1 (Fin.ext h)
    have hb : (σ 3).val ≠ 4 := fun h => h3.2 (Fin.ext h)
    omega
  rcases h1v with h1e | h1e | h1e <;> rcases h2v with h2e | h2e | h2e <;> rcases h3v with h3e | h3e | h3e <;>
    first
      | exact (h12 (Fin.ext (by omega))).elim
      | exact (h13 (Fin.ext (by omega))).elim
      | exact (h23 (Fin.ext (by omega))).elim
      | simp [Fin.ext_iff, h1e, h2e, h3e]

/-- Every `S_3`-permutation of `(v1, v2, v3)` leaves `balAOne` and `balBOne` unchanged! -/
private lemma balAOne_s3_inv (m : ℕ) (yW : Pat7 → ℤ) (p : Pat5)
    (π₁ π₂ : Equiv.Perm (Fin 5)) (h0 : π₁ 0 = π₂ 0) (h4 : π₁ 4 = π₂ 4) :
    balAOne m yW (permPat5 π₁ p) = balAOne m yW (permPat5 π₂ p) := by
  let σ : Equiv.Perm (Fin 5) := π₁.symm * π₂
  have hσ0 : σ 0 = 0 := by simp [σ, ← h0]
  have hσ4 : σ 4 = 4 := by simp [σ, ← h4]
  have hπ2 : π₂ = π₁ * σ := by apply Equiv.ext; intro x; simp [σ]
  rw [hπ2, ← permPat5_mul]
  generalize permPat5 π₁ p = q
  unfold balAOne
  refine Finset.sum_congr rfl fun col _ => ?_
  rcases perm_fix04_cases σ hσ0 hσ4 with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
  · simp only [permPat5, hσ0, hσ4, s1, s2, s3]; rfl
  · simp only [permPat5, hσ0, hσ4, s1, s2, s3]
    change _ = yW (canonR4 q.e0 q.e2 q.e1 q.e5 q.e4 q.e7 col.val) * _
    rw [canonR4_s3_swap23]; rfl
  · simp only [permPat5, hσ0, hσ4, s1, s2, s3]
    change _ = yW (canonR4 q.e1 q.e0 q.e2 q.e4 q.e7 q.e5 col.val) * _
    rw [canonR4_s3_swap12]; rfl
  · simp only [permPat5, hσ0, hσ4, s1, s2, s3]
    change _ = yW (canonR4 q.e1 q.e2 q.e0 q.e7 q.e4 q.e5 col.val) * _
    rw [canonR4_s3_swap12, canonR4_s3_swap23]; rfl
  · simp only [permPat5, hσ0, hσ4, s1, s2, s3]
    change _ = yW (canonR4 q.e2 q.e0 q.e1 q.e5 q.e7 q.e4 col.val) * _
    rw [canonR4_s3_swap23, canonR4_s3_swap12]; rfl
  · simp only [permPat5, hσ0, hσ4, s1, s2, s3]
    change _ = yW (canonR4 q.e2 q.e1 q.e0 q.e7 q.e5 q.e4 col.val) * _
    rw [canonR4_s3_swap12, canonR4_s3_swap23, canonR4_s3_swap12]; rfl

private lemma balBOne_s3_inv (m : ℕ) (yW : Pat7 → ℤ) (p : Pat5)
    (π₁ π₂ : Equiv.Perm (Fin 5)) (h0 : π₁ 0 = π₂ 0) (h4 : π₁ 4 = π₂ 4) :
    balBOne m yW (permPat5 π₁ p) = balBOne m yW (permPat5 π₂ p) := by
  let σ : Equiv.Perm (Fin 5) := π₁.symm * π₂
  have hσ0 : σ 0 = 0 := by simp [σ, ← h0]
  have hσ4 : σ 4 = 4 := by simp [σ, ← h4]
  have hπ2 : π₂ = π₁ * σ := by apply Equiv.ext; intro x; simp [σ]
  rw [hπ2, ← permPat5_mul]
  generalize permPat5 π₁ p = q
  unfold balBOne
  refine Finset.sum_congr rfl fun col _ => ?_
  rcases perm_fix04_cases σ hσ0 hσ4 with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
  · simp only [permPat5, hσ0, hσ4, s1, s2, s3]; rfl
  · simp only [permPat5, hσ0, hσ4, s1, s2, s3]
    change _ = yW (canonR4 q.e0 q.e2 q.e1 q.e5 q.e4 q.e7 col.val) *
      (3 - (m : ℤ) * ((if q.e0 = col.val then 1 else 0) + (if q.e2 = col.val then 1 else 0) + (if q.e1 = col.val then 1 else 0)))
    rw [canonR4_s3_swap23]; ring
  · simp only [permPat5, hσ0, hσ4, s1, s2, s3]
    change _ = yW (canonR4 q.e1 q.e0 q.e2 q.e4 q.e7 q.e5 col.val) *
      (3 - (m : ℤ) * ((if q.e1 = col.val then 1 else 0) + (if q.e0 = col.val then 1 else 0) + (if q.e2 = col.val then 1 else 0)))
    rw [canonR4_s3_swap12]; ring
  · simp only [permPat5, hσ0, hσ4, s1, s2, s3]
    change _ = yW (canonR4 q.e1 q.e2 q.e0 q.e7 q.e4 q.e5 col.val) *
      (3 - (m : ℤ) * ((if q.e1 = col.val then 1 else 0) + (if q.e2 = col.val then 1 else 0) + (if q.e0 = col.val then 1 else 0)))
    rw [canonR4_s3_swap12, canonR4_s3_swap23]; ring
  · simp only [permPat5, hσ0, hσ4, s1, s2, s3]
    change _ = yW (canonR4 q.e2 q.e0 q.e1 q.e5 q.e7 q.e4 col.val) *
      (3 - (m : ℤ) * ((if q.e2 = col.val then 1 else 0) + (if q.e0 = col.val then 1 else 0) + (if q.e1 = col.val then 1 else 0)))
    rw [canonR4_s3_swap23, canonR4_s3_swap12]; ring
  · simp only [permPat5, hσ0, hσ4, s1, s2, s3]
    change _ = yW (canonR4 q.e2 q.e1 q.e0 q.e7 q.e5 q.e4 col.val) *
      (3 - (m : ℤ) * ((if q.e2 = col.val then 1 else 0) + (if q.e1 = col.val then 1 else 0) + (if q.e0 = col.val then 1 else 0)))
    rw [canonR4_s3_swap12, canonR4_s3_swap23, canonR4_s3_swap12]; ring

private lemma pairs20_nodup : ∀ vp ∈ pairs20,
    [vp.1, vp.2.1, vp.2.2.1, vp.2.2.2.1, vp.2.2.2.2].Nodup := by
  decide +kernel

private lemma pairs20_fiber_card : ∀ (a b : Fin 5), a ≠ b →
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = a ∧ π 4 = b)).card = 6 := by
  intro a b hab
  have hcnt : ∀ (a b : Fin 5), a ≠ b →
      (allPerms5Exact.map fun t => if t.1 = a ∧ t.2.2.2.2 = b then (1 : ℕ) else 0).sum = 6 := by
    decide +kernel
  have h1 : (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = a ∧ π 4 = b)).card =
      ∑ π : Equiv.Perm (Fin 5), if π 0 = a ∧ π 4 = b then (1 : ℕ) else 0 := by
    rw [Finset.sum_boole]; simp
  rw [h1, sum_perm5_eq_list (fun t => if t.1 = a ∧ t.2.2.2.2 = b then (1 : ℕ) else 0)]
  exact hcnt a b hab

private lemma pairs20_cover : ∀ (a b : Fin 5), a ≠ b →
    (pairs20.filter (fun vp => vp.1 == a && vp.2.2.2.2 == b)).length = 1 := by
  decide +kernel

private lemma foldl_add_eq_sum_list {α : Type*} (l : List α) (f : α → ℤ) (acc : ℤ) :
    l.foldl (fun s x => s + f x) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (acc + f x)]; ring

lemma balA120_eq_six_mul_fast (m : ℕ) (yW : Pat7 → ℤ) (p : Pat5) :
    balA120 m yW p = 6 * balA20Fast m yW p := by
  -- Express balA20Fast as a sum over pairs20 of balAOne (permPat5 (vpToPerm vp) p)
  have hstep : ∀ vp (hvp : vp ∈ pairs20) (acc : ℤ),
      balA20Step m yW p vp acc = acc + balAOne m yW (permPat5 (vpToPerm vp (pairs20_nodup vp hvp)) p) := by
    intro vp hvp acc
    rcases vp with ⟨v0, v1, v2, v3, v4⟩
    unfold balA20Step; dsimp only
    rw [sumLoop_eq_sum_fin]
    congr 1
    unfold balAOne
    refine Finset.sum_congr rfl fun col _ => ?_
    simp only [permPat5, vpToPerm_0, vpToPerm_1, vpToPerm_2, vpToPerm_3, vpToPerm_4, beq_iff_eq]
    split_ifs <;> simp_all
  -- Foldl over pairs20 equals sum over pairs (a, b) with a ≠ b!
  let g (a b : Fin 5) : ℤ :=
    if h : a ≠ b then
      match h1 : pairs20.filter (fun vp => vp.1 == a && vp.2.2.2.2 == b) with
      | vp :: _ =>
          if hvp : vp ∈ pairs20 then balAOne m yW (permPat5 (vpToPerm vp (pairs20_nodup vp hvp)) p) else 0
      | [] => 0
    else 0
  have h120 : balA120 m yW p = ∑ a : Fin 5, ∑ b ∈ Finset.univ.erase a, (6 : ℤ) * g a b := by
    unfold balA120
    have hpart : (Finset.univ : Finset (Equiv.Perm (Fin 5))) =
        Finset.univ.biUnion (fun a : Fin 5 => (Finset.univ.erase a).biUnion (fun b : Fin 5 =>
          Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = a ∧ π 4 = b))) := by
      ext π; simp only [mem_univ, mem_biUnion, mem_erase, mem_filter, true_and, and_true, true_iff]
      exact ⟨π 0, π 4, π.injective.ne (by decide), rfl, rfl⟩
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun b hb => ?_
        have hab : a ≠ b := (mem_erase.mp hb).1.symm
        have hconst : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = a ∧ π 4 = b),
            balAOne m yW (permPat5 π p) = g a b := by
          intro π hπ
          rcases mem_filter.mp hπ with ⟨_, hπ0, hπ4⟩
          have hcov := pairs20_cover a b hab
          dsimp only [g]; rw [dif_pos hab]
          split
          · rename_i vp rest hf
            have hmem : vp ∈ pairs20.filter (fun vp => vp.1 == a && vp.2.2.2.2 == b) := by rw [hf]; simp
            rcases List.mem_filter.mp hmem with ⟨hvp, hcond⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rw [dif_pos hvp]
            exact balAOne_s3_inv m yW p π (vpToPerm vp (pairs20_nodup vp hvp))
              (hπ0.trans hcond.1.symm) (hπ4.trans hcond.2.symm)
          · rename_i hf; rw [hf] at hcov; simp at hcov
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, pairs20_fiber_card a b hab, nsmul_eq_mul]
        simp only [Nat.cast_ofNat]
      · intro b1 _ b2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro π h1 h2; exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
    · intro a1 _ a2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro π h1 h2
      rcases mem_biUnion.mp h1 with ⟨_, _, h1'⟩
      rcases mem_biUnion.mp h2 with ⟨_, _, h2'⟩
      exact hne ((mem_filter.mp h1').2.1.symm.trans (mem_filter.mp h2').2.1)
  have hfast : balA20Fast m yW p = ∑ a : Fin 5, ∑ b ∈ Finset.univ.erase a, g a b := by
    have hfold : ∀ (l : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)),
        (∀ vp ∈ l, vp ∈ pairs20) →
        ∀ acc,
        l.foldl (fun acc vp => balA20Step m yW p vp acc) acc =
        acc + (l.map (fun vp => g vp.1 vp.2.2.2.2)).sum := by
      intro l
      induction l with
      | nil => intro _ acc; simp
      | cons vp vps ih =>
          intro hsub acc
          have hvp : vp ∈ pairs20 := hsub vp List.mem_cons_self
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          have h1 := hstep vp hvp acc
          have hge : balAOne m yW (permPat5 (vpToPerm vp (pairs20_nodup vp hvp)) p) = g vp.1 vp.2.2.2.2 := by
            have hne : vp.1 ≠ vp.2.2.2.2 := by
              have hnd := pairs20_nodup vp hvp
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
              exact hnd.1.2.2.2
            have hcov := pairs20_cover vp.1 vp.2.2.2.2 hne
            dsimp only [g]; rw [dif_pos hne]
            split
            · rename_i vp' rest hf
              have hmem : vp' ∈ pairs20.filter (fun x => x.1 == vp.1 && x.2.2.2.2 == vp.2.2.2.2) := by rw [hf]; simp
              rcases List.mem_filter.mp hmem with ⟨hvp', hcond⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rw [dif_pos hvp']
              exact balAOne_s3_inv m yW p (vpToPerm vp (pairs20_nodup vp hvp)) (vpToPerm vp' (pairs20_nodup vp' hvp'))
                (by simp [vpToPerm_0, hcond.1]) (by simp [vpToPerm_4, hcond.2])
            · rename_i hf; rw [hf] at hcov; simp at hcov
          rw [h1, hge, ih (fun x hx => hsub x (List.mem_cons_of_mem vp hx))]
          ring
    rw [balA20Fast, hfold pairs20 (fun _ h => h) 0, zero_add]
    have hperm : (pairs20.map (fun vp => (vp.1, vp.2.2.2.2))).Nodup ∧
        ∀ ab : Fin 5 × Fin 5, ab ∈ pairs20.map (fun vp => (vp.1, vp.2.2.2.2)) ↔ ab.1 ≠ ab.2 := by
      decide +kernel
    have hsum_l : (pairs20.map (fun vp => g vp.1 vp.2.2.2.2)).sum =
        ∑ ab ∈ (pairs20.map (fun vp => (vp.1, vp.2.2.2.2))).toFinset, g ab.1 ab.2 := by
      rw [List.sum_toFinset _ hperm.1, List.map_map]; rfl
    rw [hsum_l]
    have hset : (pairs20.map (fun vp => (vp.1, vp.2.2.2.2))).toFinset =
        Finset.univ.biUnion (fun a : Fin 5 => (Finset.univ.erase a).image (fun b => (a, b))) := by
      ext ⟨a, b⟩; simp [hperm.2, ne_comm]
    rw [hset, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2)]
    · intro a1 _ a2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      rcases mem_image.mp h1 with ⟨_, _, h1'⟩
      rcases mem_image.mp h2 with ⟨_, _, h2'⟩
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  rw [h120, hfast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]

lemma balB120_eq_six_mul_fast (m : ℕ) (yW : Pat7 → ℤ) (p : Pat5) :
    balB120 m yW p = 6 * balB20Fast m yW p := by
  have hstep : ∀ vp (hvp : vp ∈ pairs20) (acc : ℤ),
      balB20Step m yW p vp acc = acc + balBOne m yW (permPat5 (vpToPerm vp (pairs20_nodup vp hvp)) p) := by
    intro vp hvp acc
    rcases vp with ⟨v0, v1, v2, v3, v4⟩
    unfold balB20Step; dsimp only
    rw [sumLoop_eq_sum_fin]
    congr 1
    unfold balBOne
    refine Finset.sum_congr rfl fun col _ => ?_
    simp only [permPat5, vpToPerm_0, vpToPerm_1, vpToPerm_2, vpToPerm_3, vpToPerm_4, beq_iff_eq]
    split_ifs <;> simp_all
  let g (a b : Fin 5) : ℤ :=
    if h : a ≠ b then
      match h1 : pairs20.filter (fun vp => vp.1 == a && vp.2.2.2.2 == b) with
      | vp :: _ =>
          if hvp : vp ∈ pairs20 then balBOne m yW (permPat5 (vpToPerm vp (pairs20_nodup vp hvp)) p) else 0
      | [] => 0
    else 0
  have h120 : balB120 m yW p = ∑ a : Fin 5, ∑ b ∈ Finset.univ.erase a, (6 : ℤ) * g a b := by
    unfold balB120
    have hpart : (Finset.univ : Finset (Equiv.Perm (Fin 5))) =
        Finset.univ.biUnion (fun a : Fin 5 => (Finset.univ.erase a).biUnion (fun b : Fin 5 =>
          Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = a ∧ π 4 = b))) := by
      ext π; simp only [mem_univ, mem_biUnion, mem_erase, mem_filter, true_and, and_true, true_iff]
      exact ⟨π 0, π 4, π.injective.ne (by decide), rfl, rfl⟩
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun b hb => ?_
        have hab : a ≠ b := (mem_erase.mp hb).1.symm
        have hconst : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π 0 = a ∧ π 4 = b),
            balBOne m yW (permPat5 π p) = g a b := by
          intro π hπ
          rcases mem_filter.mp hπ with ⟨_, hπ0, hπ4⟩
          have hcov := pairs20_cover a b hab
          dsimp only [g]; rw [dif_pos hab]
          split
          · rename_i vp rest hf
            have hmem : vp ∈ pairs20.filter (fun vp => vp.1 == a && vp.2.2.2.2 == b) := by rw [hf]; simp
            rcases List.mem_filter.mp hmem with ⟨hvp, hcond⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rw [dif_pos hvp]
            exact balBOne_s3_inv m yW p π (vpToPerm vp (pairs20_nodup vp hvp))
              (hπ0.trans hcond.1.symm) (hπ4.trans hcond.2.symm)
          · rename_i hf; rw [hf] at hcov; simp at hcov
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, pairs20_fiber_card a b hab, nsmul_eq_mul]
        simp only [Nat.cast_ofNat]
      · intro b1 _ b2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro π h1 h2; exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
    · intro a1 _ a2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro π h1 h2
      rcases mem_biUnion.mp h1 with ⟨_, _, h1'⟩
      rcases mem_biUnion.mp h2 with ⟨_, _, h2'⟩
      exact hne ((mem_filter.mp h1').2.1.symm.trans (mem_filter.mp h2').2.1)
  have hfast : balB20Fast m yW p = ∑ a : Fin 5, ∑ b ∈ Finset.univ.erase a, g a b := by
    have hfold : ∀ (l : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)),
        (∀ vp ∈ l, vp ∈ pairs20) →
        ∀ acc,
        l.foldl (fun acc vp => balB20Step m yW p vp acc) acc =
        acc + (l.map (fun vp => g vp.1 vp.2.2.2.2)).sum := by
      intro l
      induction l with
      | nil => intro _ acc; simp
      | cons vp vps ih =>
          intro hsub acc
          have hvp : vp ∈ pairs20 := hsub vp List.mem_cons_self
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          have h1 := hstep vp hvp acc
          have hge : balBOne m yW (permPat5 (vpToPerm vp (pairs20_nodup vp hvp)) p) = g vp.1 vp.2.2.2.2 := by
            have hne : vp.1 ≠ vp.2.2.2.2 := by
              have hnd := pairs20_nodup vp hvp
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
              exact hnd.1.2.2.2
            have hcov := pairs20_cover vp.1 vp.2.2.2.2 hne
            dsimp only [g]; rw [dif_pos hne]
            split
            · rename_i vp' rest hf
              have hmem : vp' ∈ pairs20.filter (fun x => x.1 == vp.1 && x.2.2.2.2 == vp.2.2.2.2) := by rw [hf]; simp
              rcases List.mem_filter.mp hmem with ⟨hvp', hcond⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rw [dif_pos hvp']
              exact balBOne_s3_inv m yW p (vpToPerm vp (pairs20_nodup vp hvp)) (vpToPerm vp' (pairs20_nodup vp' hvp'))
                (by simp [vpToPerm_0, hcond.1]) (by simp [vpToPerm_4, hcond.2])
            · rename_i hf; rw [hf] at hcov; simp at hcov
          rw [h1, hge, ih (fun x hx => hsub x (List.mem_cons_of_mem vp hx))]
          ring
    rw [balB20Fast, hfold pairs20 (fun _ h => h) 0, zero_add]
    have hperm : (pairs20.map (fun vp => (vp.1, vp.2.2.2.2))).Nodup ∧
        ∀ ab : Fin 5 × Fin 5, ab ∈ pairs20.map (fun vp => (vp.1, vp.2.2.2.2)) ↔ ab.1 ≠ ab.2 := by
      decide +kernel
    have hsum_l : (pairs20.map (fun vp => g vp.1 vp.2.2.2.2)).sum =
        ∑ ab ∈ (pairs20.map (fun vp => (vp.1, vp.2.2.2.2))).toFinset, g ab.1 ab.2 := by
      rw [List.sum_toFinset _ hperm.1, List.map_map]; rfl
    rw [hsum_l]
    have hset : (pairs20.map (fun vp => (vp.1, vp.2.2.2.2))).toFinset =
        Finset.univ.biUnion (fun a : Fin 5 => (Finset.univ.erase a).image (fun b => (a, b))) := by
      ext ⟨a, b⟩; simp [hperm.2, ne_comm]
    rw [hset, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2)]
    · intro a1 _ a2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      rcases mem_image.mp h1 with ⟨_, _, h1'⟩
      rcases mem_image.mp h2 with ⟨_, _, h2'⟩
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  rw [h120, hfast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]

/-! #### Exact `rain`-Block PSD Sum-of-Squares Identity (`m = 5`, Pure Integer) -/

/-- Evaluates a `rain` cut vector `vCut` (indexed by `0..124` via `25*a + 5*b + c`) on a `Pat5`
with root triangle `(0, 1, 2)` and extension vertices `3, 4`. -/
def rainS5One (vCut : Fin 5 → Fin 5 → Fin 5 → ℤ) (q : Pat5) : ℤ :=
  if h : q.e0 < 5 ∧ q.e1 < 5 ∧ q.e4 < 5 ∧ q.e2 < 5 ∧ q.e5 < 5 ∧ q.e7 < 5 ∧
         q.e3 < 5 ∧ q.e6 < 5 ∧ q.e8 < 5 then
    ∑ φ : Equiv.Perm (Fin 5),
      if φ ⟨q.e0, h.1⟩ = 0 ∧ φ ⟨q.e1, h.2.1⟩ = 1 ∧ φ ⟨q.e4, h.2.2.1⟩ = 2 then
        vCut (φ ⟨q.e2, h.2.2.2.1⟩) (φ ⟨q.e5, h.2.2.2.2.1⟩) (φ ⟨q.e7, h.2.2.2.2.2.1⟩) *
        vCut (φ ⟨q.e3, h.2.2.2.2.2.2.1⟩) (φ ⟨q.e6, h.2.2.2.2.2.2.2.1⟩) (φ ⟨q.e8, h.2.2.2.2.2.2.2.2⟩)
      else 0
  else 0

def rainD4One (vCut : Fin 5 → Fin 5 → Fin 5 → ℤ) (q : Pat5) : ℤ :=
  if h : q.e0 < 5 ∧ q.e1 < 5 ∧ q.e4 < 5 ∧ q.e2 < 5 ∧ q.e5 < 5 ∧ q.e7 < 5 then
    ∑ φ : Equiv.Perm (Fin 5),
      if φ ⟨q.e0, h.1⟩ = 0 ∧ φ ⟨q.e1, h.2.1⟩ = 1 ∧ φ ⟨q.e4, h.2.2.1⟩ = 2 then
        (vCut (φ ⟨q.e2, h.2.2.2.1⟩) (φ ⟨q.e5, h.2.2.2.2.1⟩) (φ ⟨q.e7, h.2.2.2.2.2⟩)) ^ 2
      else 0
  else 0

def rainS5 (vCut : Fin 5 → Fin 5 → Fin 5 → ℤ) (p : Pat5) : ℤ :=
  ∑ π : Equiv.Perm (Fin 5), rainS5One vCut (permPat5 π p)

def rainD4 (vCut : Fin 5 → Fin 5 → Fin 5 → ℤ) (p : Pat5) : ℤ :=
  ∑ π : Equiv.Perm (Fin 5), rainD4One vCut (permPat5 π p)

lemma rainS5_perm (vCut : Fin 5 → Fin 5 → Fin 5 → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    rainS5 vCut (permPat5 τ p) = rainS5 vCut p := by
  unfold rainS5; simp_rw [permPat5_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => rainS5One vCut (permPat5 π p))

lemma rainD4_perm (vCut : Fin 5 → Fin 5 → Fin 5 → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    rainD4 vCut (permPat5 τ p) = rainD4 vCut p := by
  unfold rainD4; simp_rw [permPat5_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => rainD4One vCut (permPat5 π p))

lemma rainS5One_recolor (vCut : Fin 5 → Fin 5 → Fin 5 → ℤ) (σ : Equiv.Perm (Fin 5))
    {q : Pat5} (hq : q.Valid 5) :
    rainS5One vCut (q.map (permFun σ)) = rainS5One vCut q := by
  rcases hq with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _⟩
  have hm : (q.map (permFun σ)).e0 < 5 ∧ (q.map (permFun σ)).e1 < 5 ∧ (q.map (permFun σ)).e4 < 5 ∧
            (q.map (permFun σ)).e2 < 5 ∧ (q.map (permFun σ)).e5 < 5 ∧ (q.map (permFun σ)).e7 < 5 ∧
            (q.map (permFun σ)).e3 < 5 ∧ (q.map (permFun σ)).e6 < 5 ∧ (q.map (permFun σ)).e8 < 5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Pat5.map, permFun, *]
  unfold rainS5One
  simp only [hm, h0, h1, h2, h3, h4, h5, h6, h7, h8, and_self, ↓reduceDIte]
  rw [← Equiv.sum_comp (Equiv.mulRight σ.symm)]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hmr_fin : ∀ (a : ℕ) (ha : a < 5) (h' : permFun σ a < 5),
      ((Equiv.mulRight σ.symm) φ) ⟨permFun σ a, h'⟩ = φ ⟨a, ha⟩ := by
    intro a ha h'
    have hf : (⟨permFun σ a, h'⟩ : Fin 5) = σ ⟨a, ha⟩ := by apply Fin.ext; simp [permFun, ha]
    change φ (σ.symm ⟨permFun σ a, h'⟩) = φ ⟨a, ha⟩
    rw [hf, Equiv.symm_apply_apply]
  simp only [Pat5.map, hmr_fin q.e0 h0, hmr_fin q.e1 h1, hmr_fin q.e2 h2, hmr_fin q.e3 h3,
    hmr_fin q.e4 h4, hmr_fin q.e5 h5, hmr_fin q.e6 h6, hmr_fin q.e7 h7, hmr_fin q.e8 h8]

lemma rainD4One_recolor (vCut : Fin 5 → Fin 5 → Fin 5 → ℤ) (σ : Equiv.Perm (Fin 5))
    {q : Pat5} (hq : q.Valid 5) :
    rainD4One vCut (q.map (permFun σ)) = rainD4One vCut q := by
  rcases hq with ⟨h0, h1, h2, _, h4, h5, _, h7, _, _⟩
  have hm : (q.map (permFun σ)).e0 < 5 ∧ (q.map (permFun σ)).e1 < 5 ∧ (q.map (permFun σ)).e4 < 5 ∧
            (q.map (permFun σ)).e2 < 5 ∧ (q.map (permFun σ)).e5 < 5 ∧ (q.map (permFun σ)).e7 < 5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Pat5.map, permFun, *]
  unfold rainD4One
  simp only [hm, h0, h1, h2, h4, h5, h7, and_self, ↓reduceDIte]
  rw [← Equiv.sum_comp (Equiv.mulRight σ.symm)]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hmr_fin : ∀ (a : ℕ) (ha : a < 5) (h' : permFun σ a < 5),
      ((Equiv.mulRight σ.symm) φ) ⟨permFun σ a, h'⟩ = φ ⟨a, ha⟩ := by
    intro a ha h'
    have hf : (⟨permFun σ a, h'⟩ : Fin 5) = σ ⟨a, ha⟩ := by apply Fin.ext; simp [permFun, ha]
    change φ (σ.symm ⟨permFun σ a, h'⟩) = φ ⟨a, ha⟩
    rw [hf, Equiv.symm_apply_apply]
  simp only [Pat5.map, hmr_fin q.e0 h0, hmr_fin q.e1 h1, hmr_fin q.e2 h2,
    hmr_fin q.e4 h4, hmr_fin q.e5 h5, hmr_fin q.e7 h7]

lemma rainS5_recolor (vCut : Fin 5 → Fin 5 → Fin 5 → ℤ) (σ : Equiv.Perm (Fin 5))
    {p : Pat5} (hp : p.Valid 5) :
    rainS5 vCut (p.map (permFun σ)) = rainS5 vCut p := by
  unfold rainS5
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [permPat5_map, rainS5One_recolor vCut σ (permPat5_valid π hp)]

lemma rainD4_recolor (vCut : Fin 5 → Fin 5 → Fin 5 → ℤ) (σ : Equiv.Perm (Fin 5))
    {p : Pat5} (hp : p.Valid 5) :
    rainD4 vCut (p.map (permFun σ)) = rainD4 vCut p := by
  unfold rainD4
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [permPat5_map, rainD4One_recolor vCut σ (permPat5_valid π hp)]

/-- **Exact Finite-Graph `rain`-PSD Sum-of-Squares Inequality** (Pure `sq_nonneg`, Zero Limits!). -/
theorem sum_rain_psd_nonneg {n t : ℕ} (c : BalancedColoring n 5 t) (hn5 : 5 ≤ n)
    (vCut : Fin 5 → Fin 5 → Fin 5 → ℤ) :
    0 ≤ ∑ u ∈ U5 n, ((n - 4 : ℤ) * rainS5 vCut (extractPat5 c u) +
                     rainD4 vCut (extractPat5 c u)) := by
  -- First prove the single-permutation inequality (π = 1) directly from `sq_nonneg`!
  have hsingle : 0 ≤ ∑ u ∈ U5 n, ((n - 4 : ℤ) * rainS5One vCut (extractPat5 c u) +
                                  rainD4One vCut (extractPat5 c u)) := by
    let U3 := (Finset.univ : Finset (Fin 3 → Fin n)).filter (fun w => Function.Injective w)
    let rem3 (w : Fin 3 → Fin n) : Finset (Fin n) :=
      Finset.univ.filter (fun x => x ≠ w 0 ∧ x ≠ w 1 ∧ x ≠ w 2)
    let combine3 (w : Fin 3 → Fin n) (x y : Fin n) : Fin 5 → Fin n := fun i =>
      match i with | 0 => w 0 | 1 => w 1 | 2 => w 2 | 3 => x | 4 => y
    have hsplit : ∑ u ∈ U5 n, ((n - 4 : ℤ) * rainS5One vCut (extractPat5 c u) +
                               rainD4One vCut (extractPat5 c u)) =
        ∑ w ∈ U3, ∑ x ∈ rem3 w, ∑ y ∈ (rem3 w).erase x,
          ((n - 4 : ℤ) * rainS5One vCut (extractPat5 c (combine3 w x y)) +
           rainD4One vCut (extractPat5 c (combine3 w x y))) := by
      have hsig : ∀ w : Fin 3 → Fin n,
          ∑ x ∈ rem3 w, ∑ y ∈ (rem3 w).erase x,
            ((n - 4 : ℤ) * rainS5One vCut (extractPat5 c (combine3 w x y)) +
             rainD4One vCut (extractPat5 c (combine3 w x y))) =
          ∑ xy ∈ (rem3 w).offDiag,
            ((n - 4 : ℤ) * rainS5One vCut (extractPat5 c (combine3 w xy.1 xy.2)) +
             rainD4One vCut (extractPat5 c (combine3 w xy.1 xy.2))) := by
        intro w
        rw [Finset.sum_sigma' (rem3 w) (fun x => (rem3 w).erase x) (fun x y =>
          (n - 4 : ℤ) * rainS5One vCut (extractPat5 c (combine3 w x y)) +
          rainD4One vCut (extractPat5 c (combine3 w x y)))]
        refine Finset.sum_nbij (fun p => (p.1, p.2)) ?_ ?_ ?_ ?_
        · intro ⟨x, y⟩ hp
          rw [Finset.mem_sigma, Finset.mem_erase] at hp
          exact Finset.mem_offDiag.mpr ⟨hp.1, hp.2.2, hp.2.1.symm⟩
        · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
        · intro ⟨x, y⟩ hxy
          rw [Finset.mem_coe, Finset.mem_offDiag] at hxy
          exact ⟨⟨x, y⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨hxy.1, Finset.mem_erase.mpr ⟨hxy.2.2.symm, hxy.2.1⟩⟩), rfl⟩
        · intro _ _; rfl
      simp_rw [hsig]
      conv_rhs =>
        rw [Finset.sum_sigma' U3 (fun w => (rem3 w).offDiag) (fun w xy =>
          (n - 4 : ℤ) * rainS5One vCut (extractPat5 c (combine3 w xy.1 xy.2)) +
          rainD4One vCut (extractPat5 c (combine3 w xy.1 xy.2)))]
      refine Finset.sum_nbij (fun u => ⟨fun i : Fin 3 => u ⟨i.val, by omega⟩, (u 3, u 4)⟩) ?_ ?_ ?_ ?_
      · intro u hu
        rw [U5, mem_filter] at hu
        rw [Finset.mem_sigma]
        refine ⟨mem_filter.mpr ⟨mem_univ _, fun i j h => Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) (hu.2 h))⟩,
                Finset.mem_offDiag.mpr ⟨?_, ?_, hu.2.ne (Fin.ne_of_val_ne (by simp))⟩⟩
        · exact mem_filter.mpr ⟨mem_univ _,
            hu.2.ne (Fin.ne_of_val_ne (by simp)),
            hu.2.ne (Fin.ne_of_val_ne (by simp)),
            hu.2.ne (Fin.ne_of_val_ne (by simp))⟩
        · exact mem_filter.mpr ⟨mem_univ _,
            hu.2.ne (Fin.ne_of_val_ne (by simp)),
            hu.2.ne (Fin.ne_of_val_ne (by simp)),
            hu.2.ne (Fin.ne_of_val_ne (by simp))⟩
      · intro u1 _ u2 _ h
        have h1 : (fun i : Fin 3 => u1 ⟨i.val, by omega⟩) = (fun i : Fin 3 => u2 ⟨i.val, by omega⟩) :=
          congrArg Sigma.fst h
        have h2 : (u1 3, u1 4) = (u2 3, u2 4) := by have := congrArg Sigma.snd h; simpa using this
        funext i; fin_cases i
        · exact congrFun h1 0
        · exact congrFun h1 1
        · exact congrFun h1 2
        · exact (Prod.mk.inj h2).1
        · exact (Prod.mk.inj h2).2
      · intro ⟨w, ⟨x, y⟩⟩ hmem
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_offDiag] at hmem
        rcases mem_filter.mp hmem.1 with ⟨_, hw⟩
        rcases mem_filter.mp hmem.2.1 with ⟨_, hx0, hx1, hx2⟩
        rcases mem_filter.mp hmem.2.2.1 with ⟨_, hy0, hy1, hy2⟩
        have hxy : x ≠ y := hmem.2.2.2
        have hcomb3_inj : Function.Injective (combine3 w x y) := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp only [combine3] at hij
          all_goals
            first | rfl | exact (hx0 hij).elim | exact (hx1 hij).elim | exact (hx2 hij).elim |
                    exact (hy0 hij).elim | exact (hy1 hij).elim | exact (hy2 hij).elim |
                    exact (hx0 hij.symm).elim | exact (hx1 hij.symm).elim | exact (hx2 hij.symm).elim |
                    exact (hy0 hij.symm).elim | exact (hy1 hij.symm).elim | exact (hy2 hij.symm).elim |
                    exact (hxy hij).elim | exact (hxy hij.symm).elim |
                    (have h' := hw hij; simp at h')
        refine ⟨combine3 w x y, Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hcomb3_inj⟩), ?_⟩
        refine Sigma.ext ?_ (heq_of_eq rfl)
        funext i; fin_cases i <;> rfl
      · intro u _
        have hcomb : combine3 (fun i : Fin 3 => u ⟨i.val, by omega⟩) (u 3) (u 4) = u := by
          funext i; fin_cases i <;> rfl
        rw [hcomb]
    rw [hsplit]
    refine Finset.sum_nonneg fun w hw => ?_
    rcases mem_filter.mp hw with ⟨_, hw_inj⟩
    have hrem3_card : (rem3 w).card = n - 3 := by
      have hset : rem3 w = Finset.univ \ ({w 0, w 1, w 2} : Finset (Fin n)) := by
        ext v; simp [rem3, not_or]
      have h3_card : ({w 0, w 1, w 2} : Finset (Fin n)).card = 3 := by
        simp [hw_inj.ne (show (0 : Fin 3) ≠ 1 by decide),
              hw_inj.ne (show (0 : Fin 3) ≠ 2 by decide),
              hw_inj.ne (show (1 : Fin 3) ≠ 2 by decide)]
      rw [hset]
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({w 0, w 1, w 2} : Finset (Fin n)))
      rw [Finset.card_univ, Fintype.card_fin, h3_card] at this
      omega
    -- Rewrite integrand as sum over φ : Equiv.Perm (Fin 5) matching (c01, c02, c12) ↦ (0, 1, 2)
    let f (φ : Equiv.Perm (Fin 5)) (x : Fin n) : ℤ :=
      vCut (φ (c.color (w 0) x)) (φ (c.color (w 1) x)) (φ (c.color (w 2) x))
    have hrew : ∀ x ∈ rem3 w, ∀ y ∈ (rem3 w).erase x,
        (n - 4 : ℤ) * rainS5One vCut (extractPat5 c (combine3 w x y)) +
        rainD4One vCut (extractPat5 c (combine3 w x y)) =
        ∑ φ : Equiv.Perm (Fin 5),
          if φ (c.color (w 0) (w 1)) = 0 ∧ φ (c.color (w 0) (w 2)) = 1 ∧ φ (c.color (w 1) (w 2)) = 2 then
            (n - 4 : ℤ) * (f φ x * f φ y) + (f φ x) ^ 2
          else 0 := by
      intro x _ y _
      unfold rainS5One rainD4One extractPat5
      simp only [combine3, Fin.is_lt, and_self, ↓reduceDIte, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun φ _ => ?_
      split_ifs <;> simp [f]
    have hsum_eq : ∑ x ∈ rem3 w, ∑ y ∈ (rem3 w).erase x,
        ((n - 4 : ℤ) * rainS5One vCut (extractPat5 c (combine3 w x y)) +
         rainD4One vCut (extractPat5 c (combine3 w x y))) =
        ∑ φ : Equiv.Perm (Fin 5),
          if φ (c.color (w 0) (w 1)) = 0 ∧ φ (c.color (w 0) (w 2)) = 1 ∧ φ (c.color (w 1) (w 2)) = 2 then
            (n - 4 : ℤ) * (∑ x ∈ rem3 w, f φ x) ^ 2
          else 0 := by
      calc ∑ x ∈ rem3 w, ∑ y ∈ (rem3 w).erase x,
              ((n - 4 : ℤ) * rainS5One vCut (extractPat5 c (combine3 w x y)) +
               rainD4One vCut (extractPat5 c (combine3 w x y)))
          = ∑ x ∈ rem3 w, ∑ y ∈ (rem3 w).erase x,
              ∑ φ : Equiv.Perm (Fin 5),
                if φ (c.color (w 0) (w 1)) = 0 ∧ φ (c.color (w 0) (w 2)) = 1 ∧ φ (c.color (w 1) (w 2)) = 2 then
                  (n - 4 : ℤ) * (f φ x * f φ y) + (f φ x) ^ 2
                else 0 := by
            refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hrew x hx y hy
        _ = ∑ φ : Equiv.Perm (Fin 5), ∑ x ∈ rem3 w, ∑ y ∈ (rem3 w).erase x,
              if φ (c.color (w 0) (w 1)) = 0 ∧ φ (c.color (w 0) (w 2)) = 1 ∧ φ (c.color (w 1) (w 2)) = 2 then
                (n - 4 : ℤ) * (f φ x * f φ y) + (f φ x) ^ 2
              else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun φ _ => ?_
            split_ifs with hφ
            · have hsq : (∑ x ∈ rem3 w, f φ x) ^ 2 =
                  ∑ x ∈ rem3 w, ∑ y ∈ (rem3 w).erase x, f φ x * f φ y +
                  ∑ x ∈ rem3 w, (f φ x) ^ 2 := by
                rw [sq, Finset.sum_mul_sum]
                have h1 : ∀ x ∈ rem3 w, ∑ y ∈ rem3 w, f φ x * f φ y =
                    (∑ y ∈ (rem3 w).erase x, f φ x * f φ y) + (f φ x) ^ 2 := by
                  intro x hx
                  rw [← Finset.add_sum_erase _ _ hx, sq, add_comm]
                rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
              rw [hsq, mul_add]
              have hdiag : ∑ x ∈ rem3 w, ∑ _y ∈ (rem3 w).erase x, (f φ x) ^ 2 =
                  (n - 4 : ℤ) * ∑ x ∈ rem3 w, (f φ x) ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [Finset.sum_const, Finset.card_erase_of_mem hx, hrem3_card, nsmul_eq_mul]
                have : ((n - 3 - 1 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
                rw [this]
              rw [← hdiag]
              simp only [Finset.mul_sum, Finset.sum_add_distrib]
            · simp
    rw [hsum_eq]
    refine Finset.sum_nonneg fun φ _ => ?_
    split_ifs
    · exact mul_nonneg (by omega) (sq_nonneg _)
    · exact le_refl 0
  -- Sum over all π ∈ S₅ using `sum_U5_comp`!
  calc (0 : ℤ) ≤ ∑ _π : Equiv.Perm (Fin 5), (0 : ℤ) := by simp
    _ ≤ ∑ π : Equiv.Perm (Fin 5), ∑ u ∈ U5 n,
          ((n - 4 : ℤ) * rainS5One vCut (extractPat5 c (u ∘ π)) +
           rainD4One vCut (extractPat5 c (u ∘ π))) := by
        refine Finset.sum_le_sum fun π _ => ?_
        rw [sum_U5_comp π (fun u =>
          (n - 4 : ℤ) * rainS5One vCut (extractPat5 c u) +
          rainD4One vCut (extractPat5 c u))]
        exact hsingle
    _ = ∑ u ∈ U5 n, ((n - 4 : ℤ) * rainS5 vCut (extractPat5 c u) +
                     rainD4 vCut (extractPat5 c u)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => by
          simp only [rainS5, rainD4, Finset.mul_sum, Finset.sum_add_distrib, extractPat5_comp]

/-! #### Fast Computable `rain` Evaluator (Direct 2-Extension Formula, Proved Exact!) -/

/-- Exact list of the 2 bijections `Fin 5 → Fin 5` mapping distinct `(c0, c1, c2)` to `(0, 1, 2)`. -/
def twoRainExts (c0 c1 c2 : Fin 5) : List (Fin 5 → Fin 5) :=
  if c0 == c1 || c0 == c2 || c1 == c2 then []
  else
    let rem := ([0, 1, 2, 3, 4] : List (Fin 5)).filter (fun c => c != c0 && c != c1 && c != c2)
    match rem with
    | [r3, r4] =>
        let f1 (c : Fin 5) : Fin 5 :=
          if c == c0 then 0 else if c == c1 then 1 else if c == c2 then 2 else if c == r3 then 3 else 4
        let f2 (c : Fin 5) : Fin 5 :=
          if c == c0 then 0 else if c == c1 then 1 else if c == c2 then 2 else if c == r4 then 3 else 4
        [f1, f2]
    | _ => []

/-- Direct kernel equivalence: summing over all `φ : Equiv.Perm (Fin 5)` matching `(c0, c1, c2) ↦ (0, 1, 2)`
equals summing over the 2 functions in `twoRainExts c0 c1 c2` (via `allPerms5Exact`, zero `Fintype Perm` reduction)! -/
private lemma sum_perm_rain_eq_twoExts (c0 c1 c2 : Fin 5) (g : (Fin 5 → Fin 5) → ℤ) :
    (∑ φ : Equiv.Perm (Fin 5), if φ c0 = 0 ∧ φ c1 = 1 ∧ φ c2 = 2 then g φ else 0) =
    (twoRainExts c0 c1 c2).foldl (fun acc f => acc + g f) 0 := by
  let evalT (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) (i : Fin 5) : Fin 5 :=
    match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2.1 | 4 => t.2.2.2.2
  have hrew : (∑ φ : Equiv.Perm (Fin 5), if φ c0 = 0 ∧ φ c1 = 1 ∧ φ c2 = 2 then g φ else 0) =
      (allPerms5Exact.map fun t =>
        if evalT t c0 = 0 ∧ evalT t c1 = 1 ∧ evalT t c2 = 2 then g (evalT t) else 0).sum := by
    rw [← sum_perm5_eq_list (fun t =>
      if evalT t c0 = 0 ∧ evalT t c1 = 1 ∧ evalT t c2 = 2 then g (evalT t) else 0)]
    refine Finset.sum_congr rfl fun φ _ => ?_
    have hev : evalT (φ 0, φ 1, φ 2, φ 3, φ 4) = φ := by funext i; fin_cases i <;> rfl
    rw [hev]
  rw [hrew, foldl_add_eq_sum_list, zero_add]
  have hlist : ∀ (c0 c1 c2 : Fin 5),
      (allPerms5Exact.filter (fun t => evalT t c0 == 0 && evalT t c1 == 1 && evalT t c2 == 2)).map
        (fun t => (evalT t 0, evalT t 1, evalT t 2, evalT t 3, evalT t 4)) =
      (twoRainExts c0 c1 c2).map (fun f => (f 0, f 1, f 2, f 3, f 4)) := by
    decide +kernel
  have hfilt : ∀ (l : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)),
      (l.map fun t => if evalT t c0 = 0 ∧ evalT t c1 = 1 ∧ evalT t c2 = 2 then g (evalT t) else 0).sum =
      ((l.filter (fun t => evalT t c0 == 0 && evalT t c1 == 1 && evalT t c2 == 2)).map (fun t => g (evalT t))).sum := by
    intro l; induction l with
    | nil => simp
    | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases hc : evalT t c0 = 0 ∧ evalT t c1 = 1 ∧ evalT t c2 = 2
        · simp [hc, ih]
        · have hbf : (evalT t c0 == 0 && evalT t c1 == 1 && evalT t c2 == 2) = false := by
            cases h : (evalT t c0 == 0 && evalT t c1 == 1 && evalT t c2 == 2)
            · rfl
            · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact (hc ⟨h.1.1, h.1.2, h.2⟩).elim
          simp [hc, hbf, ih]
  rw [hfilt]
  let liftG (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : ℤ := g (evalT t)
  have h1 : ((allPerms5Exact.filter (fun t => evalT t c0 == 0 && evalT t c1 == 1 && evalT t c2 == 2)).map
      (fun t => g (evalT t))) =
      ((allPerms5Exact.filter (fun t => evalT t c0 == 0 && evalT t c1 == 1 && evalT t c2 == 2)).map
        (fun t => (evalT t 0, evalT t 1, evalT t 2, evalT t 3, evalT t 4))).map liftG := by
    rw [List.map_map]; congr 1
  have h2 : ((twoRainExts c0 c1 c2).map g) =
      ((twoRainExts c0 c1 c2).map (fun f => (f 0, f 1, f 2, f 3, f 4))).map liftG := by
    rw [List.map_map]; apply List.map_congr_left
    intro f _; simp only [Function.comp_apply, liftG]
    congr 1; funext i; fin_cases i <;> rfl
  rw [h1, hlist c0 c1 c2, ← h2]

/-- All 60 ordered triples `(u0, u1, u2)` with the remaining 2 vertices `(x, y)` (`x < y`). -/
def triples60 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  let all5 : List (Fin 5) := [0, 1, 2, 3, 4]
  all5.flatMap fun u0 =>
    (all5.filter (· != u0)).flatMap fun u1 =>
      (all5.filter (fun v => v != u0 && v != u1)).map fun u2 =>
        match all5.filter (fun v => v != u0 && v != u1 && v != u2) with
        | [x, y] => (u0, u1, u2, x, y)
        | _ => (0, 1, 2, 3, 4)

/-- Fast computable `rainS5` & `rainD4` using `Array ℤ` of length 125 (`25*a + 5*b + c`)! -/
def vCutOfArray (arr : Array ℤ) (a b c : Fin 5) : ℤ :=
  arr[25 * a.val + 5 * b.val + c.val]!

def rainEvalFast (arr : Array ℤ) (p : Pat5) : ℤ × ℤ :=
  triples60.foldl (fun (s5, d4) (u0, u1, u2, x, y) =>
    let c01 := p.edge u0 u1; let c02 := p.edge u0 u2; let c12 := p.edge u1 u2
    if c01 == c02 || c01 == c12 || c02 == c12 then (s5, d4)
    else
      let rem := ([0, 1, 2, 3, 4] : List ℕ).filter (fun c => c != c01 && c != c02 && c != c12)
      match rem with
      | [r3, r4] =>
          let ex0 := p.edge u0 x; let ex1 := p.edge u1 x; let ex2 := p.edge u2 x
          let ey0 := p.edge u0 y; let ey1 := p.edge u1 y; let ey2 := p.edge u2 y
          let m1 (c : ℕ) : ℕ := if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r3 then 3 else 4
          let m2 (c : ℕ) : ℕ := if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r4 then 3 else 4
          let fx1 := arr[25 * m1 ex0 + 5 * m1 ex1 + m1 ex2]!
          let fy1 := arr[25 * m1 ey0 + 5 * m1 ey1 + m1 ey2]!
          let fx2 := arr[25 * m2 ex0 + 5 * m2 ex1 + m2 ex2]!
          let fy2 := arr[25 * m2 ey0 + 5 * m2 ey1 + m2 ey2]!
          (s5 + 2 * (fx1 * fy1 + fx2 * fy2), d4 + (fx1 * fx1 + fy1 * fy1 + fx2 * fx2 + fy2 * fy2))
      | _ => (s5, d4)) (0, 0)

def triples60Flat : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  triples60.flatMap fun (u0, u1, u2, x, y) => [(u0, u1, u2, x, y), (u0, u1, u2, y, x)]

private lemma triples60Flat_nodup : triples60Flat.Nodup := by decide +kernel

private lemma allPerms5Exact_sub_triples60Flat :
    allPerms5Exact.all (fun t => triples60Flat.contains t) = true := by decide +kernel

private lemma triples60_nodup :
    ∀ t ∈ triples60, [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2].Nodup := by decide +kernel

private lemma nodup_swap34 {a b c d e : Fin 5} (h : [a, b, c, d, e].Nodup) :
    [a, b, c, e, d].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at h ⊢
  exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.2, h.1.2.2.1⟩,
         ⟨h.2.1.1, h.2.1.2.2, h.2.1.2.1⟩,
         ⟨h.2.2.1.2, h.2.2.1.1⟩,
         Ne.symm h.2.2.2⟩

/-- Exact equivalence between mathematical `rainS5`/`rainD4` and fast computable `rainEvalFast`! -/
lemma rain_eq_fast (arr : Array ℤ) {p : Pat5} (hp : p.Valid 5) :
    (rainS5 (vCutOfArray arr) p, rainD4 (vCutOfArray arr) p) = rainEvalFast arr p := by
  -- Express sum over S₅ as sum over triples60 of the two swaps (x, y) and (y, x)!
  have hS5_L : ∀ (F : (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) → ℤ),
      (∑ π : Equiv.Perm (Fin 5), F (π 0, π 1, π 2, π 3, π 4)) = (triples60Flat.map F).sum := by
    intro F
    rw [← List.sum_toFinset _ triples60Flat_nodup]
    refine Finset.sum_nbij (fun π : Equiv.Perm (Fin 5) => (π 0, π 1, π 2, π 3, π 4)) ?_ ?_ ?_ ?_
    · intro π _
      have hall := List.all_eq_true.mp allPerms5Exact_sub_triples60Flat (π 0, π 1, π 2, π 3, π 4)
        ((allPerms5Exact_mem_iff (π 0, π 1, π 2, π 3, π 4)).mpr (perm5_nodup π))
      exact List.mem_toFinset.mpr (List.contains_iff_mem.mp hall)
    · intro π₁ _ π₂ _ h
      apply Equiv.ext; intro i; fin_cases i
      · exact (Prod.mk.inj h).1
      · exact (Prod.mk.inj (Prod.mk.inj h).2).1
      · exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
      · exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).1
      · exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).2
    · intro t ht
      have hmem := List.mem_toFinset.mp (Finset.mem_coe.mp ht)
      have hndL : [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2].Nodup := by
        rcases List.mem_flatMap.mp hmem with ⟨t0, ht0, hx0⟩
        have hnd0 := triples60_nodup t0 ht0
        rcases t0 with ⟨u0, u1, u2, x, y⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx0
        rcases hx0 with rfl | rfl
        · exact hnd0
        · exact nodup_swap34 hnd0
      exact ⟨vpToPerm t hndL, Finset.mem_coe.mpr (mem_univ _), rfl⟩
    · intro _ _; rfl
  -- Helper matching one triple `(u0, u1, u2, x, y)` against `rainEvalFast`'s inner term
  have htriple : ∀ (u0 u1 u2 x y : Fin 5) (ht : (u0, u1, u2, x, y) ∈ triples60),
      let hnd1 := triples60_nodup (u0, u1, u2, x, y) ht
      let hnd2 := nodup_swap34 hnd1
      let π1 := vpToPerm (u0, u1, u2, x, y) hnd1
      let π2 := vpToPerm (u0, u1, u2, y, x) hnd2
      let c01 := p.edge u0 u1; let c02 := p.edge u0 u2; let c12 := p.edge u1 u2
      let step :=
        if c01 == c02 || c01 == c12 || c02 == c12 then ((0 : ℤ), (0 : ℤ))
        else
          let rem := ([0, 1, 2, 3, 4] : List ℕ).filter (fun c => c != c01 && c != c02 && c != c12)
          match rem with
          | [r3, r4] =>
              let ex0 := p.edge u0 x; let ex1 := p.edge u1 x; let ex2 := p.edge u2 x
              let ey0 := p.edge u0 y; let ey1 := p.edge u1 y; let ey2 := p.edge u2 y
              let m1 (c : ℕ) : ℕ := if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r3 then 3 else 4
              let m2 (c : ℕ) : ℕ := if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r4 then 3 else 4
              let fx1 := arr[25 * m1 ex0 + 5 * m1 ex1 + m1 ex2]!
              let fy1 := arr[25 * m1 ey0 + 5 * m1 ey1 + m1 ey2]!
              let fx2 := arr[25 * m2 ex0 + 5 * m2 ex1 + m2 ex2]!
              let fy2 := arr[25 * m2 ey0 + 5 * m2 ey1 + m2 ey2]!
              (2 * (fx1 * fy1 + fx2 * fy2), fx1 * fx1 + fy1 * fy1 + fx2 * fx2 + fy2 * fy2)
          | _ => (0, 0)
      rainS5One (vCutOfArray arr) (permPat5 π1 p) + rainS5One (vCutOfArray arr) (permPat5 π2 p) = step.1 ∧
      rainD4One (vCutOfArray arr) (permPat5 π1 p) + rainD4One (vCutOfArray arr) (permPat5 π2 p) = step.2 := by
    intro u0 u1 u2 x y ht
    let hnd1 := triples60_nodup (u0, u1, u2, x, y) ht
    let hnd2 := nodup_swap34 hnd1
    let π1 := vpToPerm (u0, u1, u2, x, y) hnd1
    let π2 := vpToPerm (u0, u1, u2, y, x) hnd2
    have hval1 := permPat5_valid π1 hp
    have h01 : p.edge u0 u1 < 5 := by simpa [permPat5, π1, vpToPerm_0, vpToPerm_1] using hval1.1
    have h02 : p.edge u0 u2 < 5 := by simpa [permPat5, π1, vpToPerm_0, vpToPerm_2] using hval1.2.1
    have h12 : p.edge u1 u2 < 5 := by simpa [permPat5, π1, vpToPerm_1, vpToPerm_2] using hval1.2.2.2.2.1
    have h0x : p.edge u0 x < 5 := by simpa [permPat5, π1, vpToPerm_0, vpToPerm_3] using hval1.2.2.1
    have h1x : p.edge u1 x < 5 := by simpa [permPat5, π1, vpToPerm_1, vpToPerm_3] using hval1.2.2.2.2.2.1
    have h2x : p.edge u2 x < 5 := by simpa [permPat5, π1, vpToPerm_2, vpToPerm_3] using hval1.2.2.2.2.2.2.2.1
    have h0y : p.edge u0 y < 5 := by simpa [permPat5, π1, vpToPerm_0, vpToPerm_4] using hval1.2.2.2.1
    have h1y : p.edge u1 y < 5 := by simpa [permPat5, π1, vpToPerm_1, vpToPerm_4] using hval1.2.2.2.2.2.2.1
    have h2y : p.edge u2 y < 5 := by simpa [permPat5, π1, vpToPerm_2, vpToPerm_4] using hval1.2.2.2.2.2.2.2.2.1
    let f01 : Fin 5 := ⟨p.edge u0 u1, h01⟩
    let f02 : Fin 5 := ⟨p.edge u0 u2, h02⟩
    let f12 : Fin 5 := ⟨p.edge u1 u2, h12⟩
    let fx0 : Fin 5 := ⟨p.edge u0 x, h0x⟩
    let fx1 : Fin 5 := ⟨p.edge u1 x, h1x⟩
    let fx2 : Fin 5 := ⟨p.edge u2 x, h2x⟩
    let fy0 : Fin 5 := ⟨p.edge u0 y, h0y⟩
    let fy1 : Fin 5 := ⟨p.edge u1 y, h1y⟩
    let fy2 : Fin 5 := ⟨p.edge u2 y, h2y⟩
    -- Unfold rainS5One / rainD4One and rewrite via sum_perm_rain_eq_twoExts!
    have hs1 : rainS5One (vCutOfArray arr) (permPat5 π1 p) =
        (twoRainExts f01 f02 f12).foldl (fun acc f =>
          acc + vCutOfArray arr (f fx0) (f fx1) (f fx2) * vCutOfArray arr (f fy0) (f fy1) (f fy2)) 0 := by
      unfold rainS5One
      simp only [permPat5, π1, vpToPerm_0, vpToPerm_1, vpToPerm_2, vpToPerm_3, vpToPerm_4,
        h01, h02, h12, h0x, h1x, h2x, h0y, h1y, h2y, and_self, ↓reduceDIte]
      exact sum_perm_rain_eq_twoExts f01 f02 f12 (fun f =>
        vCutOfArray arr (f fx0) (f fx1) (f fx2) * vCutOfArray arr (f fy0) (f fy1) (f fy2))
    have hs2 : rainS5One (vCutOfArray arr) (permPat5 π2 p) =
        (twoRainExts f01 f02 f12).foldl (fun acc f =>
          acc + vCutOfArray arr (f fy0) (f fy1) (f fy2) * vCutOfArray arr (f fx0) (f fx1) (f fx2)) 0 := by
      unfold rainS5One
      simp only [permPat5, π2, vpToPerm_0, vpToPerm_1, vpToPerm_2, vpToPerm_3, vpToPerm_4,
        h01, h02, h12, h0x, h1x, h2x, h0y, h1y, h2y, and_self, ↓reduceDIte]
      exact sum_perm_rain_eq_twoExts f01 f02 f12 (fun f =>
        vCutOfArray arr (f fy0) (f fy1) (f fy2) * vCutOfArray arr (f fx0) (f fx1) (f fx2))
    have hd1 : rainD4One (vCutOfArray arr) (permPat5 π1 p) =
        (twoRainExts f01 f02 f12).foldl (fun acc f =>
          acc + (vCutOfArray arr (f fx0) (f fx1) (f fx2)) ^ 2) 0 := by
      unfold rainD4One
      simp only [permPat5, π1, vpToPerm_0, vpToPerm_1, vpToPerm_2, vpToPerm_3, vpToPerm_4,
        h01, h02, h12, h0x, h1x, h2x, and_self, ↓reduceDIte]
      exact sum_perm_rain_eq_twoExts f01 f02 f12 (fun f => (vCutOfArray arr (f fx0) (f fx1) (f fx2)) ^ 2)
    have hd2 : rainD4One (vCutOfArray arr) (permPat5 π2 p) =
        (twoRainExts f01 f02 f12).foldl (fun acc f =>
          acc + (vCutOfArray arr (f fy0) (f fy1) (f fy2)) ^ 2) 0 := by
      unfold rainD4One
      simp only [permPat5, π2, vpToPerm_0, vpToPerm_1, vpToPerm_2, vpToPerm_3, vpToPerm_4,
        h01, h02, h12, h0y, h1y, h2y, and_self, ↓reduceDIte]
      exact sum_perm_rain_eq_twoExts f01 f02 f12 (fun f => (vCutOfArray arr (f fy0) (f fy1) (f fy2)) ^ 2)
    dsimp only
    rw [hs1, hs2, hd1, hd2]
    -- Now check by case split on the 125 triples `(f01, f02, f12)` in `Fin 5`!
    -- Specifically prove the exact identity between `twoRainExts f01 f02 f12` and the Nat `rem` list!
    have hrem_eq : ∀ (a b c : Fin 5),
        ([0, 1, 2, 3, 4] : List ℕ).filter (fun z => z != a.val && z != b.val && z != c.val) =
        (([0, 1, 2, 3, 4] : List (Fin 5)).filter (fun z => z != a && z != b && z != c)).map Fin.val := by
      decide +kernel
    have hrem_len : ∀ (a b c : Fin 5), (a == b || a == c || b == c) = false →
        ∃ r3 r4 : Fin 5,
          ([0, 1, 2, 3, 4] : List (Fin 5)).filter (fun z => z != a && z != b && z != c) = [r3, r4] := by
      decide +kernel
    change _ ∧ _
    by_cases hbad : (f01 == f02 || f01 == f12 || f02 == f12) = true
    · have hbadN : (p.edge u0 u1 == p.edge u0 u2 || p.edge u0 u1 == p.edge u1 u2 || p.edge u0 u2 == p.edge u1 u2) = true := by
        simpa [f01, f02, f12] using hbad
      simp [twoRainExts, hbad, hbadN]
    · have hok : (f01 == f02 || f01 == f12 || f02 == f12) = false := by cases h : (f01 == f02 || f01 == f12 || f02 == f12) <;> simp_all
      have hokN : (p.edge u0 u1 == p.edge u0 u2 || p.edge u0 u1 == p.edge u1 u2 || p.edge u0 u2 == p.edge u1 u2) = false := by
        simpa [f01, f02, f12] using hok
      rcases hrem_len f01 f02 f12 hok with ⟨r3, r4, hremF⟩
      have hremN : ([0, 1, 2, 3, 4] : List ℕ).filter
          (fun c => c != p.edge u0 u1 && c != p.edge u0 u2 && c != p.edge u1 u2) = [r3.val, r4.val] := by
        have := hrem_eq f01 f02 f12
        rw [hremF] at this; simpa [f01, f02, f12] using this
      simp only [twoRainExts, hok, hokN, hremF, hremN, Bool.false_eq_true, ↓reduceIte,
        List.foldl_cons, List.foldl_nil, zero_add, vCutOfArray]
      have hmap1 : ∀ z : Fin 5,
          (if z == f01 then (0 : Fin 5) else if z == f02 then 1 else if z == f12 then 2 else if z == r3 then 3 else 4).val =
          (if z.val == f01.val then 0 else if z.val == f02.val then 1 else if z.val == f12.val then 2 else if z.val == r3.val then 3 else 4) := by
        intro z; simp only [beq_iff_eq, Fin.ext_iff]; split_ifs <;> rfl
      have hmap2 : ∀ z : Fin 5,
          (if z == f01 then (0 : Fin 5) else if z == f02 then 1 else if z == f12 then 2 else if z == r4 then 3 else 4).val =
          (if z.val == f01.val then 0 else if z.val == f02.val then 1 else if z.val == f12.val then 2 else if z.val == r4.val then 3 else 4) := by
        intro z; simp only [beq_iff_eq, Fin.ext_iff]; split_ifs <;> rfl
      simp only [hmap1, hmap2]
      constructor <;> ring
  -- Now fold over triples60!
  have hL_sum : ∀ (f1 f2 : (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) → ℤ),
      ((triples60Flat.map f1).sum, (triples60Flat.map f2).sum) =
      triples60.foldl (fun (a, b) (u0, u1, u2, x, y) =>
        (a + (f1 (u0, u1, u2, x, y) + f1 (u0, u1, u2, y, x)),
         b + (f2 (u0, u1, u2, x, y) + f2 (u0, u1, u2, y, x)))) (0, 0) := by
    intro f1 f2
    have haux : ∀ (ts : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)) (a b : ℤ),
        ts.foldl (fun (a, b) (u0, u1, u2, x, y) =>
          (a + (f1 (u0, u1, u2, x, y) + f1 (u0, u1, u2, y, x)),
           b + (f2 (u0, u1, u2, x, y) + f2 (u0, u1, u2, y, x)))) (a, b) =
        (a + ((ts.flatMap fun (u0, u1, u2, x, y) => [(u0, u1, u2, x, y), (u0, u1, u2, y, x)]).map f1).sum,
         b + ((ts.flatMap fun (u0, u1, u2, x, y) => [(u0, u1, u2, x, y), (u0, u1, u2, y, x)]).map f2).sum) := by
      intro ts
      induction ts with
      | nil => intro a b; simp
      | cons t ts ih =>
          intro a b
          rcases t with ⟨u0, u1, u2, x, y⟩
          simp only [List.foldl_cons, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
            List.sum_append, List.sum_cons, List.sum_nil, add_zero]
          rw [ih]; congr 1 <;> ring
    simpa [triples60Flat] using (haux triples60 0 0).symm
  -- Rewrite rainS5 and rainD4 using hS5_L
  let FS (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : ℤ :=
    if h : [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2].Nodup then
      rainS5One (vCutOfArray arr) (permPat5 (vpToPerm t h) p)
    else 0
  let FD (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : ℤ :=
    if h : [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2].Nodup then
      rainD4One (vCutOfArray arr) (permPat5 (vpToPerm t h) p)
    else 0
  have hFS : rainS5 (vCutOfArray arr) p = (triples60Flat.map FS).sum := by
    rw [← hS5_L FS]
    unfold rainS5
    refine Finset.sum_congr rfl fun π _ => ?_
    have hnd := perm5_nodup π
    have hpeq : vpToPerm (π 0, π 1, π 2, π 3, π 4) hnd = π := by
      apply Equiv.ext; intro i; fin_cases i <;> rfl
    simp [FS, hpeq]
  have hFD : rainD4 (vCutOfArray arr) p = (triples60Flat.map FD).sum := by
    rw [← hS5_L FD]
    unfold rainD4
    refine Finset.sum_congr rfl fun π _ => ?_
    have hnd := perm5_nodup π
    have hpeq : vpToPerm (π 0, π 1, π 2, π 3, π 4) hnd = π := by
      apply Equiv.ext; intro i; fin_cases i <;> rfl
    simp [FD, hpeq]
  rw [hFS, hFD, hL_sum FS FD]
  unfold rainEvalFast
  have hfold_congr : ∀ (l : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)),
      (∀ t ∈ l, t ∈ triples60) →
      ∀ acc : ℤ × ℤ,
      l.foldl (fun (a, b) (u0, u1, u2, x, y) =>
        (a + (FS (u0, u1, u2, x, y) + FS (u0, u1, u2, y, x)),
         b + (FD (u0, u1, u2, x, y) + FD (u0, u1, u2, y, x)))) acc =
      l.foldl (fun (s5, d4) (u0, u1, u2, x, y) =>
        let c01 := p.edge u0 u1; let c02 := p.edge u0 u2; let c12 := p.edge u1 u2
        if c01 == c02 || c01 == c12 || c02 == c12 then (s5, d4)
        else
          let rem := ([0, 1, 2, 3, 4] : List ℕ).filter (fun c => c != c01 && c != c02 && c != c12)
          match rem with
          | [r3, r4] =>
              let ex0 := p.edge u0 x; let ex1 := p.edge u1 x; let ex2 := p.edge u2 x
              let ey0 := p.edge u0 y; let ey1 := p.edge u1 y; let ey2 := p.edge u2 y
              let m1 (c : ℕ) : ℕ := if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r3 then 3 else 4
              let m2 (c : ℕ) : ℕ := if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r4 then 3 else 4
              let fx1 := arr[25 * m1 ex0 + 5 * m1 ex1 + m1 ex2]!
              let fy1 := arr[25 * m1 ey0 + 5 * m1 ey1 + m1 ey2]!
              let fx2 := arr[25 * m2 ex0 + 5 * m2 ex1 + m2 ex2]!
              let fy2 := arr[25 * m2 ey0 + 5 * m2 ey1 + m2 ey2]!
              (s5 + 2 * (fx1 * fy1 + fx2 * fy2), d4 + (fx1 * fx1 + fy1 * fy1 + fx2 * fx2 + fy2 * fy2))
          | _ => (s5, d4)) acc := by
    intro l
    induction l with
    | nil => intro _ acc; rfl
    | cons t ts ih =>
        intro hsub acc
        have ht : t ∈ triples60 := hsub t List.mem_cons_self
        rcases t with ⟨u0, u1, u2, x, y⟩
        have hnd1 := triples60_nodup (u0, u1, u2, x, y) ht
        have hnd2 := nodup_swap34 hnd1
        rcases htriple u0 u1 u2 x y ht with ⟨hS, hD⟩
        simp only [List.foldl_cons]
        have hFS1 : FS (u0, u1, u2, x, y) = rainS5One (vCutOfArray arr) (permPat5 (vpToPerm (u0, u1, u2, x, y) hnd1) p) :=
          dif_pos hnd1
        have hFS2 : FS (u0, u1, u2, y, x) = rainS5One (vCutOfArray arr) (permPat5 (vpToPerm (u0, u1, u2, y, x) hnd2) p) :=
          dif_pos hnd2
        have hFD1 : FD (u0, u1, u2, x, y) = rainD4One (vCutOfArray arr) (permPat5 (vpToPerm (u0, u1, u2, x, y) hnd1) p) :=
          dif_pos hnd1
        have hFD2 : FD (u0, u1, u2, y, x) = rainD4One (vCutOfArray arr) (permPat5 (vpToPerm (u0, u1, u2, y, x) hnd2) p) :=
          dif_pos hnd2
        have hstep_eq :
            (acc.1 + (FS (u0, u1, u2, x, y) + FS (u0, u1, u2, y, x)),
             acc.2 + (FD (u0, u1, u2, x, y) + FD (u0, u1, u2, y, x))) =
            (let c01 := p.edge u0 u1; let c02 := p.edge u0 u2; let c12 := p.edge u1 u2
             if c01 == c02 || c01 == c12 || c02 == c12 then acc
             else
               let rem := ([0, 1, 2, 3, 4] : List ℕ).filter (fun c => c != c01 && c != c02 && c != c12)
               match rem with
               | [r3, r4] =>
                   let ex0 := p.edge u0 x; let ex1 := p.edge u1 x; let ex2 := p.edge u2 x
                   let ey0 := p.edge u0 y; let ey1 := p.edge u1 y; let ey2 := p.edge u2 y
                   let m1 (c : ℕ) : ℕ := if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r3 then 3 else 4
                   let m2 (c : ℕ) : ℕ := if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r4 then 3 else 4
                   let fx1 := arr[25 * m1 ex0 + 5 * m1 ex1 + m1 ex2]!
                   let fy1 := arr[25 * m1 ey0 + 5 * m1 ey1 + m1 ey2]!
                   let fx2 := arr[25 * m2 ex0 + 5 * m2 ex1 + m2 ex2]!
                   let fy2 := arr[25 * m2 ey0 + 5 * m2 ey1 + m2 ey2]!
                   (acc.1 + 2 * (fx1 * fy1 + fx2 * fy2), acc.2 + (fx1 * fx1 + fy1 * fy1 + fx2 * fx2 + fy2 * fy2))
               | _ => acc) := by
          rw [hFS1, hFS2, hFD1, hFD2, hS, hD]
          dsimp only
          by_cases hc : (p.edge u0 u1 == p.edge u0 u2 || p.edge u0 u1 == p.edge u1 u2 || p.edge u0 u2 == p.edge u1 u2) = true
          · simp only [hc, ↓reduceIte, add_zero]
          · have hcf : (p.edge u0 u1 == p.edge u0 u2 || p.edge u0 u1 == p.edge u1 u2 || p.edge u0 u2 == p.edge u1 u2) = false :=
              Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte]
            cases ([0, 1, 2, 3, 4] : List ℕ).filter (fun c => c != p.edge u0 u1 && c != p.edge u0 u2 && c != p.edge u1 u2) with
            | nil => exact Prod.ext (add_zero _) (add_zero _)
            | cons r3 rest =>
                cases rest with
                | nil => exact Prod.ext (add_zero _) (add_zero _)
                | cons r4 rest2 =>
                    cases rest2 with
                    | nil => rfl
                    | cons _ _ => exact Prod.ext (add_zero _) (add_zero _)
        rcases acc with ⟨a, b⟩
        rw [hstep_eq]
        exact ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) _
  exact hfold_congr triples60 (fun _ h => h) (0, 0)

/-! ### Section 5: Concrete Pattern Detectors & Master Bridge Theorems -/

/-- Pattern contains a rainbow `H` (for `k ≤ 5` vertices) iff some injective `f : Fin k → Fin 5`
assigns distinct edge colors to all edges of `H`. -/
def Pat5.HasRainbow {k : ℕ} (H : SimpleGraph (Fin k)) (p : Pat5) : Prop :=
  ∃ f : Fin k ↪ Fin 5, ∀ ⦃u₁ v₁ u₂ v₂ : Fin k⦄, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
    p.edge (f u₁) (f v₁) = p.edge (f u₂) (f v₂) → s(u₁, v₁) = s(u₂, v₂)

lemma Pat5.hasRainbow_perm {k : ℕ} {H : SimpleGraph (Fin k)} (π : Equiv.Perm (Fin 5)) {p : Pat5}
    (h : (permPat5 π p).HasRainbow H) : p.HasRainbow H := by
  rcases h with ⟨f, hf⟩
  refine ⟨f.trans π.toEmbedding, fun u₁ v₁ u₂ v₂ h1 h2 hcol => ?_⟩
  apply hf h1 h2
  rw [permPat5_edge π p (f.injective.ne (H.ne_of_adj h1)),
      permPat5_edge π p (f.injective.ne (H.ne_of_adj h2))]
  exact hcol

lemma Pat5.hasRainbow_recolor {k : ℕ} {H : SimpleGraph (Fin k)} {f : ℕ → ℕ}
    (_hf : Function.Injective f) {p : Pat5} (h : (p.map f).HasRainbow H) : p.HasRainbow H := by
  rcases h with ⟨g, hg⟩
  refine ⟨g, fun u₁ v₁ u₂ v₂ h1 h2 hcol => ?_⟩
  apply hg h1 h2
  rw [Pat5.edge_map f p (g.injective.ne (H.ne_of_adj h1)),
      Pat5.edge_map f p (g.injective.ne (H.ne_of_adj h2)), hcol]

lemma hasRainbow_of_extractPat5 {n m t k : ℕ} {c : BalancedColoring n m t}
    {H : SimpleGraph (Fin k)} {u : Fin 5 → Fin n} (hu : Function.Injective u)
    (h : (extractPat5 c u).HasRainbow H) : HasRainbow c H := by
  rcases h with ⟨f, hf⟩
  refine ⟨f.trans ⟨u, hu⟩, fun u₁ v₁ u₂ v₂ h1 h2 hcol => ?_⟩
  apply hf h1 h2
  rw [extractPat5_edge c u (f.injective.ne (H.ne_of_adj h1)),
      extractPat5_edge c u (f.injective.ne (H.ne_of_adj h2))]
  exact congrArg Fin.val hcol

/-- Fast boolean detectors for rainbow $K_4^-$, $C_5$, and House inside a `Pat5`. -/
def patHasK4MinusBool (p : Pat5) : Bool :=
  allVPerms5.any fun (v0, v1, v2, v3, _) =>
    let c01 := p.edge v0 v1; let c02 := p.edge v0 v2; let c03 := p.edge v0 v3
    let c12 := p.edge v1 v2; let c13 := p.edge v1 v3
    c01 != c02 && c01 != c03 && c01 != c12 && c01 != c13 &&
    c02 != c03 && c02 != c12 && c02 != c13 &&
    c03 != c12 && c03 != c13 && c12 != c13

def patHasC5Bool (p : Pat5) : Bool :=
  allVPerms5.any fun (v0, v1, v2, v3, v4) =>
    let c0 := p.edge v0 v1; let c1 := p.edge v1 v2; let c2 := p.edge v2 v3
    let c3 := p.edge v3 v4; let c4 := p.edge v4 v0
    c0 != c1 && c0 != c2 && c0 != c3 && c0 != c4 &&
    c1 != c2 && c1 != c3 && c1 != c4 &&
    c2 != c3 && c2 != c4 && c3 != c4

def patHasHouseBool (p : Pat5) : Bool :=
  allVPerms5.any fun (v0, v1, v2, v3, v4) =>
    let c0 := p.edge v0 v1; let c1 := p.edge v1 v2; let c2 := p.edge v2 v3
    let c3 := p.edge v3 v0; let c4 := p.edge v0 v4; let c5 := p.edge v1 v4
    c0 != c1 && c0 != c2 && c0 != c3 && c0 != c4 && c0 != c5 &&
    c1 != c2 && c1 != c3 && c1 != c4 && c1 != c5 &&
    c2 != c3 && c2 != c4 && c2 != c5 &&
    c3 != c4 && c3 != c5 && c4 != c5

lemma patHasK4Minus_of_bool {p : Pat5} (h : patHasK4MinusBool p = true) :
    p.HasRainbow graphK4Minus := by
  unfold patHasK4MinusBool at h
  rw [List.any_eq_true] at h
  rcases h with ⟨vp, hvp, hcond⟩
  have hnd := allVPerms5_nodup vp hvp
  rcases vp with ⟨v0, v1, v2, v3, v4⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  let fn : Fin 4 → Fin 5 := fun i => match i with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
  have hinj : Function.Injective fn := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [fn] at hij <;> first | rfl | tauto
  have hcls : ∀ a b : Fin 4, graphK4Minus.Adj a b →
      (s(a, b) = s(0, 1) ∧ p.edge (fn a) (fn b) = p.edge v0 v1) ∨
      (s(a, b) = s(0, 2) ∧ p.edge (fn a) (fn b) = p.edge v0 v2) ∨
      (s(a, b) = s(0, 3) ∧ p.edge (fn a) (fn b) = p.edge v0 v3) ∨
      (s(a, b) = s(1, 2) ∧ p.edge (fn a) (fn b) = p.edge v1 v2) ∨
      (s(a, b) = s(1, 3) ∧ p.edge (fn a) (fn b) = p.edge v1 v3) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [graphK4Minus, graphOfEdges, mkGraph, adjOfEdges] at hab
    all_goals simp [fn, Pat5.edge_symm, Sym2.eq_swap]
  refine ⟨⟨fn, hinj⟩, fun a b d e hab hde hcol => ?_⟩
  rcases hcls a b hab with ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ <;>
  rcases hcls d e hde with ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ <;>
    first | exact s1.trans s2.symm | (have heq := e1.symm.trans (hcol.trans e2); tauto)

lemma patHasC5_of_bool {p : Pat5} (h : patHasC5Bool p = true) :
    p.HasRainbow graphC5 := by
  unfold patHasC5Bool at h
  rw [List.any_eq_true] at h
  rcases h with ⟨vp, hvp, hcond⟩
  have hnd := allVPerms5_nodup vp hvp
  rcases vp with ⟨v0, v1, v2, v3, v4⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨c01, c02⟩, c03⟩, c04⟩, c12⟩, c13⟩, c14⟩, c23⟩, c24⟩, c34⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  rcases hnd with ⟨⟨n01, n02, n03, n04⟩, ⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩
  let fn : Fin 5 → Fin 5 := fun i => match i with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
  have hinj : Function.Injective fn := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp only [fn] at hij
    all_goals
      first
        | rfl
        | exact (n01 hij).elim | exact (n01 hij.symm).elim
        | exact (n02 hij).elim | exact (n02 hij.symm).elim
        | exact (n03 hij).elim | exact (n03 hij.symm).elim
        | exact (n04 hij).elim | exact (n04 hij.symm).elim
        | exact (n12 hij).elim | exact (n12 hij.symm).elim
        | exact (n13 hij).elim | exact (n13 hij.symm).elim
        | exact (n14 hij).elim | exact (n14 hij.symm).elim
        | exact (n23 hij).elim | exact (n23 hij.symm).elim
        | exact (n24 hij).elim | exact (n24 hij.symm).elim
        | exact (n34 hij).elim | exact (n34 hij.symm).elim
  have hcls : ∀ a b : Fin 5, graphC5.Adj a b →
      (s(a, b) = s(0, 1) ∧ p.edge (fn a) (fn b) = p.edge v0 v1) ∨
      (s(a, b) = s(1, 2) ∧ p.edge (fn a) (fn b) = p.edge v1 v2) ∨
      (s(a, b) = s(2, 3) ∧ p.edge (fn a) (fn b) = p.edge v2 v3) ∨
      (s(a, b) = s(3, 4) ∧ p.edge (fn a) (fn b) = p.edge v3 v4) ∨
      (s(a, b) = s(4, 0) ∧ p.edge (fn a) (fn b) = p.edge v4 v0) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [graphC5, graphOfEdges, mkGraph, adjOfEdges] at hab
    all_goals simp [fn, Pat5.edge_symm, Sym2.eq_swap]
  refine ⟨⟨fn, hinj⟩, fun a b d e hab hde hcol => ?_⟩
  rcases hcls a b hab with ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ <;>
  rcases hcls d e hde with ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩
  all_goals
    first
      | exact s1.trans s2.symm
      | (have heq := e1.symm.trans (hcol.trans e2)
         first
           | exact (c01 heq).elim | exact (c01 heq.symm).elim
           | exact (c02 heq).elim | exact (c02 heq.symm).elim
           | exact (c03 heq).elim | exact (c03 heq.symm).elim
           | exact (c04 heq).elim | exact (c04 heq.symm).elim
           | exact (c12 heq).elim | exact (c12 heq.symm).elim
           | exact (c13 heq).elim | exact (c13 heq.symm).elim
           | exact (c14 heq).elim | exact (c14 heq.symm).elim
           | exact (c23 heq).elim | exact (c23 heq.symm).elim
           | exact (c24 heq).elim | exact (c24 heq.symm).elim
           | exact (c34 heq).elim | exact (c34 heq.symm).elim)

lemma patHasHouse_of_bool {p : Pat5} (h : patHasHouseBool p = true) :
    p.HasRainbow graphHouse := by
  unfold patHasHouseBool at h
  rw [List.any_eq_true] at h
  rcases h with ⟨vp, hvp, hcond⟩
  have hnd := allVPerms5_nodup vp hvp
  rcases vp with ⟨v0, v1, v2, v3, v4⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c01, c02⟩, c03⟩, c04⟩, c05⟩, c12⟩, c13⟩, c14⟩, c15⟩, c23⟩, c24⟩, c25⟩, c34⟩, c35⟩, c45⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  rcases hnd with ⟨⟨n01, n02, n03, n04⟩, ⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩
  let fn : Fin 5 → Fin 5 := fun i => match i with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
  have hinj : Function.Injective fn := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp only [fn] at hij
    all_goals
      first
        | rfl
        | exact (n01 hij).elim | exact (n01 hij.symm).elim
        | exact (n02 hij).elim | exact (n02 hij.symm).elim
        | exact (n03 hij).elim | exact (n03 hij.symm).elim
        | exact (n04 hij).elim | exact (n04 hij.symm).elim
        | exact (n12 hij).elim | exact (n12 hij.symm).elim
        | exact (n13 hij).elim | exact (n13 hij.symm).elim
        | exact (n14 hij).elim | exact (n14 hij.symm).elim
        | exact (n23 hij).elim | exact (n23 hij.symm).elim
        | exact (n24 hij).elim | exact (n24 hij.symm).elim
        | exact (n34 hij).elim | exact (n34 hij.symm).elim
  have hcls : ∀ a b : Fin 5, graphHouse.Adj a b →
      (s(a, b) = s(0, 1) ∧ p.edge (fn a) (fn b) = p.edge v0 v1) ∨
      (s(a, b) = s(1, 2) ∧ p.edge (fn a) (fn b) = p.edge v1 v2) ∨
      (s(a, b) = s(2, 3) ∧ p.edge (fn a) (fn b) = p.edge v2 v3) ∨
      (s(a, b) = s(3, 0) ∧ p.edge (fn a) (fn b) = p.edge v3 v0) ∨
      (s(a, b) = s(0, 4) ∧ p.edge (fn a) (fn b) = p.edge v0 v4) ∨
      (s(a, b) = s(1, 4) ∧ p.edge (fn a) (fn b) = p.edge v1 v4) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [graphHouse, graphOfEdges, mkGraph, adjOfEdges] at hab
    all_goals simp [fn, Pat5.edge_symm, Sym2.eq_swap]
  refine ⟨⟨fn, hinj⟩, fun a b d e hab hde hcol => ?_⟩
  rcases hcls a b hab with ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ <;>
  rcases hcls d e hde with ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩
  all_goals
    first
      | exact s1.trans s2.symm
      | (have heq := e1.symm.trans (hcol.trans e2)
         first
           | exact (c01 heq).elim | exact (c01 heq.symm).elim
           | exact (c02 heq).elim | exact (c02 heq.symm).elim
           | exact (c03 heq).elim | exact (c03 heq.symm).elim
           | exact (c04 heq).elim | exact (c04 heq.symm).elim
           | exact (c05 heq).elim | exact (c05 heq.symm).elim
           | exact (c12 heq).elim | exact (c12 heq.symm).elim
           | exact (c13 heq).elim | exact (c13 heq.symm).elim
           | exact (c14 heq).elim | exact (c14 heq.symm).elim
           | exact (c15 heq).elim | exact (c15 heq.symm).elim
           | exact (c23 heq).elim | exact (c23 heq.symm).elim
           | exact (c24 heq).elim | exact (c24 heq.symm).elim
           | exact (c25 heq).elim | exact (c25 heq.symm).elim
           | exact (c34 heq).elim | exact (c34 heq.symm).elim
           | exact (c35 heq).elim | exact (c35 heq.symm).elim
           | exact (c45 heq).elim | exact (c45 heq.symm).elim)

/-- **Master Pure-LP Certificate Bridge Theorem**:
Given a complete sorted orbit array `orbits` for `m` colors (`checkRGSComplete m orbits = true`),
a boolean rainbow-detector `hasH` sound for `H`, a weight table `yW : Pat7 → ℤ`, and `n₀ ≥ 5`,
if every `H`-free orbit `p ∈ orbits` satisfies `balA20 > 0` and `(n₀ - 4) * balA20 > balB20`,
then EVERY balanced `m`-coloring of `K_n` (`n = m * t + 1 ≥ n₀`) contains a rainbow `H`! -/
theorem hasRainbow_of_pureLP_cert {n m t k : ℕ} {H : SimpleGraph (Fin k)}
    (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (orbits : Array Pat5) (hasH : Pat5 → Bool) (yW : Pat7 → ℤ) (n₀ : ℕ)
    (hn0_ge5 : 5 ≤ n₀) (hn_ge : n₀ ≤ n)
    (hsound : ∀ p : Pat5, hasH p = true → p.HasRainbow H)
    (hcomplete : checkRGSComplete m orbits = true)
    (hcert : orbits.toList.all (fun p =>
      if hasH p then true
      else
        let a := balA20Fast m yW p
        let b := balB20Fast m yW p
        decide (0 < a ∧ ((n₀ : ℤ) - 4) * a > b)) = true) :
    HasRainbow c H := by
  by_contra hno
  have hn5 : 5 ≤ n := le_trans hn0_ge5 hn_ge
  have hpos_all : ∀ u ∈ U5 n,
      0 < (n - 4 : ℤ) * balA120 m yW (extractPat5 c u) - balB120 m yW (extractPat5 c u) := by
    intro u hu
    have hu_inj : Function.Injective u := (mem_filter.mp hu).2
    let p := extractPat5 c u
    rcases exists_canon5 p (extractPat5_valid c u) with ⟨π, σ, hval, hrgs, hmin⟩
    let q := (permPat5 π p).map (permFun σ)
    have hq_mem : q ∈ orbits.toList := mem_of_checkRGSComplete hcomplete q hval hrgs hmin
    have hq_noH : hasH q = false := by
      by_contra h
      have ht' : hasH q = true := by cases h1 : hasH q <;> simp_all
      have hrq : q.HasRainbow H := hsound q ht'
      have hrp : p.HasRainbow H :=
        Pat5.hasRainbow_perm π (Pat5.hasRainbow_recolor (permFun_injective σ) hrq)
      exact hno (hasRainbow_of_extractPat5 hu_inj hrp)
    have hball := List.all_eq_true.mp hcert q hq_mem
    rw [hq_noH] at hball
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hball
    rcases hball with ⟨ha_pos, hgap⟩
    have hA : balA120 m yW p = 6 * balA20Fast m yW q := by
      rw [← balA120_perm m yW π p, ← balA120_recolor yW σ (permPat5 π p), balA120_eq_six_mul_fast]
    have hB : balB120 m yW p = 6 * balB20Fast m yW q := by
      rw [← balB120_perm m yW π p, ← balB120_recolor yW σ (permPat5 π p), balB120_eq_six_mul_fast]
    rw [hA, hB]
    have hn_le : (n₀ : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn_ge
    nlinarith
  have hsum_pos : 0 < ∑ u ∈ U5 n,
      ((n - 4 : ℤ) * balA120 m yW (extractPat5 c u) - balB120 m yW (extractPat5 c u)) :=
    Finset.sum_pos hpos_all (card_U5_pos hn5)
  have hsum_zero := sum_balance_eq_zero c hn hn5 yW
  omega

/-- **Master `rain`-PSD Certificate Bridge Theorem (`m = 5`, Pure Integer)**:
Given `orbits` for `m = 5`, sound rainbow detector `hasH`, balance weight `yW`, and a list
`cuts : List (ℤ × Array ℤ)` of positive weights `w > 0` and 125-entry cut arrays, if every
`H`-free orbit `p ∈ orbits` satisfies `gap2 > 0` and `(n₀ - 4) * gap2 > e4_2`, where
`gap2 = 2 * balA20 - ∑ w * s5` and `e4_2 = 2 * balB20 + ∑ w * d4`,
then EVERY balanced 5-coloring of `K_n` (`n = 5 * t + 1 ≥ n₀`) contains a rainbow `H`! -/
theorem hasRainbow_of_rainPSD_cert {n t k : ℕ} {H : SimpleGraph (Fin k)}
    (c : BalancedColoring n 5 t) (hn : n = 5 * t + 1)
    (orbits : Array Pat5) (hasH : Pat5 → Bool) (yW : Pat7 → ℤ)
    (cuts : List (ℤ × Array ℤ)) (n₀ : ℕ)
    (hn0_ge5 : 5 ≤ n₀) (hn_ge : n₀ ≤ n)
    (hsound : ∀ p : Pat5, hasH p = true → p.HasRainbow H)
    (hcomplete : checkRGSComplete 5 orbits = true)
    (hw_pos : cuts.all (fun cw => decide (0 ≤ cw.1)) = true)
    (hcert : orbits.toList.all (fun p =>
      if hasH p then true
      else
        let a := balA20Fast 5 yW p
        let b := balB20Fast 5 yW p
        let sd := cuts.foldl (fun (accS, accD) (w, arr) =>
          let (s5, d4) := rainEvalFast arr p
          (accS + w * s5, accD + w * d4)) (0, 0)
        let gap2 := 2 * a - sd.1
        let e4_2 := 2 * b + sd.2
        decide (0 < gap2 ∧ ((n₀ : ℤ) - 4) * gap2 > e4_2)) = true) :
    HasRainbow c H := by
  by_contra hno
  have hn5 : 5 ≤ n := le_trans hn0_ge5 hn_ge
  -- Sum over cuts of w * (rainS5, rainD4)
  let psdSum (p : Pat5) : ℤ :=
    (cuts.map fun (w, arr) =>
      w * ((n - 4 : ℤ) * rainS5 (vCutOfArray arr) p + rainD4 (vCutOfArray arr) p)).sum
  have hpsd_nonneg : 0 ≤ ∑ u ∈ U5 n, psdSum (extractPat5 c u) := by
    have hswap : ∀ l : List (ℤ × Array ℤ),
        ∑ u ∈ U5 n, (l.map fun (w, arr) =>
          w * ((n - 4 : ℤ) * rainS5 (vCutOfArray arr) (extractPat5 c u) +
               rainD4 (vCutOfArray arr) (extractPat5 c u))).sum =
        (l.map fun (w, arr) =>
          w * ∑ u ∈ U5 n, ((n - 4 : ℤ) * rainS5 (vCutOfArray arr) (extractPat5 c u) +
                           rainD4 (vCutOfArray arr) (extractPat5 c u))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons cw rest ih =>
          rcases cw with ⟨w, arr⟩
          simp only [List.map_cons, List.sum_cons]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    rw [show (∑ u ∈ U5 n, psdSum (extractPat5 c u)) = _ from hswap cuts]
    refine List.sum_nonneg ?_
    intro x hx
    rcases List.mem_map.mp hx with ⟨⟨w, arr⟩, hmem, rfl⟩
    have hw : 0 ≤ w := decide_eq_true_eq.mp (List.all_eq_true.mp hw_pos (w, arr) hmem)
    exact mul_nonneg hw (sum_rain_psd_nonneg c hn5 (vCutOfArray arr))
  -- Total identity: ∑ u ∈ U5 n, [2 * ((n-4)*balA120 - balB120) - 6 * psdSum] ≤ 0!
  have htotal_le : ∑ u ∈ U5 n,
      (2 * ((n - 4 : ℤ) * balA120 5 yW (extractPat5 c u) - balB120 5 yW (extractPat5 c u)) -
       6 * psdSum (extractPat5 c u)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_balance_eq_zero c hn hn5 yW]
    linarith
  -- Yet EVERY term u ∈ U5 n is strictly positive (since it equals 6 * ((n-4)*gap2 - e4_2) > 0)!
  have hpos_all : ∀ u ∈ U5 n,
      0 < 2 * ((n - 4 : ℤ) * balA120 5 yW (extractPat5 c u) - balB120 5 yW (extractPat5 c u)) -
          6 * psdSum (extractPat5 c u) := by
    intro u hu
    have hu_inj : Function.Injective u := (mem_filter.mp hu).2
    let p := extractPat5 c u
    have hp_val : p.Valid 5 := extractPat5_valid c u
    rcases exists_canon5 p hp_val with ⟨π, σ, hval, hrgs, hmin⟩
    let q := (permPat5 π p).map (permFun σ)
    have hq_mem : q ∈ orbits.toList := mem_of_checkRGSComplete hcomplete q hval hrgs hmin
    have hq_noH : hasH q = false := by
      by_contra h
      have ht' : hasH q = true := by cases h1 : hasH q <;> simp_all
      have hrq : q.HasRainbow H := hsound q ht'
      have hrp : p.HasRainbow H :=
        Pat5.hasRainbow_perm π (Pat5.hasRainbow_recolor (permFun_injective σ) hrq)
      exact hno (hasRainbow_of_extractPat5 hu_inj hrp)
    have hball := List.all_eq_true.mp hcert q hq_mem
    rw [hq_noH] at hball
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hball
    rcases hball with ⟨hgap_pos, hgap_n0⟩
    have hA : balA120 5 yW p = 6 * balA20Fast 5 yW q := by
      rw [← balA120_perm 5 yW π p, ← balA120_recolor yW σ (permPat5 π p), balA120_eq_six_mul_fast]
    have hB : balB120 5 yW p = 6 * balB20Fast 5 yW q := by
      rw [← balB120_perm 5 yW π p, ← balB120_recolor yW σ (permPat5 π p), balB120_eq_six_mul_fast]
    have hfold_sd : ∀ (l : List (ℤ × Array ℤ)) (aS aD : ℤ),
        (let sd := l.foldl (fun (accS, accD) (w, arr) =>
          let (s5, d4) := rainEvalFast arr q
          (accS + w * s5, accD + w * d4)) (aS, aD)
         (n - 4 : ℤ) * sd.1 + sd.2) =
        (n - 4 : ℤ) * aS + aD +
        (l.map fun (w, arr) =>
          w * ((n - 4 : ℤ) * rainS5 (vCutOfArray arr) p + rainD4 (vCutOfArray arr) p)).sum := by
      intro l
      induction l with
      | nil => intro aS aD; simp
      | cons cw rest ih =>
          intro aS aD
          rcases cw with ⟨w, arr⟩
          have hinvS : rainS5 (vCutOfArray arr) p = rainS5 (vCutOfArray arr) q := by
            rw [← rainS5_perm (vCutOfArray arr) π p, ← rainS5_recolor (vCutOfArray arr) σ (permPat5_valid π hp_val)]
          have hinvD : rainD4 (vCutOfArray arr) p = rainD4 (vCutOfArray arr) q := by
            rw [← rainD4_perm (vCutOfArray arr) π p, ← rainD4_recolor (vCutOfArray arr) σ (permPat5_valid π hp_val)]
          have hfast := rain_eq_fast arr hval
          have hs5 : (rainEvalFast arr q).1 = rainS5 (vCutOfArray arr) p := by rw [← hfast, hinvS]
          have hd4 : (rainEvalFast arr q).2 = rainD4 (vCutOfArray arr) p := by rw [← hfast, hinvD]
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          rw [ih]
          rw [← hs5, ← hd4]
          ring
    have hpsd_eq : psdSum p =
        (n - 4 : ℤ) * (cuts.foldl (fun (accS, accD) (w, arr) =>
          let (s5, d4) := rainEvalFast arr q
          (accS + w * s5, accD + w * d4)) (0, 0)).1 +
        (cuts.foldl (fun (accS, accD) (w, arr) =>
          let (s5, d4) := rainEvalFast arr q
          (accS + w * s5, accD + w * d4)) (0, 0)).2 := by
      have := hfold_sd cuts 0 0
      simpa [psdSum] using this.symm
    rw [hA, hB, hpsd_eq]
    have hn_le : (n₀ : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn_ge
    nlinarith
  have hsum_pos : 0 < ∑ u ∈ U5 n,
      (2 * ((n - 4 : ℤ) * balA120 5 yW (extractPat5 c u) - balB120 5 yW (extractPat5 c u)) -
       6 * psdSum (extractPat5 c u)) :=
    Finset.sum_pos hpos_all (card_U5_pos hn5)
  omega

/-- Fast binary search in a sorted `Array (Pat7 × ℤ)` (returns `0` if absent). -/
def lookupPat7Aux (arr : Array (Pat7 × ℤ)) (key : Pat7) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | fuel + 1, lo, hi =>
      if hi <= lo then 0
      else
        let mid := (lo + hi) / 2
        let entry := arr[mid]!
        if entry.1 == key then entry.2
        else if Pat7.blt entry.1 key then lookupPat7Aux arr key fuel (mid + 1) hi
        else lookupPat7Aux arr key fuel lo mid

def lookupPat7 (arr : Array (Pat7 × ℤ)) (key : Pat7) : ℤ :=
  lookupPat7Aux arr key 10 0 arr.size

end Erdos811
