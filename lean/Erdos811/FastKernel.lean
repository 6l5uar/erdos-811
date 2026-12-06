import Erdos811.FlagBridge

namespace Erdos811

open Finset

/-!
# Pure-Kernel Fast Evaluators for Flag Algebras & RGS Orbit Completeness

Builds on `Erdos811.FlagBridge` (zero `sorry`, zero `native_decide`, zero custom axioms)
to accelerate Lean 4 kernel reduction by ~100×:

1. **`Pat5Tree`**: Balanced binary search tree of canonical `Pat5` orbits (depth ≤ 11,
   eliminating `List` O(N) lookups and `maxRecDepth` issues).
2. **Lockstep Witness-Stream RGS Checker (`checkRGSWitness`)**: Replaces scanning 120
   permutations on non-minimal RGS leaves with a single bucketed witness permutation
   (`permPat5ByW`, depth ≤ 8) plus lazy early-exit `fastRgs5Lt` and early `degProfileOk` pruning.
3. **Bell-203 Row-Trie Balance Evaluator (`balAB20Fast`)**: Evaluates BOTH `balA20` and
   `balB20` in a single pass using `fastRgs7` and a 5-level `Option (Vec7 ℤ)` trie whose
   $S_3$-invariance is verified over all $B_7 = 877$ RGS7 tuples in ~0.15s.
4. **Fused 10-Triangle `Vec5` Multi-Cut `rain` Evaluator (`rainEvalPack`)**: Packs all
   `rain`-block PSD cuts into a single 3-level `Vec5` cube (`Cut5 (List ℤ)`), skips
   non-rainbow triangles once per unordered triangle, and fuses all cuts in one pass.
5. **Symmetry-Reduced Pattern Detectors (`patHasK4MinusFast`, `patHasC5Fast`, `patHasHouseFast`)**:
   Checks only the 30 / 12 / 60 distinct subgraphs directly on `Pat5` fields.
-/

/-! ### Section 1: Balanced Binary Search Tree `Pat5Tree` -/

inductive Pat5Tree where
  | leaf : Pat5Tree
  | node : Pat5 → Pat5Tree → Pat5Tree → Pat5Tree

def Pat5Tree.mem : Pat5Tree → Pat5 → Bool
  | .leaf, _ => false
  | .node k l r, x =>
      if k == x then true
      else if Pat5.blt k x then r.mem x
      else l.mem x

def Pat5Tree.all (f : Pat5 → Bool) : Pat5Tree → Bool
  | .leaf => true
  | .node k l r => f k && l.all f && r.all f

def Pat5Tree.Mem (x : Pat5) : Pat5Tree → Prop
  | .leaf => False
  | .node k l r => x = k ∨ l.Mem x ∨ r.Mem x

lemma Pat5Tree.mem_sound {t : Pat5Tree} {x : Pat5} (h : t.mem x = true) : t.Mem x := by
  induction t with
  | leaf => cases h
  | node k l r ihl ihr =>
      unfold Pat5Tree.mem at h
      by_cases hkx : (k == x) = true
      · exact Or.inl (beq_iff_eq.mp hkx).symm
      · simp only [hkx, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlt : Pat5.blt k x = true
        · simp only [hlt, ↓reduceIte] at h
          exact Or.inr (Or.inr (ihr h))
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h
          exact Or.inr (Or.inl (ihl h))

lemma Pat5Tree.all_sound {t : Pat5Tree} {f : Pat5 → Bool} (h : t.all f = true) :
    ∀ x, t.Mem x → f x = true := by
  induction t with
  | leaf => intro _ hx; cases hx
  | node k l r ihl ihr =>
      simp only [Pat5Tree.all, Bool.and_eq_true] at h
      intro x hx
      rcases hx with rfl | hl | hr
      · exact h.1.1
      · exact ihl h.1.2 x hl
      · exact ihr h.2 x hr

lemma Pat5Tree.all_of_split {k : Pat5} {l r : Pat5Tree} {f : Pat5 → Bool}
    (hk : f k = true) (hl : l.all f = true) (hr : r.all f = true) :
    (Pat5Tree.node k l r).all f = true := by
  simp [Pat5Tree.all, hk, hl, hr]

/-! ### Section 2: Exact Allocation-Free RGS Recurrence, `fastRgs5Lt`, and `fastRgs7` -/

def nextRgsCode : List ℕ → List ℕ → ℕ → ℕ → ℕ
  | [], _, _, n => n
  | a :: as, c :: cs, x, n => if x == a then c else nextRgsCode as cs x n
  | _ :: _, [], _, n => n

private lemma nextRgsCode_map (xs : List ℕ) (f : ℕ → ℕ) (x n : ℕ) :
    nextRgsCode xs (xs.map f) x n = if x ∈ xs then f x else n := by
  induction xs with
  | nil => simp [nextRgsCode]
  | cons a as ih =>
      simp only [List.map_cons, nextRgsCode, List.mem_cons]
      by_cases hxa : x = a
      · subst hxa; simp
      · have hbf : (x == a) = false := beq_false_of_ne hxa
        simp [hbf, hxa, ih]

private lemma rgsSeenAux_append_singleton (xs seen : List ℕ) (x : ℕ) :
    rgsSeenAux (xs ++ [x]) seen =
      let s := rgsSeenAux xs seen
      if s.elem x then s else s ++ [x] := by
  induction xs generalizing seen with
  | nil => simp [rgsSeenAux]
  | cons a as ih =>
      simp only [List.cons_append, rgsSeenAux]
      by_cases ha : seen.elem a = true
      · simp only [ha, ↓reduceIte]; exact ih seen
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]; exact ih (seen ++ [a])

private lemma rgsListAux_append_singleton (xs seen : List ℕ) (x : ℕ) :
    rgsListAux (xs ++ [x]) seen =
      let s := rgsSeenAux xs seen
      rgsListAux xs seen ++ [if s.elem x then firstIdxAux s x 0 else s.length] := by
  induction xs generalizing seen with
  | nil =>
      by_cases hx : x ∈ seen
      · simp [rgsListAux, rgsSeenAux, hx]
      · simp [rgsListAux, rgsSeenAux, hx]
  | cons a as ih =>
      simp only [List.cons_append, rgsListAux, rgsSeenAux]
      by_cases ha : seen.elem a = true
      · simp only [ha, ↓reduceIte, List.cons_append]; congr 1; exact ih seen
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.cons_append]; congr 1; exact ih (seen ++ [a])

private lemma mem_rgsSeen_iff (xs : List ℕ) (x : ℕ) :
    x ∈ rgsSeenAux xs [] ↔ x ∈ xs := by
  constructor
  · intro h
    rcases rgsSeenAux_subset xs [] x h with h1 | h2
    · exact h1
    · cases h2
  · exact rgsSeenAux_mem_xs xs [] x

private lemma rgsList_append_singleton (xs : List ℕ) (x : ℕ) :
    rgsList (xs ++ [x]) =
      rgsList xs ++ [nextRgsCode xs (rgsList xs) x (rgsSeenAux xs []).length] := by
  unfold rgsList
  rw [rgsListAux_append_singleton, rgsListAux_eq_map_firstIdx xs [], nextRgsCode_map]
  simp only [List.elem_eq_mem, mem_rgsSeen_iff, decide_eq_true_eq]

private lemma rgsSeen_length_append_singleton (xs : List ℕ) (x : ℕ) :
    (rgsSeenAux (xs ++ [x]) []).length =
      let n := (rgsSeenAux xs []).length
      if nextRgsCode xs (rgsList xs) x n == n then n + 1 else n := by
  rw [rgsSeenAux_append_singleton]
  dsimp only
  unfold rgsList
  rw [rgsListAux_eq_map_firstIdx xs [], nextRgsCode_map]
  simp only [List.elem_eq_mem, mem_rgsSeen_iff, decide_eq_true_eq]
  by_cases hx : x ∈ xs
  · have hlt : firstIdxAux (rgsSeenAux xs []) x 0 < (rgsSeenAux xs []).length := by
      have := firstIdxAux_lt_of_mem (rgsSeenAux xs []) x 0 (rgsSeenAux_mem_xs xs [] x hx)
      omega
    have hne : (firstIdxAux (rgsSeenAux xs []) x 0 == (rgsSeenAux xs []).length) = false :=
      beq_false_of_ne (by omega)
    simp [hx, hne]
  · simp [hx]

private lemma rgsList_7 (a0 a1 a2 a3 a4 a5 a6 : ℕ) :
    let c1 := if a1 == a0 then 0 else 1
    let n2 := if c1 == 1 then 2 else 1
    let c2 := if a2 == a0 then 0 else if a2 == a1 then c1 else n2
    let n3 := if c2 == n2 then n2 + 1 else n2
    let c3 := if a3 == a0 then 0 else if a3 == a1 then c1 else if a3 == a2 then c2 else n3
    let n4 := if c3 == n3 then n3 + 1 else n3
    let c4 := if a4 == a0 then 0 else if a4 == a1 then c1 else if a4 == a2 then c2 else if a4 == a3 then c3 else n4
    let n5 := if c4 == n4 then n4 + 1 else n4
    let c5 := if a5 == a0 then 0 else if a5 == a1 then c1 else if a5 == a2 then c2 else if a5 == a3 then c3 else if a5 == a4 then c4 else n5
    let n6 := if c5 == n5 then n5 + 1 else n5
    let c6 := if a6 == a0 then 0 else if a6 == a1 then c1 else if a6 == a2 then c2 else if a6 == a3 then c3 else if a6 == a4 then c4 else if a6 == a5 then c5 else n6
    rgsList [a0, a1, a2, a3, a4, a5, a6] = [0, c1, c2, c3, c4, c5, c6] := by
  have hr1 : rgsList [a0] = [0] := rfl
  have hs1 : (rgsSeenAux [a0] []).length = 1 := rfl
  have hr2 : rgsList [a0, a1] = [0, nextRgsCode [a0] [0] a1 1] := by
    simpa [hr1, hs1] using rgsList_append_singleton [a0] a1
  have hs2 : (rgsSeenAux [a0, a1] []).length =
      if nextRgsCode [a0] [0] a1 1 == 1 then 2 else 1 := by
    simpa [hr1, hs1] using rgsSeen_length_append_singleton [a0] a1
  have hr3 : rgsList [a0, a1, a2] = rgsList [a0, a1] ++ [nextRgsCode [a0, a1] (rgsList [a0, a1]) a2 (rgsSeenAux [a0, a1] []).length] :=
    rgsList_append_singleton [a0, a1] a2
  have hs3 : (rgsSeenAux [a0, a1, a2] []).length =
      let n := (rgsSeenAux [a0, a1] []).length
      if nextRgsCode [a0, a1] (rgsList [a0, a1]) a2 n == n then n + 1 else n :=
    rgsSeen_length_append_singleton [a0, a1] a2
  have hr4 : rgsList [a0, a1, a2, a3] = rgsList [a0, a1, a2] ++ [nextRgsCode [a0, a1, a2] (rgsList [a0, a1, a2]) a3 (rgsSeenAux [a0, a1, a2] []).length] :=
    rgsList_append_singleton [a0, a1, a2] a3
  have hs4 : (rgsSeenAux [a0, a1, a2, a3] []).length =
      let n := (rgsSeenAux [a0, a1, a2] []).length
      if nextRgsCode [a0, a1, a2] (rgsList [a0, a1, a2]) a3 n == n then n + 1 else n :=
    rgsSeen_length_append_singleton [a0, a1, a2] a3
  have hr5 : rgsList [a0, a1, a2, a3, a4] = rgsList [a0, a1, a2, a3] ++ [nextRgsCode [a0, a1, a2, a3] (rgsList [a0, a1, a2, a3]) a4 (rgsSeenAux [a0, a1, a2, a3] []).length] :=
    rgsList_append_singleton [a0, a1, a2, a3] a4
  have hs5 : (rgsSeenAux [a0, a1, a2, a3, a4] []).length =
      let n := (rgsSeenAux [a0, a1, a2, a3] []).length
      if nextRgsCode [a0, a1, a2, a3] (rgsList [a0, a1, a2, a3]) a4 n == n then n + 1 else n :=
    rgsSeen_length_append_singleton [a0, a1, a2, a3] a4
  have hr6 : rgsList [a0, a1, a2, a3, a4, a5] = rgsList [a0, a1, a2, a3, a4] ++ [nextRgsCode [a0, a1, a2, a3, a4] (rgsList [a0, a1, a2, a3, a4]) a5 (rgsSeenAux [a0, a1, a2, a3, a4] []).length] :=
    rgsList_append_singleton [a0, a1, a2, a3, a4] a5
  have hs6 : (rgsSeenAux [a0, a1, a2, a3, a4, a5] []).length =
      let n := (rgsSeenAux [a0, a1, a2, a3, a4] []).length
      if nextRgsCode [a0, a1, a2, a3, a4] (rgsList [a0, a1, a2, a3, a4]) a5 n == n then n + 1 else n :=
    rgsSeen_length_append_singleton [a0, a1, a2, a3, a4] a5
  have hr7 : rgsList [a0, a1, a2, a3, a4, a5, a6] = rgsList [a0, a1, a2, a3, a4, a5] ++ [nextRgsCode [a0, a1, a2, a3, a4, a5] (rgsList [a0, a1, a2, a3, a4, a5]) a6 (rgsSeenAux [a0, a1, a2, a3, a4, a5] []).length] :=
    rgsList_append_singleton [a0, a1, a2, a3, a4, a5] a6
  rw [hr7, hs6, hr6, hs5, hr5, hs4, hr4, hs3, hr3, hs2, hr2]
  rfl

private lemma rgsList_10 (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℕ) :
    let c1 := if e1 == e0 then 0 else 1
    let n2 := if c1 == 1 then 2 else 1
    let c2 := if e2 == e0 then 0 else if e2 == e1 then c1 else n2
    let n3 := if c2 == n2 then n2 + 1 else n2
    let c3 := if e3 == e0 then 0 else if e3 == e1 then c1 else if e3 == e2 then c2 else n3
    let n4 := if c3 == n3 then n3 + 1 else n3
    let c4 := if e4 == e0 then 0 else if e4 == e1 then c1 else if e4 == e2 then c2 else if e4 == e3 then c3 else n4
    let n5 := if c4 == n4 then n4 + 1 else n4
    let c5 := if e5 == e0 then 0 else if e5 == e1 then c1 else if e5 == e2 then c2 else if e5 == e3 then c3 else if e5 == e4 then c4 else n5
    let n6 := if c5 == n5 then n5 + 1 else n5
    let c6 := if e6 == e0 then 0 else if e6 == e1 then c1 else if e6 == e2 then c2 else if e6 == e3 then c3 else if e6 == e4 then c4 else if e6 == e5 then c5 else n6
    let n7 := if c6 == n6 then n6 + 1 else n6
    let c7 := if e7 == e0 then 0 else if e7 == e1 then c1 else if e7 == e2 then c2 else if e7 == e3 then c3 else if e7 == e4 then c4 else if e7 == e5 then c5 else if e7 == e6 then c6 else n7
    let n8 := if c7 == n7 then n7 + 1 else n7
    let c8 := if e8 == e0 then 0 else if e8 == e1 then c1 else if e8 == e2 then c2 else if e8 == e3 then c3 else if e8 == e4 then c4 else if e8 == e5 then c5 else if e8 == e6 then c6 else if e8 == e7 then c7 else n8
    let n9 := if c8 == n8 then n8 + 1 else n8
    let c9 := if e9 == e0 then 0 else if e9 == e1 then c1 else if e9 == e2 then c2 else if e9 == e3 then c3 else if e9 == e4 then c4 else if e9 == e5 then c5 else if e9 == e6 then c6 else if e9 == e7 then c7 else if e9 == e8 then c8 else n9
    rgsList [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] = [0, c1, c2, c3, c4, c5, c6, c7, c8, c9] := by
  have hr1 : rgsList [e0] = [0] := rfl
  have hs1 : (rgsSeenAux [e0] []).length = 1 := rfl
  have hr2 : rgsList [e0, e1] = [0, nextRgsCode [e0] [0] e1 1] := by
    simpa [hr1, hs1] using rgsList_append_singleton [e0] e1
  have hs2 : (rgsSeenAux [e0, e1] []).length =
      if nextRgsCode [e0] [0] e1 1 == 1 then 2 else 1 := by
    simpa [hr1, hs1] using rgsSeen_length_append_singleton [e0] e1
  have hr3 : rgsList [e0, e1, e2] = rgsList [e0, e1] ++ [nextRgsCode [e0, e1] (rgsList [e0, e1]) e2 (rgsSeenAux [e0, e1] []).length] :=
    rgsList_append_singleton [e0, e1] e2
  have hs3 : (rgsSeenAux [e0, e1, e2] []).length =
      let n := (rgsSeenAux [e0, e1] []).length
      if nextRgsCode [e0, e1] (rgsList [e0, e1]) e2 n == n then n + 1 else n :=
    rgsSeen_length_append_singleton [e0, e1] e2
  have hr4 : rgsList [e0, e1, e2, e3] = rgsList [e0, e1, e2] ++ [nextRgsCode [e0, e1, e2] (rgsList [e0, e1, e2]) e3 (rgsSeenAux [e0, e1, e2] []).length] :=
    rgsList_append_singleton [e0, e1, e2] e3
  have hs4 : (rgsSeenAux [e0, e1, e2, e3] []).length =
      let n := (rgsSeenAux [e0, e1, e2] []).length
      if nextRgsCode [e0, e1, e2] (rgsList [e0, e1, e2]) e3 n == n then n + 1 else n :=
    rgsSeen_length_append_singleton [e0, e1, e2] e3
  have hr5 : rgsList [e0, e1, e2, e3, e4] = rgsList [e0, e1, e2, e3] ++ [nextRgsCode [e0, e1, e2, e3] (rgsList [e0, e1, e2, e3]) e4 (rgsSeenAux [e0, e1, e2, e3] []).length] :=
    rgsList_append_singleton [e0, e1, e2, e3] e4
  have hs5 : (rgsSeenAux [e0, e1, e2, e3, e4] []).length =
      let n := (rgsSeenAux [e0, e1, e2, e3] []).length
      if nextRgsCode [e0, e1, e2, e3] (rgsList [e0, e1, e2, e3]) e4 n == n then n + 1 else n :=
    rgsSeen_length_append_singleton [e0, e1, e2, e3] e4
  have hr6 : rgsList [e0, e1, e2, e3, e4, e5] = rgsList [e0, e1, e2, e3, e4] ++ [nextRgsCode [e0, e1, e2, e3, e4] (rgsList [e0, e1, e2, e3, e4]) e5 (rgsSeenAux [e0, e1, e2, e3, e4] []).length] :=
    rgsList_append_singleton [e0, e1, e2, e3, e4] e5
  have hs6 : (rgsSeenAux [e0, e1, e2, e3, e4, e5] []).length =
      let n := (rgsSeenAux [e0, e1, e2, e3, e4] []).length
      if nextRgsCode [e0, e1, e2, e3, e4] (rgsList [e0, e1, e2, e3, e4]) e5 n == n then n + 1 else n :=
    rgsSeen_length_append_singleton [e0, e1, e2, e3, e4] e5
  have hr7 : rgsList [e0, e1, e2, e3, e4, e5, e6] = rgsList [e0, e1, e2, e3, e4, e5] ++ [nextRgsCode [e0, e1, e2, e3, e4, e5] (rgsList [e0, e1, e2, e3, e4, e5]) e6 (rgsSeenAux [e0, e1, e2, e3, e4, e5] []).length] :=
    rgsList_append_singleton [e0, e1, e2, e3, e4, e5] e6
  have hs7 : (rgsSeenAux [e0, e1, e2, e3, e4, e5, e6] []).length =
      let n := (rgsSeenAux [e0, e1, e2, e3, e4, e5] []).length
      if nextRgsCode [e0, e1, e2, e3, e4, e5] (rgsList [e0, e1, e2, e3, e4, e5]) e6 n == n then n + 1 else n :=
    rgsSeen_length_append_singleton [e0, e1, e2, e3, e4, e5] e6
  have hr8 : rgsList [e0, e1, e2, e3, e4, e5, e6, e7] = rgsList [e0, e1, e2, e3, e4, e5, e6] ++ [nextRgsCode [e0, e1, e2, e3, e4, e5, e6] (rgsList [e0, e1, e2, e3, e4, e5, e6]) e7 (rgsSeenAux [e0, e1, e2, e3, e4, e5, e6] []).length] :=
    rgsList_append_singleton [e0, e1, e2, e3, e4, e5, e6] e7
  have hs8 : (rgsSeenAux [e0, e1, e2, e3, e4, e5, e6, e7] []).length =
      let n := (rgsSeenAux [e0, e1, e2, e3, e4, e5, e6] []).length
      if nextRgsCode [e0, e1, e2, e3, e4, e5, e6] (rgsList [e0, e1, e2, e3, e4, e5, e6]) e7 n == n then n + 1 else n :=
    rgsSeen_length_append_singleton [e0, e1, e2, e3, e4, e5, e6] e7
  have hr9 : rgsList [e0, e1, e2, e3, e4, e5, e6, e7, e8] = rgsList [e0, e1, e2, e3, e4, e5, e6, e7] ++ [nextRgsCode [e0, e1, e2, e3, e4, e5, e6, e7] (rgsList [e0, e1, e2, e3, e4, e5, e6, e7]) e8 (rgsSeenAux [e0, e1, e2, e3, e4, e5, e6, e7] []).length] :=
    rgsList_append_singleton [e0, e1, e2, e3, e4, e5, e6, e7] e8
  have hs9 : (rgsSeenAux [e0, e1, e2, e3, e4, e5, e6, e7, e8] []).length =
      let n := (rgsSeenAux [e0, e1, e2, e3, e4, e5, e6, e7] []).length
      if nextRgsCode [e0, e1, e2, e3, e4, e5, e6, e7] (rgsList [e0, e1, e2, e3, e4, e5, e6, e7]) e8 n == n then n + 1 else n :=
    rgsSeen_length_append_singleton [e0, e1, e2, e3, e4, e5, e6, e7] e8
  have hr10 : rgsList [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] = rgsList [e0, e1, e2, e3, e4, e5, e6, e7, e8] ++ [nextRgsCode [e0, e1, e2, e3, e4, e5, e6, e7, e8] (rgsList [e0, e1, e2, e3, e4, e5, e6, e7, e8]) e9 (rgsSeenAux [e0, e1, e2, e3, e4, e5, e6, e7, e8] []).length] :=
    rgsList_append_singleton [e0, e1, e2, e3, e4, e5, e6, e7, e8] e9
  rw [hr10, hs9, hr9, hs8, hr8, hs7, hr7, hs6, hr6, hs5, hr5, hs4, hr4, hs3, hr3, hs2, hr2]
  rfl

/-- Lazy early-exit comparison `Pat5.blt (rgsPat5 q) p` without allocating lists! -/
def fastRgs5Lt (q p : Pat5) : Bool :=
  let e0 := q.e0
  if 0 != p.e0 then decide (0 < p.e0) else
  let e1 := q.e1
  let c1 := if e1 == e0 then 0 else 1
  if c1 != p.e1 then decide (c1 < p.e1) else
  let n2 := if c1 == 1 then 2 else 1
  let e2 := q.e2
  let c2 := if e2 == e0 then 0 else if e2 == e1 then c1 else n2
  if c2 != p.e2 then decide (c2 < p.e2) else
  let n3 := if c2 == n2 then n2 + 1 else n2
  let e3 := q.e3
  let c3 := if e3 == e0 then 0 else if e3 == e1 then c1 else if e3 == e2 then c2 else n3
  if c3 != p.e3 then decide (c3 < p.e3) else
  let n4 := if c3 == n3 then n3 + 1 else n3
  let e4 := q.e4
  let c4 := if e4 == e0 then 0 else if e4 == e1 then c1 else if e4 == e2 then c2 else if e4 == e3 then c3 else n4
  if c4 != p.e4 then decide (c4 < p.e4) else
  let n5 := if c4 == n4 then n4 + 1 else n4
  let e5 := q.e5
  let c5 := if e5 == e0 then 0 else if e5 == e1 then c1 else if e5 == e2 then c2 else if e5 == e3 then c3 else if e5 == e4 then c4 else n5
  if c5 != p.e5 then decide (c5 < p.e5) else
  let n6 := if c5 == n5 then n5 + 1 else n5
  let e6 := q.e6
  let c6 := if e6 == e0 then 0 else if e6 == e1 then c1 else if e6 == e2 then c2 else if e6 == e3 then c3 else if e6 == e4 then c4 else if e6 == e5 then c5 else n6
  if c6 != p.e6 then decide (c6 < p.e6) else
  let n7 := if c6 == n6 then n6 + 1 else n6
  let e7 := q.e7
  let c7 := if e7 == e0 then 0 else if e7 == e1 then c1 else if e7 == e2 then c2 else if e7 == e3 then c3 else if e7 == e4 then c4 else if e7 == e5 then c5 else if e7 == e6 then c6 else n7
  if c7 != p.e7 then decide (c7 < p.e7) else
  let n8 := if c7 == n7 then n7 + 1 else n7
  let e8 := q.e8
  let c8 := if e8 == e0 then 0 else if e8 == e1 then c1 else if e8 == e2 then c2 else if e8 == e3 then c3 else if e8 == e4 then c4 else if e8 == e5 then c5 else if e8 == e6 then c6 else if e8 == e7 then c7 else n8
  if c8 != p.e8 then decide (c8 < p.e8) else
  let n9 := if c8 == n8 then n8 + 1 else n8
  let e9 := q.e9
  let c9 := if e9 == e0 then 0 else if e9 == e1 then c1 else if e9 == e2 then c2 else if e9 == e3 then c3 else if e9 == e4 then c4 else if e9 == e5 then c5 else if e9 == e6 then c6 else if e9 == e7 then c7 else if e9 == e8 then c8 else n9
  decide (c9 < p.e9)

lemma fastRgs5Lt_eq (q p : Pat5) : fastRgs5Lt q p = Pat5.blt (rgsPat5 q) p := by
  unfold rgsPat5 Pat5.toList
  rw [rgsList_10]
  rfl

/-- Allocation-free RGS7 computation identical to `rgsPat7`. -/
def fastRgs7 (a0 a1 a2 a3 a4 a5 a6 : ℕ) : Pat7 :=
  let c1 := if a1 == a0 then 0 else 1
  let n2 := if c1 == 1 then 2 else 1
  let c2 := if a2 == a0 then 0 else if a2 == a1 then c1 else n2
  let n3 := if c2 == n2 then n2 + 1 else n2
  let c3 := if a3 == a0 then 0 else if a3 == a1 then c1 else if a3 == a2 then c2 else n3
  let n4 := if c3 == n3 then n3 + 1 else n3
  let c4 := if a4 == a0 then 0 else if a4 == a1 then c1 else if a4 == a2 then c2 else if a4 == a3 then c3 else n4
  let n5 := if c4 == n4 then n4 + 1 else n4
  let c5 := if a5 == a0 then 0 else if a5 == a1 then c1 else if a5 == a2 then c2 else if a5 == a3 then c3 else if a5 == a4 then c4 else n5
  let n6 := if c5 == n5 then n5 + 1 else n5
  let c6 := if a6 == a0 then 0 else if a6 == a1 then c1 else if a6 == a2 then c2 else if a6 == a3 then c3 else if a6 == a4 then c4 else if a6 == a5 then c5 else n6
  ⟨0, c1, c2, c3, c4, c5, c6⟩

lemma fastRgs7_eq_rgsPat7 (a0 a1 a2 a3 a4 a5 a6 : ℕ) :
    fastRgs7 a0 a1 a2 a3 a4 a5 a6 = rgsPat7 a0 a1 a2 a3 a4 a5 a6 := by
  unfold rgsPat7
  rw [rgsList_7]
  rfl

lemma rgsPat7_bounds (a0 a1 a2 a3 a4 a5 a6 : ℕ) :
    let r := rgsPat7 a0 a1 a2 a3 a4 a5 a6
    r.a0 = 0 ∧
    r.a1 < 2 ∧
    r.a2 < r.a1 + 2 ∧
    r.a3 < max r.a1 r.a2 + 2 ∧
    r.a4 < max (max r.a1 r.a2) r.a3 + 2 ∧
    r.a5 < max (max (max r.a1 r.a2) r.a3) r.a4 + 2 ∧
    r.a6 < max (max (max (max r.a1 r.a2) r.a3) r.a4) r.a5 + 2 := by
  rw [← fastRgs7_eq_rgsPat7]
  dsimp only [fastRgs7]
  have h1 : (if a1 == a0 then 0 else 1) ≤ 1 := by split_ifs <;> omega
  set c1 := if a1 == a0 then 0 else 1
  set n2 := if c1 == 1 then 2 else 1
  have hn2 : n2 = c1 + 1 := by dsimp [n2]; split_ifs with h <;> (simp only [beq_iff_eq] at h; omega)
  have h2 : (if a2 == a0 then 0 else if a2 == a1 then c1 else n2) ≤ n2 := by split_ifs <;> omega
  set c2 := if a2 == a0 then 0 else if a2 == a1 then c1 else n2
  set n3 := if c2 == n2 then n2 + 1 else n2
  have hn3 : n3 = max c1 c2 + 1 := by dsimp [n3]; split_ifs with h <;> (simp only [beq_iff_eq] at h; omega)
  have h3 : (if a3 == a0 then 0 else if a3 == a1 then c1 else if a3 == a2 then c2 else n3) ≤ n3 := by split_ifs <;> omega
  set c3 := if a3 == a0 then 0 else if a3 == a1 then c1 else if a3 == a2 then c2 else n3
  set n4 := if c3 == n3 then n3 + 1 else n3
  have hn4 : n4 = max (max c1 c2) c3 + 1 := by dsimp [n4]; split_ifs with h <;> (simp only [beq_iff_eq] at h; omega)
  have h4 : (if a4 == a0 then 0 else if a4 == a1 then c1 else if a4 == a2 then c2 else if a4 == a3 then c3 else n4) ≤ n4 := by split_ifs <;> omega
  set c4 := if a4 == a0 then 0 else if a4 == a1 then c1 else if a4 == a2 then c2 else if a4 == a3 then c3 else n4
  set n5 := if c4 == n4 then n4 + 1 else n4
  have hn5 : n5 = max (max (max c1 c2) c3) c4 + 1 := by dsimp [n5]; split_ifs with h <;> (simp only [beq_iff_eq] at h; omega)
  have h5 : (if a5 == a0 then 0 else if a5 == a1 then c1 else if a5 == a2 then c2 else if a5 == a3 then c3 else if a5 == a4 then c4 else n5) ≤ n5 := by split_ifs <;> omega
  set c5 := if a5 == a0 then 0 else if a5 == a1 then c1 else if a5 == a2 then c2 else if a5 == a3 then c3 else if a5 == a4 then c4 else n5
  set n6 := if c5 == n5 then n5 + 1 else n5
  have hn6 : n6 = max (max (max (max c1 c2) c3) c4) c5 + 1 := by dsimp [n6]; split_ifs with h <;> (simp only [beq_iff_eq] at h; omega)
  have h6 : (if a6 == a0 then 0 else if a6 == a1 then c1 else if a6 == a2 then c2 else if a6 == a3 then c3 else if a6 == a4 then c4 else if a6 == a5 then c5 else n6) ≤ n6 := by split_ifs <;> omega
  refine ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ### Section 3: Witness-Stream RGS Completeness Checker (`checkRGSWitness`) -/

private lemma permPat5_of_vp {p : Pat5} (v0 v1 v2 v3 v4 : Fin 5)
    (hnd : [v0, v1, v2, v3, v4].Nodup) :
    ∃ τ : Equiv.Perm (Fin 5),
      ⟨p.edge v0 v1, p.edge v0 v2, p.edge v0 v3, p.edge v0 v4,
       p.edge v1 v2, p.edge v1 v3, p.edge v1 v4,
       p.edge v2 v3, p.edge v2 v4, p.edge v3 v4⟩ = permPat5 τ p :=
  ⟨vpToPerm (v0, v1, v2, v3, v4) hnd, rfl⟩

private def permPat5B0 (k : ℕ) (p : Pat5) : Pat5 :=
  match k with
  | 0 => p
  | 1 => ⟨p.e1, p.e0, p.e2, p.e3, p.e4, p.e7, p.e8, p.e5, p.e6, p.e9⟩
  | 2 => ⟨p.e0, p.e1, p.e3, p.e2, p.e4, p.e6, p.e5, p.e8, p.e7, p.e9⟩
  | 3 => ⟨p.e0, p.e2, p.e1, p.e3, p.e5, p.e4, p.e6, p.e7, p.e9, p.e8⟩
  | 4 => ⟨p.e0, p.e5, p.e4, p.e6, p.e2, p.e1, p.e3, p.e7, p.e9, p.e8⟩
  | 5 => ⟨p.e2, p.e3, p.e0, p.e1, p.e9, p.e5, p.e7, p.e6, p.e8, p.e4⟩
  | 6 => ⟨p.e1, p.e0, p.e3, p.e2, p.e4, p.e8, p.e7, p.e6, p.e5, p.e9⟩
  | 7 => ⟨p.e4, p.e6, p.e0, p.e5, p.e8, p.e1, p.e7, p.e3, p.e9, p.e2⟩
  | _ => p

private def permPat5B1 (k : ℕ) (p : Pat5) : Pat5 :=
  match k with
  | 0 => ⟨p.e5, p.e2, p.e9, p.e7, p.e0, p.e6, p.e4, p.e3, p.e1, p.e8⟩
  | 1 => ⟨p.e4, p.e5, p.e6, p.e0, p.e7, p.e8, p.e1, p.e9, p.e2, p.e3⟩
  | 2 => ⟨p.e0, p.e4, p.e6, p.e5, p.e1, p.e3, p.e2, p.e8, p.e7, p.e9⟩
  | 3 => ⟨p.e7, p.e8, p.e1, p.e4, p.e9, p.e2, p.e5, p.e3, p.e6, p.e0⟩
  | 4 => ⟨p.e4, p.e8, p.e1, p.e7, p.e6, p.e0, p.e5, p.e3, p.e9, p.e2⟩
  | 5 => ⟨p.e0, p.e4, p.e5, p.e6, p.e1, p.e2, p.e3, p.e7, p.e8, p.e9⟩
  | 6 => ⟨p.e7, p.e9, p.e5, p.e2, p.e8, p.e4, p.e1, p.e6, p.e3, p.e0⟩
  | 7 => ⟨p.e5, p.e7, p.e2, p.e9, p.e4, p.e0, p.e6, p.e1, p.e8, p.e3⟩
  | _ => p

private def permPat5B2 (k : ℕ) (p : Pat5) : Pat5 :=
  match k with
  | 0 => ⟨p.e9, p.e2, p.e5, p.e7, p.e3, p.e6, p.e8, p.e0, p.e1, p.e4⟩
  | 1 => ⟨p.e2, p.e3, p.e1, p.e0, p.e9, p.e7, p.e5, p.e8, p.e6, p.e4⟩
  | 2 => ⟨p.e6, p.e9, p.e3, p.e8, p.e5, p.e0, p.e4, p.e2, p.e7, p.e1⟩
  | 3 => ⟨p.e2, p.e0, p.e1, p.e3, p.e5, p.e7, p.e9, p.e4, p.e6, p.e8⟩
  | 4 => ⟨p.e7, p.e2, p.e5, p.e9, p.e1, p.e4, p.e8, p.e0, p.e3, p.e6⟩
  | 5 => ⟨p.e6, p.e8, p.e3, p.e9, p.e4, p.e0, p.e5, p.e1, p.e7, p.e2⟩
  | 6 => ⟨p.e8, p.e9, p.e3, p.e6, p.e7, p.e1, p.e4, p.e2, p.e5, p.e0⟩
  | 7 => ⟨p.e4, p.e7, p.e1, p.e8, p.e5, p.e0, p.e6, p.e2, p.e9, p.e3⟩
  | _ => p

private def permPat5B3 (k : ℕ) (p : Pat5) : Pat5 :=
  match k with
  | 0 => ⟨p.e3, p.e8, p.e6, p.e9, p.e1, p.e0, p.e2, p.e4, p.e7, p.e5⟩
  | 1 => ⟨p.e9, p.e3, p.e6, p.e8, p.e2, p.e5, p.e7, p.e0, p.e1, p.e4⟩
  | 2 => ⟨p.e3, p.e2, p.e0, p.e1, p.e9, p.e6, p.e8, p.e5, p.e7, p.e4⟩
  | 3 => ⟨p.e5, p.e6, p.e4, p.e0, p.e9, p.e7, p.e2, p.e8, p.e3, p.e1⟩
  | 4 => ⟨p.e5, p.e9, p.e7, p.e2, p.e6, p.e4, p.e0, p.e8, p.e3, p.e1⟩
  | 5 => ⟨p.e3, p.e8, p.e9, p.e6, p.e1, p.e2, p.e0, p.e7, p.e4, p.e5⟩
  | 6 => ⟨p.e6, p.e3, p.e9, p.e8, p.e0, p.e5, p.e4, p.e2, p.e1, p.e7⟩
  | 7 => ⟨p.e6, p.e8, p.e9, p.e3, p.e4, p.e5, p.e0, p.e7, p.e1, p.e2⟩
  | _ => p

private def permPat5B4 (k : ℕ) (p : Pat5) : Pat5 :=
  match k with
  | 0 => ⟨p.e0, p.e6, p.e5, p.e4, p.e3, p.e2, p.e1, p.e9, p.e8, p.e7⟩
  | 1 => ⟨p.e2, p.e5, p.e9, p.e7, p.e0, p.e3, p.e1, p.e6, p.e4, p.e8⟩
  | 2 => ⟨p.e4, p.e5, p.e0, p.e6, p.e7, p.e1, p.e8, p.e2, p.e9, p.e3⟩
  | 3 => ⟨p.e6, p.e4, p.e5, p.e0, p.e8, p.e9, p.e3, p.e7, p.e1, p.e2⟩
  | 4 => ⟨p.e7, p.e8, p.e4, p.e1, p.e9, p.e5, p.e2, p.e6, p.e3, p.e0⟩
  | 5 => ⟨p.e4, p.e1, p.e8, p.e7, p.e0, p.e6, p.e5, p.e3, p.e2, p.e9⟩
  | 6 => ⟨p.e4, p.e0, p.e5, p.e6, p.e1, p.e7, p.e8, p.e2, p.e3, p.e9⟩
  | 7 => ⟨p.e9, p.e7, p.e5, p.e2, p.e8, p.e6, p.e3, p.e4, p.e1, p.e0⟩
  | _ => p

private def permPat5B5 (k : ℕ) (p : Pat5) : Pat5 :=
  match k with
  | 0 => ⟨p.e1, p.e2, p.e0, p.e3, p.e7, p.e4, p.e8, p.e5, p.e9, p.e6⟩
  | 1 => ⟨p.e8, p.e7, p.e1, p.e4, p.e9, p.e3, p.e6, p.e2, p.e5, p.e0⟩
  | 2 => ⟨p.e3, p.e6, p.e8, p.e9, p.e0, p.e1, p.e2, p.e4, p.e5, p.e7⟩
  | 3 => ⟨p.e8, p.e7, p.e4, p.e1, p.e9, p.e6, p.e3, p.e5, p.e2, p.e0⟩
  | 4 => ⟨p.e5, p.e9, p.e2, p.e7, p.e6, p.e0, p.e4, p.e3, p.e8, p.e1⟩
  | 5 => ⟨p.e5, p.e6, p.e0, p.e4, p.e9, p.e2, p.e7, p.e3, p.e8, p.e1⟩
  | 6 => ⟨p.e1, p.e2, p.e3, p.e0, p.e7, p.e8, p.e4, p.e9, p.e5, p.e6⟩
  | 7 => ⟨p.e4, p.e7, p.e8, p.e1, p.e5, p.e6, p.e0, p.e9, p.e2, p.e3⟩
  | _ => p

private def permPat5B6 (k : ℕ) (p : Pat5) : Pat5 :=
  match k with
  | 0 => ⟨p.e3, p.e2, p.e1, p.e0, p.e9, p.e8, p.e6, p.e7, p.e5, p.e4⟩
  | 1 => ⟨p.e7, p.e4, p.e1, p.e8, p.e5, p.e2, p.e9, p.e0, p.e6, p.e3⟩
  | 2 => ⟨p.e4, p.e6, p.e5, p.e0, p.e8, p.e7, p.e1, p.e9, p.e3, p.e2⟩
  | 3 => ⟨p.e8, p.e4, p.e7, p.e1, p.e6, p.e9, p.e3, p.e5, p.e0, p.e2⟩
  | 4 => ⟨p.e8, p.e3, p.e9, p.e6, p.e1, p.e7, p.e4, p.e2, p.e0, p.e5⟩
  | 5 => ⟨p.e7, p.e5, p.e2, p.e9, p.e4, p.e1, p.e8, p.e0, p.e6, p.e3⟩
  | 6 => ⟨p.e3, p.e6, p.e9, p.e8, p.e0, p.e2, p.e1, p.e5, p.e4, p.e7⟩
  | 7 => ⟨p.e9, p.e2, p.e7, p.e5, p.e3, p.e8, p.e6, p.e1, p.e0, p.e4⟩
  | _ => p

private lemma permPat5B0_exists (k : ℕ) (p : Pat5) :
    ∃ τ : Equiv.Perm (Fin 5), permPat5B0 k p = permPat5 τ p :=
  match k with
  | 0 => ⟨1, (permPat5_one p).symm⟩
  | 1 => permPat5_of_vp 0 2 1 3 4 (by decide)
  | 2 => permPat5_of_vp 0 1 2 4 3 (by decide)
  | 3 => permPat5_of_vp 0 1 3 2 4 (by decide)
  | 4 => permPat5_of_vp 1 0 3 2 4 (by decide)
  | 5 => permPat5_of_vp 0 3 4 1 2 (by decide)
  | 6 => permPat5_of_vp 0 2 1 4 3 (by decide)
  | 7 => permPat5_of_vp 1 2 4 0 3 (by decide)
  | _ + 8 => ⟨1, (permPat5_one p).symm⟩

private lemma permPat5B1_exists (k : ℕ) (p : Pat5) :
    ∃ τ : Equiv.Perm (Fin 5), permPat5B1 k p = permPat5 τ p :=
  match k with
  | 0 => permPat5_of_vp 3 1 0 4 2 (by decide)
  | 1 => permPat5_of_vp 1 2 3 4 0 (by decide)
  | 2 => permPat5_of_vp 1 0 2 4 3 (by decide)
  | 3 => permPat5_of_vp 2 3 4 0 1 (by decide)
  | 4 => permPat5_of_vp 2 1 4 0 3 (by decide)
  | 5 => permPat5_of_vp 1 0 2 3 4 (by decide)
  | 6 => permPat5_of_vp 3 2 4 1 0 (by decide)
  | 7 => permPat5_of_vp 3 1 2 0 4 (by decide)
  | _ + 8 => ⟨1, (permPat5_one p).symm⟩

private lemma permPat5B2_exists (k : ℕ) (p : Pat5) :
    ∃ τ : Equiv.Perm (Fin 5), permPat5B2 k p = permPat5 τ p :=
  match k with
  | 0 => permPat5_of_vp 3 4 0 1 2 (by decide)
  | 1 => permPat5_of_vp 0 3 4 2 1 (by decide)
  | 2 => permPat5_of_vp 4 1 3 0 2 (by decide)
  | 3 => permPat5_of_vp 0 3 1 2 4 (by decide)
  | 4 => permPat5_of_vp 3 2 0 1 4 (by decide)
  | 5 => permPat5_of_vp 4 1 2 0 3 (by decide)
  | 6 => permPat5_of_vp 4 2 3 0 1 (by decide)
  | 7 => permPat5_of_vp 2 1 3 0 4 (by decide)
  | _ + 8 => ⟨1, (permPat5_one p).symm⟩

private lemma permPat5B3_exists (k : ℕ) (p : Pat5) :
    ∃ τ : Equiv.Perm (Fin 5), permPat5B3 k p = permPat5 τ p :=
  match k with
  | 0 => permPat5_of_vp 4 0 2 1 3 (by decide)
  | 1 => permPat5_of_vp 4 3 0 1 2 (by decide)
  | 2 => permPat5_of_vp 0 4 3 1 2 (by decide)
  | 3 => permPat5_of_vp 1 3 4 2 0 (by decide)
  | 4 => permPat5_of_vp 3 1 4 2 0 (by decide)
  | 5 => permPat5_of_vp 4 0 2 3 1 (by decide)
  | 6 => permPat5_of_vp 4 1 0 3 2 (by decide)
  | 7 => permPat5_of_vp 4 1 2 3 0 (by decide)
  | _ + 8 => ⟨1, (permPat5_one p).symm⟩

private lemma permPat5B4_exists (k : ℕ) (p : Pat5) :
    ∃ τ : Equiv.Perm (Fin 5), permPat5B4 k p = permPat5 τ p :=
  match k with
  | 0 => permPat5_of_vp 1 0 4 3 2 (by decide)
  | 1 => permPat5_of_vp 3 0 1 4 2 (by decide)
  | 2 => permPat5_of_vp 1 2 3 0 4 (by decide)
  | 3 => permPat5_of_vp 1 4 2 3 0 (by decide)
  | 4 => permPat5_of_vp 2 3 4 1 0 (by decide)
  | 5 => permPat5_of_vp 2 1 0 4 3 (by decide)
  | 6 => permPat5_of_vp 1 2 0 3 4 (by decide)
  | 7 => permPat5_of_vp 3 4 2 1 0 (by decide)
  | _ + 8 => ⟨1, (permPat5_one p).symm⟩

private lemma permPat5B5_exists (k : ℕ) (p : Pat5) :
    ∃ τ : Equiv.Perm (Fin 5), permPat5B5 k p = permPat5 τ p :=
  match k with
  | 0 => permPat5_of_vp 0 2 3 1 4 (by decide)
  | 1 => permPat5_of_vp 2 4 3 0 1 (by decide)
  | 2 => permPat5_of_vp 4 0 1 2 3 (by decide)
  | 3 => permPat5_of_vp 2 4 3 1 0 (by decide)
  | 4 => permPat5_of_vp 3 1 4 0 2 (by decide)
  | 5 => permPat5_of_vp 1 3 4 0 2 (by decide)
  | 6 => permPat5_of_vp 0 2 3 4 1 (by decide)
  | 7 => permPat5_of_vp 2 1 3 4 0 (by decide)
  | _ + 8 => ⟨1, (permPat5_one p).symm⟩

private lemma permPat5B6_exists (k : ℕ) (p : Pat5) :
    ∃ τ : Equiv.Perm (Fin 5), permPat5B6 k p = permPat5 τ p :=
  match k with
  | 0 => permPat5_of_vp 0 4 3 2 1 (by decide)
  | 1 => permPat5_of_vp 2 3 1 0 4 (by decide)
  | 2 => permPat5_of_vp 1 2 4 3 0 (by decide)
  | 3 => permPat5_of_vp 2 4 1 3 0 (by decide)
  | 4 => permPat5_of_vp 4 2 0 3 1 (by decide)
  | 5 => permPat5_of_vp 3 2 1 0 4 (by decide)
  | 6 => permPat5_of_vp 4 0 1 3 2 (by decide)
  | 7 => permPat5_of_vp 3 4 0 2 1 (by decide)
  | _ + 8 => ⟨1, (permPat5_one p).symm⟩

/-- Bucketed direct field-extracting vertex permutation for witness index `w` (depth ≤ 8). -/
def permPat5ByW (w : ℕ) (p : Pat5) : Pat5 :=
  if w < 8 then permPat5B0 w p
  else if w < 16 then permPat5B1 (w - 8) p
  else if w < 24 then permPat5B2 (w - 16) p
  else if w < 32 then permPat5B3 (w - 24) p
  else if w < 40 then permPat5B4 (w - 32) p
  else if w < 48 then permPat5B5 (w - 40) p
  else permPat5B6 (w - 48) p

lemma permPat5ByW_exists (w : ℕ) (p : Pat5) :
    ∃ τ : Equiv.Perm (Fin 5), permPat5ByW w p = permPat5 τ p := by
  unfold permPat5ByW
  split_ifs
  · exact permPat5B0_exists w p
  · exact permPat5B1_exists (w - 8) p
  · exact permPat5B2_exists (w - 16) p
  · exact permPat5B3_exists (w - 24) p
  · exact permPat5B4_exists (w - 32) p
  · exact permPat5B5_exists (w - 40) p
  · exact permPat5B6_exists (w - 48) p

/-- Chunked witness stream (chunks of ≤ 64 entries so elaboration never hits `maxRecDepth`). -/
abbrev WStream := List (List ℕ)

def popW : WStream → Option (ℕ × WStream)
  | [] => none
  | [] :: rest => popW rest
  | (w :: ws) :: rest => some (w, ws :: rest)

def forallLtW (bound : ℕ) (f : ℕ → WStream → Option WStream) (ws : WStream) : Option WStream :=
  match bound with
  | 0 => some ws
  | k + 1 =>
      match f k ws with
      | none => none
      | some ws' => forallLtW k f ws'

lemma of_forallLtW {bound : ℕ} {f : ℕ → WStream → Option WStream} {ws0 ws1 : WStream}
    (h : forallLtW bound f ws0 = some ws1) :
    ∀ c < bound, ∃ wsA wsB, f c wsA = some wsB := by
  induction bound generalizing ws0 with
  | zero => intro c hc; omega
  | succ k ih =>
      simp only [forallLtW] at h
      cases hf : f k ws0 with
      | none => rw [hf] at h; cases h
      | some ws' =>
          rw [hf] at h
          intro c hc
          rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
          · exact ih h c hlt
          · exact ⟨ws0, ws', hf⟩

def checkRGSWitnessPrefix (m : ℕ) (tree : Pat5Tree) (e0 e1 e2 e3 mx3 c0 : ℕ)
    (ws : WStream) : Option WStream :=
  forallLtW (min m (mx3 + 2)) (fun e4 ws =>
    let mx4 := max mx3 e4
    forallLtW (min m (mx4 + 2)) (fun e5 ws =>
      let mx5 := max mx4 e5
      forallLtW (min m (mx5 + 2)) (fun e6 ws =>
        if !(c0 ≤ profileCode4 e0 e4 e5 e6) then some ws else
        let mx6 := max mx5 e6
        forallLtW (min m (mx6 + 2)) (fun e7 ws =>
          let mx7 := max mx6 e7
          forallLtW (min m (mx7 + 2)) (fun e8 ws =>
            if !(c0 ≤ profileCode4 e1 e4 e7 e8) then some ws else
            let mx8 := max mx7 e8
            forallLtW (min m (mx8 + 2)) (fun e9 ws =>
              if !(c0 ≤ profileCode4 e2 e5 e7 e9) || !(c0 ≤ profileCode4 e3 e6 e8 e9) then some ws else
              let p : Pat5 := ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
              match popW ws with
              | none => none
              | some (w, ws') =>
                  if w == 0 then
                    if tree.mem p then some ws' else none
                  else
                    if fastRgs5Lt (permPat5ByW w p) p then some ws' else none) ws) ws) ws) ws) ws) ws

def checkRGSWitness (m : ℕ) (tree : Pat5Tree) (ws0 ws1 ws2 ws3 ws4 : WStream) : Bool :=
  (checkRGSWitnessPrefix m tree 0 0 0 0 0 0 ws0).isSome &&
  (checkRGSWitnessPrefix m tree 0 0 0 1 1 1 ws1).isSome &&
  (checkRGSWitnessPrefix m tree 0 0 1 1 1 2 ws2).isSome &&
  (checkRGSWitnessPrefix m tree 0 0 1 2 2 3 ws3).isSome &&
  (checkRGSWitnessPrefix m tree 0 1 2 3 3 4 ws4).isSome

/-- Soundness of `checkRGSWitness`: proves EVERY valid $S_5$-minimal RGS with `< m` colors
belongs to `tree`! -/
theorem mem_of_checkRGSWitness {m : ℕ} {tree : Pat5Tree} {ws0 ws1 ws2 ws3 ws4 : WStream}
    (hcheck : checkRGSWitness m tree ws0 ws1 ws2 ws3 ws4 = true)
    (p : Pat5) (hval : p.Valid m) (hrgs : p.IsRGS) (hmin : p.IsS5Min) :
    tree.Mem p := by
  rcases isS5Min_prefix_and_degProfile hrgs hmin with ⟨hpre, hdeg⟩
  unfold degProfileOk at hdeg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdeg
  rcases hdeg with ⟨⟨⟨hd1, hd2⟩, hd3⟩, hd4⟩
  unfold checkRGSWitness at hcheck
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨r0, hc0⟩, ⟨r1, hc1⟩⟩, ⟨r2, hc2⟩⟩, ⟨r3, hc3⟩⟩, ⟨r4, hc4⟩⟩
  rcases hval with ⟨_, _, _, _, hv4, hv5, hv6, hv7, hv8, hv9⟩
  rcases hrgs with ⟨_, _, _, _, hr4, hr5, hr6, hr7, hr8, hr9⟩
  have hfinish : ∀ (e0 e1 e2 e3 mx3 c0 : ℕ) (ws r : WStream),
      p.e0 = e0 → p.e1 = e1 → p.e2 = e2 → p.e3 = e3 →
      max (max (max 0 p.e1) p.e2) p.e3 = mx3 →
      profileCode4 e0 e1 e2 e3 = c0 →
      checkRGSWitnessPrefix m tree e0 e1 e2 e3 mx3 c0 ws = some r →
      tree.Mem p := by
    intro e0 e1 e2 e3 mx3 c0 ws r he0 he1 he2 he3 hmx3 hc0_eq hcp
    rcases of_forallLtW hcp p.e4 (by omega) with ⟨_, _, h4⟩
    rcases of_forallLtW h4 p.e5 (by omega) with ⟨_, _, h5⟩
    rcases of_forallLtW h5 p.e6 (by omega) with ⟨_, _, h6⟩
    have hle1 : c0 ≤ profileCode4 e0 p.e4 p.e5 p.e6 := by rw [← hc0_eq, ← he0, ← he1, ← he2, ← he3]; exact hd1
    simp only [hle1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h6
    rcases of_forallLtW h6 p.e7 (by omega) with ⟨_, _, h7⟩
    rcases of_forallLtW h7 p.e8 (by omega) with ⟨_, _, h8⟩
    have hle2 : c0 ≤ profileCode4 e1 p.e4 p.e7 p.e8 := by rw [← hc0_eq, ← he0, ← he1, ← he2, ← he3]; exact hd2
    simp only [hle2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h8
    rcases of_forallLtW h8 p.e9 (by omega) with ⟨wsA, wsB, h9⟩
    have hle3 : c0 ≤ profileCode4 e2 p.e5 p.e7 p.e9 := by rw [← hc0_eq, ← he0, ← he1, ← he2, ← he3]; exact hd3
    have hle4 : c0 ≤ profileCode4 e3 p.e6 p.e8 p.e9 := by rw [← hc0_eq, ← he0, ← he1, ← he2, ← he3]; exact hd4
    simp only [hle3, hle4, decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h9
    have hp_eq : (⟨e0, e1, e2, e3, p.e4, p.e5, p.e6, p.e7, p.e8, p.e9⟩ : Pat5) = p := by
      cases p; simp only at he0 he1 he2 he3; subst he0 he1 he2 he3; rfl
    rw [hp_eq] at h9
    cases hpop : popW wsA with
    | none => rw [hpop] at h9; cases h9
    | some ww =>
        rcases ww with ⟨w, ws'⟩
        rw [hpop] at h9
        dsimp only at h9
        by_cases hw0 : (w == 0) = true
        · simp only [hw0, ↓reduceIte] at h9
          by_cases hm : tree.mem p = true
          · exact Pat5Tree.mem_sound hm
          · simp [hm] at h9
        · simp only [hw0, Bool.false_eq_true, ↓reduceIte] at h9
          by_cases hlt : fastRgs5Lt (permPat5ByW w p) p = true
          · rw [fastRgs5Lt_eq] at hlt
            rcases permPat5ByW_exists w p with ⟨τ, hτ⟩
            rw [hτ, hmin τ] at hlt
            cases hlt
          · simp [hlt] at h9
  rcases hpre with h | h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;> rcases h with ⟨h0, h1, h2, h3⟩
  · exact hfinish 0 0 0 0 0 0 ws0 r0 h0 h1 h2 h3 (by simp [h1, h2, h3]) rfl hc0
  · exact hfinish 0 0 0 1 1 1 ws1 r1 h0 h1 h2 h3 (by simp [h1, h2, h3]) rfl hc1
  · exact hfinish 0 0 1 1 1 2 ws2 r2 h0 h1 h2 h3 (by simp [h1, h2, h3]) rfl hc2
  · exact hfinish 0 0 1 2 2 3 ws3 r3 h0 h1 h2 h3 (by simp [h1, h2, h3]) rfl hc3
  · exact hfinish 0 1 2 3 3 4 ws4 r4 h0 h1 h2 h3 (by simp [h1, h2, h3]) rfl hc4

/-! ### Section 4: Bell-203 Row-Trie `YRowFn` & Single-Pass `balAB20Fast` -/

structure Vec7 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α

def Vec7.get {α : Type} (v : Vec7 α) : ℕ → α
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | 3 => v.v3
  | 4 => v.v4
  | 5 => v.v5
  | _ => v.v6

abbrev YRowFn := ℕ → ℕ → ℕ → ℕ → ℕ → Option (Vec7 ℤ)

def evalYRow (yRow : YRowFn) (r1 r2 r3 r4 r5 r6 : ℕ) : ℤ :=
  match yRow r1 r2 r3 r4 r5 with
  | none => 0
  | some v => v.get r6

def yWOfRow (yRow : YRowFn) (q : Pat7) : ℤ :=
  evalYRow yRow q.a1 q.a2 q.a3 q.a4 q.a5 q.a6

/-- Checks $S_3$-invariance of `yRow` on all $B_7 = 877$ RGS7 tuples (~0.15s in kernel). -/
def checkYRowS3 (yRow : YRowFn) : Bool :=
  forallLt 2 fun a1 =>
    forallLt (a1 + 2) fun a2 =>
      let m2 := max a1 a2
      forallLt (m2 + 2) fun a3 =>
        let m3 := max m2 a3
        forallLt (m3 + 2) fun a4 =>
          let m4 := max m3 a4
          forallLt (m4 + 2) fun a5 =>
            let m5 := max m4 a5
            forallLt (m5 + 2) fun a6 =>
              let v := evalYRow yRow a1 a2 a3 a4 a5 a6
              let q1 := fastRgs7 0 a2 a1 a4 a3 a5 a6
              let q2 := fastRgs7 a1 0 a2 a3 a5 a4 a6
              (evalYRow yRow q1.a1 q1.a2 q1.a3 q1.a4 q1.a5 q1.a6 == v) &&
              (evalYRow yRow q2.a1 q2.a2 q2.a3 q2.a4 q2.a5 q2.a6 == v)

private lemma yWOfRow_rgs_swap (yRow : YRowFn) (hS3 : checkYRowS3 yRow = true) :
    (∀ a0 a1 a2 a3 a4 a5 k,
      yWOfRow yRow (rgsPat7 a0 a2 a1 a4 a3 a5 k) = yWOfRow yRow (rgsPat7 a0 a1 a2 a3 a4 a5 k)) ∧
    (∀ a0 a1 a2 a3 a4 a5 k,
      yWOfRow yRow (rgsPat7 a1 a0 a2 a3 a5 a4 k) = yWOfRow yRow (rgsPat7 a0 a1 a2 a3 a4 a5 k)) := by
  have hbase : ∀ a0 a1 a2 a3 a4 a5 k,
      yWOfRow yRow (rgsPat7 a0 a2 a1 a4 a3 a5 k) = yWOfRow yRow (rgsPat7 a0 a1 a2 a3 a4 a5 k) ∧
      yWOfRow yRow (rgsPat7 a1 a0 a2 a3 a5 a4 k) = yWOfRow yRow (rgsPat7 a0 a1 a2 a3 a4 a5 k) := by
    intro a0 a1 a2 a3 a4 a5 k
    let xs := [a0, a1, a2, a3, a4, a5, k]
    let M := max a0 (max a1 (max a2 (max a3 (max a4 (max a5 k))))) + 1
    have hval : ∀ a ∈ xs, a < M := by
      intro a ha
      simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases exists_perm_rgsList xs hval with ⟨σ, hσ⟩
    let r := rgsPat7 a0 a1 a2 a3 a4 a5 k
    have hr_list : rgsList xs = [r.a0, r.a1, r.a2, r.a3, r.a4, r.a5, r.a6] := by
      have h7 := rgsList_7 a0 a1 a2 a3 a4 a5 k
      dsimp only [r, rgsPat7, xs]
      rw [h7]
    have hmap : [permFun σ a0, permFun σ a1, permFun σ a2, permFun σ a3, permFun σ a4, permFun σ a5, permFun σ k] =
        [r.a0, r.a1, r.a2, r.a3, r.a4, r.a5, r.a6] := by
      rw [← hr_list, ← hσ]; rfl
    simp only [List.cons.injEq, and_true] at hmap
    rcases hmap with ⟨f0, f1, f2, f3, f4, f5, f6⟩
    rcases rgsPat7_bounds a0 a1 a2 a3 a4 a5 k with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6⟩
    have h1 := of_forallLt hS3 r.a1 hb1
    have h2 := of_forallLt h1 r.a2 hb2
    have h3 := of_forallLt h2 r.a3 hb3
    have h4 := of_forallLt h3 r.a4 hb4
    have h5 := of_forallLt h4 r.a5 hb5
    have h6 := of_forallLt h5 r.a6 hb6
    simp only [Bool.and_eq_true, beq_iff_eq] at h6
    have hinj := permFun_injective σ
    have heq1 : rgsPat7 a0 a2 a1 a4 a3 a5 k = fastRgs7 0 r.a2 r.a1 r.a4 r.a3 r.a5 r.a6 := by
      rw [← rgsPat7_map_inj hinj, f0, f1, f2, f3, f4, f5, f6, hb0, fastRgs7_eq_rgsPat7]
    have heq2 : rgsPat7 a1 a0 a2 a3 a5 a4 k = fastRgs7 r.a1 0 r.a2 r.a3 r.a5 r.a4 r.a6 := by
      rw [← rgsPat7_map_inj hinj, f0, f1, f2, f3, f4, f5, f6, hb0, fastRgs7_eq_rgsPat7]
    constructor
    · rw [heq1]; exact h6.1
    · rw [heq2]; exact h6.2
  exact ⟨fun a0 a1 a2 a3 a4 a5 k => (hbase a0 a1 a2 a3 a4 a5 k).1,
         fun a0 a1 a2 a3 a4 a5 k => (hbase a0 a1 a2 a3 a4 a5 k).2⟩

private lemma Pat7.min2_eq_or (a b : Pat7) : Pat7.min2 a b = a ∨ Pat7.min2 a b = b := by
  unfold Pat7.min2; split_ifs <;> simp

lemma yWOfRow_canonR4_eq (yRow : YRowFn) (hS3 : checkYRowS3 yRow = true)
    (a0 a1 a2 a3 a4 a5 k : ℕ) :
    yWOfRow yRow (canonR4 a0 a1 a2 a3 a4 a5 k) = yWOfRow yRow (fastRgs7 a0 a1 a2 a3 a4 a5 k) := by
  rcases yWOfRow_rgs_swap yRow hS3 with ⟨hs23, hs12⟩
  rw [fastRgs7_eq_rgsPat7]
  unfold canonR4
  set t0 := rgsPat7 a0 a1 a2 a3 a4 a5 k
  set t1 := rgsPat7 a0 a2 a1 a4 a3 a5 k
  set t2 := rgsPat7 a1 a0 a2 a3 a5 a4 k
  set t3 := rgsPat7 a1 a2 a0 a5 a3 a4 k
  set t4 := rgsPat7 a2 a0 a1 a4 a5 a3 k
  set t5 := rgsPat7 a2 a1 a0 a5 a4 a3 k
  have h1 : yWOfRow yRow t1 = yWOfRow yRow t0 := hs23 a0 a1 a2 a3 a4 a5 k
  have h2 : yWOfRow yRow t2 = yWOfRow yRow t0 := hs12 a0 a1 a2 a3 a4 a5 k
  have h3 : yWOfRow yRow t3 = yWOfRow yRow t0 := (hs23 a1 a0 a2 a3 a5 a4 k).trans h2
  have h4 : yWOfRow yRow t4 = yWOfRow yRow t0 := (hs12 a0 a2 a1 a4 a3 a5 k).trans h1
  have h5 : yWOfRow yRow t5 = yWOfRow yRow t0 := (hs23 a2 a0 a1 a4 a5 a3 k).trans h4
  have hmin : ∀ x y : Pat7, yWOfRow yRow x = yWOfRow yRow t0 → yWOfRow yRow y = yWOfRow yRow t0 →
      yWOfRow yRow (Pat7.min2 x y) = yWOfRow yRow t0 := by
    intro x y hx hy
    rcases Pat7.min2_eq_or x y with h | h <;> rw [h] <;> assumption
  exact hmin _ _ (hmin _ _ (hmin _ _ rfl h1) (hmin _ _ h2 h3)) (hmin _ _ h4 h5)

def balABLoop (mZ : ℤ) (a0 a1 a2 a3 a4 a5 ce c1 c2 c3 c4 c5 n6 : ℕ)
    (v : Vec7 ℤ) : ℕ → ℤ → ℤ → ℤ × ℤ
  | 0, accA, accB => (accA, accB)
  | k + 1, accA, accB =>
      let c6 :=
        if k == a0 then 0
        else if k == a1 then c1
        else if k == a2 then c2
        else if k == a3 then c3
        else if k == a4 then c4
        else if k == a5 then c5
        else n6
      let yv := v.get c6
      if yv == 0 then balABLoop mZ a0 a1 a2 a3 a4 a5 ce c1 c2 c3 c4 c5 n6 v k accA accB
      else
        let dA : ℤ := if ce == k then mZ - 1 else -1
        let deg : ℤ := (if a0 == k then 1 else 0) + (if a1 == k then 1 else 0) + (if a2 == k then 1 else 0)
        balABLoop mZ a0 a1 a2 a3 a4 a5 ce c1 c2 c3 c4 c5 n6 v k
          (accA + yv * dA) (accB + yv * (3 - mZ * deg))

def balABOneStep (m : ℕ) (mZ : ℤ) (yRow : YRowFn)
    (a0 a1 a2 a3 a4 a5 ce : ℕ) (acc : ℤ × ℤ) : ℤ × ℤ :=
  let c1 := if a1 == a0 then 0 else 1
  let n2 := if c1 == 1 then 2 else 1
  let c2 := if a2 == a0 then 0 else if a2 == a1 then c1 else n2
  let n3 := if c2 == n2 then n2 + 1 else n2
  let c3 := if a3 == a0 then 0 else if a3 == a1 then c1 else if a3 == a2 then c2 else n3
  let n4 := if c3 == n3 then n3 + 1 else n3
  let c4 := if a4 == a0 then 0 else if a4 == a1 then c1 else if a4 == a2 then c2 else if a4 == a3 then c3 else n4
  let n5 := if c4 == n4 then n4 + 1 else n4
  let c5 := if a5 == a0 then 0 else if a5 == a1 then c1 else if a5 == a2 then c2 else if a5 == a3 then c3 else if a5 == a4 then c4 else n5
  match yRow c1 c2 c3 c4 c5 with
  | none => acc
  | some v =>
      let n6 := if c5 == n5 then n5 + 1 else n5
      balABLoop mZ a0 a1 a2 a3 a4 a5 ce c1 c2 c3 c4 c5 n6 v m acc.1 acc.2

/-- Single-pass combined `(balA20, balB20)` evaluator using direct `Pat5` fields and `YRowFn`. -/
def balAB20Fast (m : ℕ) (yRow : YRowFn) (p : Pat5) : ℤ × ℤ :=
  let mZ : ℤ := (m : ℤ)
  let s0 := balABOneStep m mZ yRow p.e4 p.e5 p.e6 p.e7 p.e8 p.e9 p.e0 (0, 0)
  let s1 := balABOneStep m mZ yRow p.e4 p.e7 p.e8 p.e5 p.e6 p.e9 p.e1 s0
  let s2 := balABOneStep m mZ yRow p.e5 p.e7 p.e9 p.e4 p.e6 p.e8 p.e2 s1
  let s3 := balABOneStep m mZ yRow p.e6 p.e8 p.e9 p.e4 p.e5 p.e7 p.e3 s2
  let s4 := balABOneStep m mZ yRow p.e1 p.e2 p.e3 p.e7 p.e8 p.e9 p.e0 s3
  let s5 := balABOneStep m mZ yRow p.e1 p.e7 p.e8 p.e2 p.e3 p.e9 p.e4 s4
  let s6 := balABOneStep m mZ yRow p.e2 p.e7 p.e9 p.e1 p.e3 p.e8 p.e5 s5
  let s7 := balABOneStep m mZ yRow p.e3 p.e8 p.e9 p.e1 p.e2 p.e7 p.e6 s6
  let s8 := balABOneStep m mZ yRow p.e0 p.e2 p.e3 p.e5 p.e6 p.e9 p.e1 s7
  let s9 := balABOneStep m mZ yRow p.e0 p.e5 p.e6 p.e2 p.e3 p.e9 p.e4 s8
  let s10 := balABOneStep m mZ yRow p.e2 p.e5 p.e9 p.e0 p.e3 p.e6 p.e7 s9
  let s11 := balABOneStep m mZ yRow p.e3 p.e6 p.e9 p.e0 p.e2 p.e5 p.e8 s10
  let s12 := balABOneStep m mZ yRow p.e0 p.e1 p.e3 p.e4 p.e6 p.e8 p.e2 s11
  let s13 := balABOneStep m mZ yRow p.e0 p.e4 p.e6 p.e1 p.e3 p.e8 p.e5 s12
  let s14 := balABOneStep m mZ yRow p.e1 p.e4 p.e8 p.e0 p.e3 p.e6 p.e7 s13
  let s15 := balABOneStep m mZ yRow p.e3 p.e6 p.e8 p.e0 p.e1 p.e4 p.e9 s14
  let s16 := balABOneStep m mZ yRow p.e0 p.e1 p.e2 p.e4 p.e5 p.e7 p.e3 s15
  let s17 := balABOneStep m mZ yRow p.e0 p.e4 p.e5 p.e1 p.e2 p.e7 p.e6 s16
  let s18 := balABOneStep m mZ yRow p.e1 p.e4 p.e7 p.e0 p.e2 p.e5 p.e8 s17
  let s19 := balABOneStep m mZ yRow p.e2 p.e5 p.e7 p.e0 p.e1 p.e4 p.e9 s18
  s19

private lemma sumLoop_zero_fn : ∀ (k : ℕ) (acc : ℤ), sumLoop (fun _ => 0) k acc = acc
  | 0, _ => rfl
  | k + 1, acc => by simp only [sumLoop, add_zero]; exact sumLoop_zero_fn k acc

private lemma balABOneStep_eq (m : ℕ) (yRow : YRowFn) (hS3 : checkYRowS3 yRow = true)
    (p : Pat5) (v0 v1 v2 v3 v4 : Fin 5) (acc : ℤ × ℤ) :
    balABOneStep m (m : ℤ) yRow
      (p.edge v0 v1) (p.edge v0 v2) (p.edge v0 v3)
      (p.edge v1 v2) (p.edge v1 v3) (p.edge v2 v3) (p.edge v0 v4) acc =
    (balA20Step m (yWOfRow yRow) p (v0, v1, v2, v3, v4) acc.1,
     balB20Step m (yWOfRow yRow) p (v0, v1, v2, v3, v4) acc.2) := by
  unfold balABOneStep balA20Step balB20Step
  dsimp only
  set a0 := p.edge v0 v1; set a1 := p.edge v0 v2; set a2 := p.edge v0 v3
  set a3 := p.edge v1 v2; set a4 := p.edge v1 v3; set a5 := p.edge v2 v3; set ce := p.edge v0 v4
  set c1 := if a1 == a0 then 0 else 1
  set n2 := if c1 == 1 then 2 else 1
  set c2 := if a2 == a0 then 0 else if a2 == a1 then c1 else n2
  set n3 := if c2 == n2 then n2 + 1 else n2
  set c3 := if a3 == a0 then 0 else if a3 == a1 then c1 else if a3 == a2 then c2 else n3
  set n4 := if c3 == n3 then n3 + 1 else n3
  set c4 := if a4 == a0 then 0 else if a4 == a1 then c1 else if a4 == a2 then c2 else if a4 == a3 then c3 else n4
  set n5 := if c4 == n4 then n4 + 1 else n4
  set c5 := if a5 == a0 then 0 else if a5 == a1 then c1 else if a5 == a2 then c2 else if a5 == a3 then c3 else if a5 == a4 then c4 else n5
  set n6 := if c5 == n5 then n5 + 1 else n5
  have hyk : ∀ k : ℕ, yWOfRow yRow (canonR4 a0 a1 a2 a3 a4 a5 k) =
      match yRow c1 c2 c3 c4 c5 with
      | none => 0
      | some v =>
          v.get (if k == a0 then 0 else if k == a1 then c1 else if k == a2 then c2
                 else if k == a3 then c3 else if k == a4 then c4 else if k == a5 then c5 else n6) := by
    intro k
    rw [yWOfRow_canonR4_eq yRow hS3]; rfl
  simp only [hyk]
  cases hrow : yRow c1 c2 c3 c4 c5 with
  | none =>
      simp only [beq_self_eq_true, ↓reduceIte, sumLoop_zero_fn]
  | some v =>
      dsimp only
      have hloop : ∀ (j : ℕ) (aA aB : ℤ),
          balABLoop (m : ℤ) a0 a1 a2 a3 a4 a5 ce c1 c2 c3 c4 c5 n6 v j aA aB =
          (sumLoop (fun k =>
            let yv := v.get (if k == a0 then 0 else if k == a1 then c1 else if k == a2 then c2
                             else if k == a3 then c3 else if k == a4 then c4 else if k == a5 then c5 else n6)
            if yv == 0 then 0 else yv * (if ce == k then (m : ℤ) - 1 else -1)) j aA,
           sumLoop (fun k =>
            let yv := v.get (if k == a0 then 0 else if k == a1 then c1 else if k == a2 then c2
                             else if k == a3 then c3 else if k == a4 then c4 else if k == a5 then c5 else n6)
            let deg : ℤ := (if a0 == k then 1 else 0) + (if a1 == k then 1 else 0) + (if a2 == k then 1 else 0)
            if yv == 0 then 0 else yv * (3 - (m : ℤ) * deg)) j aB) := by
        intro j
        induction j with
        | zero => intro aA aB; rfl
        | succ k ih =>
            intro aA aB
            simp only [balABLoop, sumLoop]
            set yv := v.get (if k == a0 then 0 else if k == a1 then c1 else if k == a2 then c2
                             else if k == a3 then c3 else if k == a4 then c4 else if k == a5 then c5 else n6)
            by_cases hz : (yv == 0) = true
            · simp only [hz, ↓reduceIte, add_zero]; exact ih aA aB
            · simp only [hz, Bool.false_eq_true, ↓reduceIte]; exact ih _ _
      exact hloop m acc.1 acc.2

private lemma pairs20_eq :
    pairs20 = [(1,2,3,4,0), (2,1,3,4,0), (3,1,2,4,0), (4,1,2,3,0), (0,2,3,4,1), (2,0,3,4,1), (3,0,2,4,1), (4,0,2,3,1), (0,1,3,4,2), (1,0,3,4,2), (3,0,1,4,2), (4,0,1,3,2), (0,1,2,4,3), (1,0,2,4,3), (2,0,1,4,3), (4,0,1,2,3), (0,1,2,3,4), (1,0,2,3,4), (2,0,1,3,4), (3,0,1,2,4)] := by
  decide +kernel

lemma balAB20Fast_eq (m : ℕ) (yRow : YRowFn) (hS3 : checkYRowS3 yRow = true) (p : Pat5) :
    balAB20Fast m yRow p = (balA20Fast m (yWOfRow yRow) p, balB20Fast m (yWOfRow yRow) p) := by
  unfold balAB20Fast balA20Fast balB20Fast
  dsimp only
  rw [pairs20_eq]
  simp only [List.foldl_cons, List.foldl_nil]
  let mZ : ℤ := (m : ℤ)
  set s0 := balABOneStep m mZ yRow p.e4 p.e5 p.e6 p.e7 p.e8 p.e9 p.e0 (0, 0)
  set s1 := balABOneStep m mZ yRow p.e4 p.e7 p.e8 p.e5 p.e6 p.e9 p.e1 s0
  set s2 := balABOneStep m mZ yRow p.e5 p.e7 p.e9 p.e4 p.e6 p.e8 p.e2 s1
  set s3 := balABOneStep m mZ yRow p.e6 p.e8 p.e9 p.e4 p.e5 p.e7 p.e3 s2
  set s4 := balABOneStep m mZ yRow p.e1 p.e2 p.e3 p.e7 p.e8 p.e9 p.e0 s3
  set s5 := balABOneStep m mZ yRow p.e1 p.e7 p.e8 p.e2 p.e3 p.e9 p.e4 s4
  set s6 := balABOneStep m mZ yRow p.e2 p.e7 p.e9 p.e1 p.e3 p.e8 p.e5 s5
  set s7 := balABOneStep m mZ yRow p.e3 p.e8 p.e9 p.e1 p.e2 p.e7 p.e6 s6
  set s8 := balABOneStep m mZ yRow p.e0 p.e2 p.e3 p.e5 p.e6 p.e9 p.e1 s7
  set s9 := balABOneStep m mZ yRow p.e0 p.e5 p.e6 p.e2 p.e3 p.e9 p.e4 s8
  set s10 := balABOneStep m mZ yRow p.e2 p.e5 p.e9 p.e0 p.e3 p.e6 p.e7 s9
  set s11 := balABOneStep m mZ yRow p.e3 p.e6 p.e9 p.e0 p.e2 p.e5 p.e8 s10
  set s12 := balABOneStep m mZ yRow p.e0 p.e1 p.e3 p.e4 p.e6 p.e8 p.e2 s11
  set s13 := balABOneStep m mZ yRow p.e0 p.e4 p.e6 p.e1 p.e3 p.e8 p.e5 s12
  set s14 := balABOneStep m mZ yRow p.e1 p.e4 p.e8 p.e0 p.e3 p.e6 p.e7 s13
  set s15 := balABOneStep m mZ yRow p.e3 p.e6 p.e8 p.e0 p.e1 p.e4 p.e9 s14
  set s16 := balABOneStep m mZ yRow p.e0 p.e1 p.e2 p.e4 p.e5 p.e7 p.e3 s15
  set s17 := balABOneStep m mZ yRow p.e0 p.e4 p.e5 p.e1 p.e2 p.e7 p.e6 s16
  set s18 := balABOneStep m mZ yRow p.e1 p.e4 p.e7 p.e0 p.e2 p.e5 p.e8 s17
  set s19 := balABOneStep m mZ yRow p.e2 p.e5 p.e7 p.e0 p.e1 p.e4 p.e9 s18
  change s19 = _
  have hs0 : s0 =
      (balA20Step m (yWOfRow yRow) p (1,2,3,4,0) 0,
       balB20Step m (yWOfRow yRow) p (1,2,3,4,0) 0) :=
    balABOneStep_eq m yRow hS3 p 1 2 3 4 0 (0, 0)
  have hs1 : s1 =
      (balA20Step m (yWOfRow yRow) p (2,1,3,4,0) s0.1,
       balB20Step m (yWOfRow yRow) p (2,1,3,4,0) s0.2) :=
    balABOneStep_eq m yRow hS3 p 2 1 3 4 0 s0
  have hs2 : s2 =
      (balA20Step m (yWOfRow yRow) p (3,1,2,4,0) s1.1,
       balB20Step m (yWOfRow yRow) p (3,1,2,4,0) s1.2) :=
    balABOneStep_eq m yRow hS3 p 3 1 2 4 0 s1
  have hs3 : s3 =
      (balA20Step m (yWOfRow yRow) p (4,1,2,3,0) s2.1,
       balB20Step m (yWOfRow yRow) p (4,1,2,3,0) s2.2) :=
    balABOneStep_eq m yRow hS3 p 4 1 2 3 0 s2
  have hs4 : s4 =
      (balA20Step m (yWOfRow yRow) p (0,2,3,4,1) s3.1,
       balB20Step m (yWOfRow yRow) p (0,2,3,4,1) s3.2) :=
    balABOneStep_eq m yRow hS3 p 0 2 3 4 1 s3
  have hs5 : s5 =
      (balA20Step m (yWOfRow yRow) p (2,0,3,4,1) s4.1,
       balB20Step m (yWOfRow yRow) p (2,0,3,4,1) s4.2) :=
    balABOneStep_eq m yRow hS3 p 2 0 3 4 1 s4
  have hs6 : s6 =
      (balA20Step m (yWOfRow yRow) p (3,0,2,4,1) s5.1,
       balB20Step m (yWOfRow yRow) p (3,0,2,4,1) s5.2) :=
    balABOneStep_eq m yRow hS3 p 3 0 2 4 1 s5
  have hs7 : s7 =
      (balA20Step m (yWOfRow yRow) p (4,0,2,3,1) s6.1,
       balB20Step m (yWOfRow yRow) p (4,0,2,3,1) s6.2) :=
    balABOneStep_eq m yRow hS3 p 4 0 2 3 1 s6
  have hs8 : s8 =
      (balA20Step m (yWOfRow yRow) p (0,1,3,4,2) s7.1,
       balB20Step m (yWOfRow yRow) p (0,1,3,4,2) s7.2) :=
    balABOneStep_eq m yRow hS3 p 0 1 3 4 2 s7
  have hs9 : s9 =
      (balA20Step m (yWOfRow yRow) p (1,0,3,4,2) s8.1,
       balB20Step m (yWOfRow yRow) p (1,0,3,4,2) s8.2) :=
    balABOneStep_eq m yRow hS3 p 1 0 3 4 2 s8
  have hs10 : s10 =
      (balA20Step m (yWOfRow yRow) p (3,0,1,4,2) s9.1,
       balB20Step m (yWOfRow yRow) p (3,0,1,4,2) s9.2) :=
    balABOneStep_eq m yRow hS3 p 3 0 1 4 2 s9
  have hs11 : s11 =
      (balA20Step m (yWOfRow yRow) p (4,0,1,3,2) s10.1,
       balB20Step m (yWOfRow yRow) p (4,0,1,3,2) s10.2) :=
    balABOneStep_eq m yRow hS3 p 4 0 1 3 2 s10
  have hs12 : s12 =
      (balA20Step m (yWOfRow yRow) p (0,1,2,4,3) s11.1,
       balB20Step m (yWOfRow yRow) p (0,1,2,4,3) s11.2) :=
    balABOneStep_eq m yRow hS3 p 0 1 2 4 3 s11
  have hs13 : s13 =
      (balA20Step m (yWOfRow yRow) p (1,0,2,4,3) s12.1,
       balB20Step m (yWOfRow yRow) p (1,0,2,4,3) s12.2) :=
    balABOneStep_eq m yRow hS3 p 1 0 2 4 3 s12
  have hs14 : s14 =
      (balA20Step m (yWOfRow yRow) p (2,0,1,4,3) s13.1,
       balB20Step m (yWOfRow yRow) p (2,0,1,4,3) s13.2) :=
    balABOneStep_eq m yRow hS3 p 2 0 1 4 3 s13
  have hs15 : s15 =
      (balA20Step m (yWOfRow yRow) p (4,0,1,2,3) s14.1,
       balB20Step m (yWOfRow yRow) p (4,0,1,2,3) s14.2) :=
    balABOneStep_eq m yRow hS3 p 4 0 1 2 3 s14
  have hs16 : s16 =
      (balA20Step m (yWOfRow yRow) p (0,1,2,3,4) s15.1,
       balB20Step m (yWOfRow yRow) p (0,1,2,3,4) s15.2) :=
    balABOneStep_eq m yRow hS3 p 0 1 2 3 4 s15
  have hs17 : s17 =
      (balA20Step m (yWOfRow yRow) p (1,0,2,3,4) s16.1,
       balB20Step m (yWOfRow yRow) p (1,0,2,3,4) s16.2) :=
    balABOneStep_eq m yRow hS3 p 1 0 2 3 4 s16
  have hs18 : s18 =
      (balA20Step m (yWOfRow yRow) p (2,0,1,3,4) s17.1,
       balB20Step m (yWOfRow yRow) p (2,0,1,3,4) s17.2) :=
    balABOneStep_eq m yRow hS3 p 2 0 1 3 4 s17
  have hs19 : s19 =
      (balA20Step m (yWOfRow yRow) p (3,0,1,2,4) s18.1,
       balB20Step m (yWOfRow yRow) p (3,0,1,2,4) s18.2) :=
    balABOneStep_eq m yRow hS3 p 3 0 1 2 4 s18
  rw [hs19, hs18, hs17, hs16, hs15, hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1, hs0]

/-! ### Section 5: Fused 10-Triangle `Vec5` Multi-Cut `rain` Evaluator (`rainEvalPack`) -/

structure Vec5 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α

def Vec5.get {α : Type} (v : Vec5 α) : ℕ → α
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | 3 => v.v3
  | _ => v.v4

def Vec5.all {α : Type} (f : α → Bool) (v : Vec5 α) : Bool :=
  f v.v0 && f v.v1 && f v.v2 && f v.v3 && f v.v4

lemma Vec5.all_sound {α : Type} {f : α → Bool} {v : Vec5 α} (h : v.all f = true) :
    ∀ i : ℕ, f (v.get i) = true := by
  simp only [Vec5.all, Bool.and_eq_true] at h
  intro i
  match i with
  | 0 => exact h.1.1.1.1
  | 1 => exact h.1.1.1.2
  | 2 => exact h.1.1.2
  | 3 => exact h.1.2
  | _ + 4 => exact h.2

abbrev Cut5 (α : Type) := Vec5 (Vec5 (Vec5 α))

def Cut5.get {α : Type} (c : Cut5 α) (a b d : ℕ) : α :=
  Vec5.get (Vec5.get (Vec5.get c a) b) d

def Cut5.allLen (len : ℕ) (pack : Cut5 (List ℤ)) : Bool :=
  Vec5.all (fun c1 => Vec5.all (fun c2 => Vec5.all (fun l => l.length == len) c2) c1) pack

lemma Cut5.allLen_sound {len : ℕ} {pack : Cut5 (List ℤ)} (h : Cut5.allLen len pack = true)
    (a b d : ℕ) : (Cut5.get pack a b d).length = len := by
  have h1 := Vec5.all_sound h a
  have h2 := Vec5.all_sound h1 b
  have h3 := Vec5.all_sound h2 d
  exact beq_iff_eq.mp h3

def vCutOfPack (pack : Cut5 (List ℤ)) (idx : ℕ) (a b c : Fin 5) : ℤ :=
  (Cut5.get pack a.val b.val c.val).getD idx 0

def arrOfPack (pack : Cut5 (List ℤ)) (idx : ℕ) : Array ℤ :=
  Array.ofFn (fun i : Fin 125 =>
    vCutOfPack pack idx ⟨i.val / 25, by omega⟩ ⟨(i.val % 25) / 5, by omega⟩ ⟨i.val % 5, by omega⟩)

private lemma vCutOfArray_arrOfPack (pack : Cut5 (List ℤ)) (idx : ℕ) :
    vCutOfArray (arrOfPack pack idx) = vCutOfPack pack idx := by
  funext a b c
  unfold vCutOfArray arrOfPack
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have hlt : 25 * a.val + 5 * b.val + c.val < 125 := by omega
  rw [getElem!_pos _ _ (by simp [hlt]), Array.getElem_ofFn]
  congr 1
  · simp only [Fin.ext_iff]; omega
  · simp only [Fin.ext_iff]; omega
  · simp only [Fin.ext_iff]; omega

/-- Fast allocation-free calculation of the 2 remaining colors in `{0,1,2,3,4} \ {a,b,c}`. -/
def rem2Of5 (a b c : ℕ) : ℕ × ℕ :=
  let r3 :=
    if 0 != a && 0 != b && 0 != c then 0
    else if 1 != a && 1 != b && 1 != c then 1
    else if 2 != a && 2 != b && 2 != c then 2
    else 3
  let r4 :=
    if 4 != a && 4 != b && 4 != c then 4
    else if 3 != a && 3 != b && 3 != c then 3
    else if 2 != a && 2 != b && 2 != c then 2
    else 1
  (r3, r4)

private lemma rem2Of5_eq_filter : ∀ a b c : Fin 5,
    (a.val == b.val || a.val == c.val || b.val == c.val) = false →
    ([0, 1, 2, 3, 4] : List ℕ).filter (fun x => x != a.val && x != b.val && x != c.val) =
      [(rem2Of5 a.val b.val c.val).1, (rem2Of5 a.val b.val c.val).2] := by
  decide +kernel

private lemma rem2Of5_perm : ∀ a b c : Fin 5,
    rem2Of5 a.val c.val b.val = rem2Of5 a.val b.val c.val ∧
    rem2Of5 b.val a.val c.val = rem2Of5 a.val b.val c.val ∧
    rem2Of5 b.val c.val a.val = rem2Of5 a.val b.val c.val ∧
    rem2Of5 c.val a.val b.val = rem2Of5 a.val b.val c.val ∧
    rem2Of5 c.val b.val a.val = rem2Of5 a.val b.val c.val := by
  decide +kernel

def dot4Acc : List ℤ → List ℤ → List ℤ → List ℤ → List ℤ → ℤ → ℤ → ℤ × ℤ
  | w :: ws, x1 :: xs1, y1 :: ys1, x2 :: xs2, y2 :: ys2, accS, accD =>
      dot4Acc ws xs1 ys1 xs2 ys2
        (accS + w * (x1 * y1 + x2 * y2))
        (accD + w * (x1 * x1 + y1 * y1 + x2 * x2 + y2 * y2))
  | _, _, _, _, _, accS, accD => (accS, accD)

private lemma dot4Acc_eq :
    ∀ (ws xs1 ys1 xs2 ys2 : List ℤ) (accS accD : ℤ),
      xs1.length = ws.length → ys1.length = ws.length →
      xs2.length = ws.length → ys2.length = ws.length →
      dot4Acc ws xs1 ys1 xs2 ys2 accS accD =
      (accS + ((List.range ws.length).map fun i =>
         ws.getD i 0 * (xs1.getD i 0 * ys1.getD i 0 + xs2.getD i 0 * ys2.getD i 0)).sum,
       accD + ((List.range ws.length).map fun i =>
         ws.getD i 0 * (xs1.getD i 0 * xs1.getD i 0 + ys1.getD i 0 * ys1.getD i 0 +
                        xs2.getD i 0 * xs2.getD i 0 + ys2.getD i 0 * ys2.getD i 0)).sum)
  | [], [], [], [], [], accS, accD, _, _, _, _ => by simp [dot4Acc]
  | w :: ws, x1 :: xs1, y1 :: ys1, x2 :: xs2, y2 :: ys2, accS, accD, h1, h2, h3, h4 => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2 h3 h4
      simp only [dot4Acc, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
        List.sum_cons, Function.comp_def, List.getD_cons_zero, List.getD_cons_succ]
      rw [dot4Acc_eq ws xs1 ys1 xs2 ys2 _ _ h1 h2 h3 h4]
      congr 1 <;> ring
  | [], _ :: _, _, _, _, _, _, h1, _, _, _ => by simp at h1
  | [], _, _ :: _, _, _, _, _, _, h2, _, _ => by simp at h2
  | [], _, _, _ :: _, _, _, _, _, _, h3, _ => by simp at h3
  | [], _, _, _, _ :: _, _, _, _, _, _, h4 => by simp at h4
  | _ :: _, [], _, _, _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, _, [], _, _, _, _, _, h2, _, _ => by simp at h2
  | _ :: _, _, _, [], _, _, _, _, _, h3, _ => by simp at h3
  | _ :: _, _, _, _, [], _, _, _, _, _, h4 => by simp at h4

def rainOrdStep (ws : List ℤ) (pack : Cut5 (List ℤ))
    (c01 c02 c12 r3 r4 ex0 ex1 ex2 ey0 ey1 ey2 : ℕ) (acc : ℤ × ℤ) : ℤ × ℤ :=
  let m1 (c : ℕ) : ℕ :=
    if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r3 then 3 else 4
  let m2 (c : ℕ) : ℕ :=
    if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r4 then 3 else 4
  let fx1 := Cut5.get pack (m1 ex0) (m1 ex1) (m1 ex2)
  let fy1 := Cut5.get pack (m1 ey0) (m1 ey1) (m1 ey2)
  let fx2 := Cut5.get pack (m2 ex0) (m2 ex1) (m2 ex2)
  let fy2 := Cut5.get pack (m2 ey0) (m2 ey1) (m2 ey2)
  dot4Acc ws fx1 fy1 fx2 fy2 acc.1 acc.2

def rainTriStep (ws : List ℤ) (pack : Cut5 (List ℤ))
    (e01 e02 e12 ex0 ex1 ex2 ey0 ey1 ey2 : ℕ) (acc : ℤ × ℤ) : ℤ × ℤ :=
  if e01 == e02 || e01 == e12 || e02 == e12 then acc
  else
    let rr := rem2Of5 e01 e02 e12
    let r3 := rr.1; let r4 := rr.2
    let a1 := rainOrdStep ws pack e01 e02 e12 r3 r4 ex0 ex1 ex2 ey0 ey1 ey2 acc
    let a2 := rainOrdStep ws pack e02 e01 e12 r3 r4 ex0 ex2 ex1 ey0 ey2 ey1 a1
    let a3 := rainOrdStep ws pack e01 e12 e02 r3 r4 ex1 ex0 ex2 ey1 ey0 ey2 a2
    let a4 := rainOrdStep ws pack e12 e01 e02 r3 r4 ex1 ex2 ex0 ey1 ey2 ey0 a3
    let a5 := rainOrdStep ws pack e02 e12 e01 r3 r4 ex2 ex0 ex1 ey2 ey0 ey1 a4
    rainOrdStep ws pack e12 e02 e01 r3 r4 ex2 ex1 ex0 ey2 ey1 ey0 a5

/-- Fused multi-cut `rain` evaluator over all 10 unordered triangles of `Pat5`. -/
def rainEvalPack (ws : List ℤ) (pack : Cut5 (List ℤ)) (p : Pat5) : ℤ × ℤ :=
  let t0 := rainTriStep ws pack p.e0 p.e1 p.e4 p.e2 p.e5 p.e7 p.e3 p.e6 p.e8 (0, 0)
  let t1 := rainTriStep ws pack p.e0 p.e2 p.e5 p.e1 p.e4 p.e7 p.e3 p.e6 p.e9 t0
  let t2 := rainTriStep ws pack p.e0 p.e3 p.e6 p.e1 p.e4 p.e8 p.e2 p.e5 p.e9 t1
  let t3 := rainTriStep ws pack p.e1 p.e2 p.e7 p.e0 p.e4 p.e5 p.e3 p.e8 p.e9 t2
  let t4 := rainTriStep ws pack p.e1 p.e3 p.e8 p.e0 p.e4 p.e6 p.e2 p.e7 p.e9 t3
  let t5 := rainTriStep ws pack p.e2 p.e3 p.e9 p.e0 p.e5 p.e6 p.e1 p.e7 p.e8 t4
  let t6 := rainTriStep ws pack p.e4 p.e5 p.e7 p.e0 p.e1 p.e2 p.e6 p.e8 p.e9 t5
  let t7 := rainTriStep ws pack p.e4 p.e6 p.e8 p.e0 p.e1 p.e3 p.e5 p.e7 p.e9 t6
  let t8 := rainTriStep ws pack p.e5 p.e6 p.e9 p.e0 p.e2 p.e3 p.e4 p.e7 p.e8 t7
  let t9 := rainTriStep ws pack p.e7 p.e8 p.e9 p.e1 p.e2 p.e3 p.e4 p.e5 p.e6 t8
  (2 * t9.1, t9.2)

private def tris10List : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(0,1,2,3,4), (0,1,3,2,4), (0,1,4,2,3), (0,2,3,1,4), (0,2,4,1,3),
   (0,3,4,1,2), (1,2,3,0,4), (1,2,4,0,3), (1,3,4,0,2), (2,3,4,0,1)]

private def triples60Grouped : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  tris10List.flatMap fun (u0, u1, u2, x, y) =>
    [(u0, u1, u2, x, y), (u0, u2, u1, x, y), (u1, u0, u2, x, y),
     (u1, u2, u0, x, y), (u2, u0, u1, x, y), (u2, u1, u0, x, y)]

private lemma triples60_perm_grouped : triples60.Perm triples60Grouped := by
  have h1 : triples60.Nodup := by decide +kernel
  have h2 : triples60Grouped.Nodup := by decide +kernel
  have h3 : triples60.all (fun t => triples60Grouped.contains t) = true := by decide +kernel
  have h4 : triples60Grouped.all (fun t => triples60.contains t) = true := by decide +kernel
  rw [List.perm_ext_iff_of_nodup h1 h2]
  intro t
  exact ⟨fun ht => List.contains_iff_mem.mp (List.all_eq_true.mp h3 t ht),
         fun ht => List.contains_iff_mem.mp (List.all_eq_true.mp h4 t ht)⟩

private def rainStep1 (arr : Array ℤ) (p : Pat5)
    (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : ℤ × ℤ :=
  let (u0, u1, u2, x, y) := t
  let c01 := p.edge u0 u1; let c02 := p.edge u0 u2; let c12 := p.edge u1 u2
  if c01 == c02 || c01 == c12 || c02 == c12 then (0, 0)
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

private lemma rainEvalFast_eq_grouped (arr : Array ℤ) (p : Pat5) :
    rainEvalFast arr p =
    ((triples60Grouped.map (fun t => (rainStep1 arr p t).1)).sum,
     (triples60Grouped.map (fun t => (rainStep1 arr p t).2)).sum) := by
  have hfold : ∀ (l : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)) (a b : ℤ),
      l.foldl (fun (s5, d4) t =>
        let c01 := p.edge t.1 t.2.1; let c02 := p.edge t.1 t.2.2.1; let c12 := p.edge t.2.1 t.2.2.1
        if c01 == c02 || c01 == c12 || c02 == c12 then (s5, d4)
        else
          let rem := ([0, 1, 2, 3, 4] : List ℕ).filter (fun c => c != c01 && c != c02 && c != c12)
          match rem with
          | [r3, r4] =>
              let ex0 := p.edge t.1 t.2.2.2.1; let ex1 := p.edge t.2.1 t.2.2.2.1; let ex2 := p.edge t.2.2.1 t.2.2.2.1
              let ey0 := p.edge t.1 t.2.2.2.2; let ey1 := p.edge t.2.1 t.2.2.2.2; let ey2 := p.edge t.2.2.1 t.2.2.2.2
              let m1 (c : ℕ) : ℕ := if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r3 then 3 else 4
              let m2 (c : ℕ) : ℕ := if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r4 then 3 else 4
              let fx1 := arr[25 * m1 ex0 + 5 * m1 ex1 + m1 ex2]!
              let fy1 := arr[25 * m1 ey0 + 5 * m1 ey1 + m1 ey2]!
              let fx2 := arr[25 * m2 ex0 + 5 * m2 ex1 + m2 ex2]!
              let fy2 := arr[25 * m2 ey0 + 5 * m2 ey1 + m2 ey2]!
              (s5 + 2 * (fx1 * fy1 + fx2 * fy2), d4 + (fx1 * fx1 + fy1 * fy1 + fx2 * fx2 + fy2 * fy2))
          | _ => (s5, d4)) (a, b) =
      (a + (l.map (fun t => (rainStep1 arr p t).1)).sum,
       b + (l.map (fun t => (rainStep1 arr p t).2)).sum) := by
    intro l
    induction l with
    | nil => intro a b; simp
    | cons t ts ih =>
        intro a b
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hstep :
            (let c01 := p.edge t.1 t.2.1; let c02 := p.edge t.1 t.2.2.1; let c12 := p.edge t.2.1 t.2.2.1
             if c01 == c02 || c01 == c12 || c02 == c12 then (a, b)
             else
               let rem := ([0, 1, 2, 3, 4] : List ℕ).filter (fun c => c != c01 && c != c02 && c != c12)
               match rem with
               | [r3, r4] =>
                   let ex0 := p.edge t.1 t.2.2.2.1; let ex1 := p.edge t.2.1 t.2.2.2.1; let ex2 := p.edge t.2.2.1 t.2.2.2.1
                   let ey0 := p.edge t.1 t.2.2.2.2; let ey1 := p.edge t.2.1 t.2.2.2.2; let ey2 := p.edge t.2.2.1 t.2.2.2.2
                   let m1 (c : ℕ) : ℕ := if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r3 then 3 else 4
                   let m2 (c : ℕ) : ℕ := if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r4 then 3 else 4
                   let fx1 := arr[25 * m1 ex0 + 5 * m1 ex1 + m1 ex2]!
                   let fy1 := arr[25 * m1 ey0 + 5 * m1 ey1 + m1 ey2]!
                   let fx2 := arr[25 * m2 ex0 + 5 * m2 ex1 + m2 ex2]!
                   let fy2 := arr[25 * m2 ey0 + 5 * m2 ey1 + m2 ey2]!
                   (a + 2 * (fx1 * fy1 + fx2 * fy2), b + (fx1 * fx1 + fy1 * fy1 + fx2 * fx2 + fy2 * fy2))
               | _ => (a, b)) =
            (a + (rainStep1 arr p t).1, b + (rainStep1 arr p t).2) := by
          rcases t with ⟨u0, u1, u2, x, y⟩
          unfold rainStep1; dsimp only
          by_cases hc : (p.edge u0 u1 == p.edge u0 u2 || p.edge u0 u1 == p.edge u1 u2 || p.edge u0 u2 == p.edge u1 u2) = true
          · simp only [hc, ↓reduceIte, add_zero]
          · have hcf : (p.edge u0 u1 == p.edge u0 u2 || p.edge u0 u1 == p.edge u1 u2 || p.edge u0 u2 == p.edge u1 u2) = false :=
              Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte]
            cases ([0, 1, 2, 3, 4] : List ℕ).filter (fun c => c != p.edge u0 u1 && c != p.edge u0 u2 && c != p.edge u1 u2) with
            | nil => exact Prod.ext (add_zero _).symm (add_zero _).symm
            | cons r3 l1 =>
                cases l1 with
                | nil => exact Prod.ext (add_zero _).symm (add_zero _).symm
                | cons r4 l2 =>
                    cases l2 with
                    | nil => rfl
                    | cons _ _ => exact Prod.ext (add_zero _).symm (add_zero _).symm
        rw [hstep, ih]; congr 1 <;> ring
  have hbase : rainEvalFast arr p =
      ((triples60.map (fun t => (rainStep1 arr p t).1)).sum,
       (triples60.map (fun t => (rainStep1 arr p t).2)).sum) := by
    have h0 := hfold triples60 0 0
    simp only [zero_add] at h0
    exact h0
  rw [hbase, (triples60_perm_grouped.map _).sum_eq, (triples60_perm_grouped.map _).sum_eq]

private lemma arrOfPack_get_eq (pack : Cut5 (List ℤ)) (idx a b c : ℕ)
    (ha : a < 5) (hb : b < 5) (hc : c < 5) :
    (arrOfPack pack idx)[25 * a + 5 * b + c]! = (Cut5.get pack a b c).getD idx 0 := by
  have hv := congrFun (congrFun (congrFun (vCutOfArray_arrOfPack pack idx) ⟨a, ha⟩) ⟨b, hb⟩) ⟨c, hc⟩
  simpa [vCutOfArray, vCutOfPack] using hv

private lemma mMap_lt5 (c01 c02 c12 r c : ℕ) :
    (if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r then 3 else 4) < 5 := by
  split_ifs <;> omega

private lemma rainOrdStep_eq (ws : List ℤ) (pack : Cut5 (List ℤ))
    (hlen : Cut5.allLen ws.length pack = true)
    (p : Pat5) (u0 u1 u2 x y : Fin 5) (h01 : p.edge u0 u1 < 5) (h02 : p.edge u0 u2 < 5)
    (h12 : p.edge u1 u2 < 5)
    (hdist : (p.edge u0 u1 == p.edge u0 u2 || p.edge u0 u1 == p.edge u1 u2 || p.edge u0 u2 == p.edge u1 u2) = false)
    (acc : ℤ × ℤ) :
    let rr := rem2Of5 (p.edge u0 u1) (p.edge u0 u2) (p.edge u1 u2)
    rainOrdStep ws pack (p.edge u0 u1) (p.edge u0 u2) (p.edge u1 u2) rr.1 rr.2
      (p.edge u0 x) (p.edge u1 x) (p.edge u2 x) (p.edge u0 y) (p.edge u1 y) (p.edge u2 y) acc =
    (acc.1 + ((List.range ws.length).map fun i => ws.getD i 0 * (rainStep1 (arrOfPack pack i) p (u0, u1, u2, x, y)).1).sum / 2,
     acc.2 + ((List.range ws.length).map fun i => ws.getD i 0 * (rainStep1 (arrOfPack pack i) p (u0, u1, u2, x, y)).2).sum) := by
  dsimp only [rainOrdStep]
  rw [dot4Acc_eq ws _ _ _ _ acc.1 acc.2
      (Cut5.allLen_sound hlen _ _ _) (Cut5.allLen_sound hlen _ _ _)
      (Cut5.allLen_sound hlen _ _ _) (Cut5.allLen_sound hlen _ _ _)]
  have hrem := rem2Of5_eq_filter ⟨p.edge u0 u1, h01⟩ ⟨p.edge u0 u2, h02⟩ ⟨p.edge u1 u2, h12⟩ hdist
  dsimp only at hrem
  have hterm : ∀ i : ℕ,
      let c01 := p.edge u0 u1; let c02 := p.edge u0 u2; let c12 := p.edge u1 u2
      let r3 := (rem2Of5 c01 c02 c12).1; let r4 := (rem2Of5 c01 c02 c12).2
      let m1 (c : ℕ) : ℕ := if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r3 then 3 else 4
      let m2 (c : ℕ) : ℕ := if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r4 then 3 else 4
      let fx1 := (Cut5.get pack (m1 (p.edge u0 x)) (m1 (p.edge u1 x)) (m1 (p.edge u2 x))).getD i 0
      let fy1 := (Cut5.get pack (m1 (p.edge u0 y)) (m1 (p.edge u1 y)) (m1 (p.edge u2 y))).getD i 0
      let fx2 := (Cut5.get pack (m2 (p.edge u0 x)) (m2 (p.edge u1 x)) (m2 (p.edge u2 x))).getD i 0
      let fy2 := (Cut5.get pack (m2 (p.edge u0 y)) (m2 (p.edge u1 y)) (m2 (p.edge u2 y))).getD i 0
      (rainStep1 (arrOfPack pack i) p (u0, u1, u2, x, y)).1 = 2 * (fx1 * fy1 + fx2 * fy2) ∧
      (rainStep1 (arrOfPack pack i) p (u0, u1, u2, x, y)).2 = fx1 * fx1 + fy1 * fy1 + fx2 * fx2 + fy2 * fy2 := by
    intro i
    unfold rainStep1; dsimp only
    rw [hdist, hrem]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [arrOfPack_get_eq pack i _ _ _ (mMap_lt5 ..) (mMap_lt5 ..) (mMap_lt5 ..),
        arrOfPack_get_eq pack i _ _ _ (mMap_lt5 ..) (mMap_lt5 ..) (mMap_lt5 ..),
        arrOfPack_get_eq pack i _ _ _ (mMap_lt5 ..) (mMap_lt5 ..) (mMap_lt5 ..),
        arrOfPack_get_eq pack i _ _ _ (mMap_lt5 ..) (mMap_lt5 ..) (mMap_lt5 ..)]
    exact ⟨rfl, rfl⟩
  have hsum_two : ∀ (l : List ℕ) (g : ℕ → ℤ), (l.map fun i => 2 * g i).sum = 2 * (l.map g).sum := by
    intro l g
    induction l with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  apply Prod.ext
  · dsimp only; congr 1
    let g1 (i : ℕ) : ℤ :=
      let c01 := p.edge u0 u1; let c02 := p.edge u0 u2; let c12 := p.edge u1 u2
      let r3 := (rem2Of5 c01 c02 c12).1; let r4 := (rem2Of5 c01 c02 c12).2
      let m1 (c : ℕ) : ℕ := if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r3 then 3 else 4
      let m2 (c : ℕ) : ℕ := if c == c01 then 0 else if c == c02 then 1 else if c == c12 then 2 else if c == r4 then 3 else 4
      ws.getD i 0 *
        ((Cut5.get pack (m1 (p.edge u0 x)) (m1 (p.edge u1 x)) (m1 (p.edge u2 x))).getD i 0 *
         (Cut5.get pack (m1 (p.edge u0 y)) (m1 (p.edge u1 y)) (m1 (p.edge u2 y))).getD i 0 +
         (Cut5.get pack (m2 (p.edge u0 x)) (m2 (p.edge u1 x)) (m2 (p.edge u2 x))).getD i 0 *
         (Cut5.get pack (m2 (p.edge u0 y)) (m2 (p.edge u1 y)) (m2 (p.edge u2 y))).getD i 0)
    have hmap1 : ((List.range ws.length).map fun i => ws.getD i 0 * (rainStep1 (arrOfPack pack i) p (u0, u1, u2, x, y)).1) =
        ((List.range ws.length).map fun i => 2 * g1 i) := by
      refine List.map_congr_left fun i _ => ?_
      rw [(hterm i).1]; dsimp only [g1]; ring
    rw [hmap1, hsum_two]
    change ((List.range ws.length).map g1).sum = (2 * ((List.range ws.length).map g1).sum) / 2
    omega
  · dsimp only; congr 1
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [(hterm i).2]

private lemma rainStep1_first_even (arr : Array ℤ) (p : Pat5) (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :
    ∃ k : ℤ, (rainStep1 arr p t).1 = 2 * k := by
  rcases t with ⟨u0, u1, u2, x, y⟩
  unfold rainStep1; dsimp only
  by_cases hc : (p.edge u0 u1 == p.edge u0 u2 || p.edge u0 u1 == p.edge u1 u2 || p.edge u0 u2 == p.edge u1 u2) = true
  · simp only [hc, ↓reduceIte]; exact ⟨0, by ring⟩
  · have hcf : (p.edge u0 u1 == p.edge u0 u2 || p.edge u0 u1 == p.edge u1 u2 || p.edge u0 u2 == p.edge u1 u2) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    cases ([0, 1, 2, 3, 4] : List ℕ).filter (fun c => c != p.edge u0 u1 && c != p.edge u0 u2 && c != p.edge u1 u2) with
    | nil => exact ⟨0, by ring⟩
    | cons r3 l1 =>
        cases l1 with
        | nil => exact ⟨0, by ring⟩
        | cons r4 l2 =>
            cases l2 with
            | nil => exact ⟨_, rfl⟩
            | cons _ _ => exact ⟨0, by ring⟩

private lemma rainTriStep_eq (ws : List ℤ) (pack : Cut5 (List ℤ))
    (hlen : Cut5.allLen ws.length pack = true) {p : Pat5} (hp : p.Valid 5)
    (u0 u1 u2 x y : Fin 5) (h01ne : u0 ≠ u1) (h02ne : u0 ≠ u2) (h12ne : u1 ≠ u2)
    (acc : ℤ × ℤ) :
    let six := [(u0, u1, u2, x, y), (u0, u2, u1, x, y), (u1, u0, u2, x, y),
                (u1, u2, u0, x, y), (u2, u0, u1, x, y), (u2, u1, u0, x, y)]
    2 * (rainTriStep ws pack (p.edge u0 u1) (p.edge u0 u2) (p.edge u1 u2)
           (p.edge u0 x) (p.edge u1 x) (p.edge u2 x) (p.edge u0 y) (p.edge u1 y) (p.edge u2 y) acc).1 =
      2 * acc.1 + ((List.range ws.length).map fun i => ws.getD i 0 * (six.map fun t => (rainStep1 (arrOfPack pack i) p t).1).sum).sum ∧
    (rainTriStep ws pack (p.edge u0 u1) (p.edge u0 u2) (p.edge u1 u2)
           (p.edge u0 x) (p.edge u1 x) (p.edge u2 x) (p.edge u0 y) (p.edge u1 y) (p.edge u2 y) acc).2 =
      acc.2 + ((List.range ws.length).map fun i => ws.getD i 0 * (six.map fun t => (rainStep1 (arrOfPack pack i) p t).2).sum).sum := by
  have h01 : p.edge u0 u1 < 5 := Pat5.edge_lt hp u0 u1 h01ne
  have h02 : p.edge u0 u2 < 5 := Pat5.edge_lt hp u0 u2 h02ne
  have h12 : p.edge u1 u2 < 5 := Pat5.edge_lt hp u1 u2 h12ne
  have hsym01 : p.edge u1 u0 = p.edge u0 u1 := Pat5.edge_symm p u1 u0
  have hsym02 : p.edge u2 u0 = p.edge u0 u2 := Pat5.edge_symm p u2 u0
  have hsym12 : p.edge u2 u1 = p.edge u1 u2 := Pat5.edge_symm p u2 u1
  have hlist_add : ∀ (l : List ℕ) (f g : ℕ → ℤ),
      (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g; induction l with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  dsimp only [rainTriStep]
  by_cases hbad : (p.edge u0 u1 == p.edge u0 u2 || p.edge u0 u1 == p.edge u1 u2 || p.edge u0 u2 == p.edge u1 u2) = true
  · simp only [hbad, ↓reduceIte]
    have hzero : ∀ (a b c : ℕ), (a == b || a == c || b == c) = true →
        (a == b || a == c || b == c) = true ∧
        (b == a || b == c || a == c) = true ∧
        (a == c || a == b || c == b) = true ∧
        (c == a || c == b || a == b) = true ∧
        (b == c || b == a || c == a) = true ∧
        (c == b || c == a || b == a) = true := by
      intro a b c h
      simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢
      rcases h with (rfl | rfl) | rfl <;> tauto
    rcases hzero (p.edge u0 u1) (p.edge u0 u2) (p.edge u1 u2) hbad with ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩
    have hzero_t : ∀ i : ℕ,
        (rainStep1 (arrOfPack pack i) p (u0, u1, u2, x, y) = (0, 0)) ∧
        (rainStep1 (arrOfPack pack i) p (u0, u2, u1, x, y) = (0, 0)) ∧
        (rainStep1 (arrOfPack pack i) p (u1, u0, u2, x, y) = (0, 0)) ∧
        (rainStep1 (arrOfPack pack i) p (u1, u2, u0, x, y) = (0, 0)) ∧
        (rainStep1 (arrOfPack pack i) p (u2, u0, u1, x, y) = (0, 0)) ∧
        (rainStep1 (arrOfPack pack i) p (u2, u1, u0, x, y) = (0, 0)) := by
      intro i
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold rainStep1; dsimp only; rw [hb1]; rfl
      · unfold rainStep1; dsimp only; rw [hsym12, hb2]; rfl
      · unfold rainStep1; dsimp only; rw [hsym01, hb3]; rfl
      · unfold rainStep1; dsimp only; rw [hsym01, hsym02, hb4]; rfl
      · unfold rainStep1; dsimp only; rw [hsym02, hsym12, hb5]; rfl
      · unfold rainStep1; dsimp only; rw [hsym01, hsym02, hsym12, hb6]; rfl
    have hsum0 : ∀ (f : ℕ → ℤ), (∀ i, f i = 0) → ((List.range ws.length).map f).sum = 0 := by
      intro f hf
      have : (List.range ws.length).map f = (List.range ws.length).map (fun _ => (0 : ℤ)) :=
        List.map_congr_left fun i _ => hf i
      rw [this]; clear this hf f
      induction (List.range ws.length) with
      | nil => rfl
      | cons _ ts _ => simp
    have hs0 : ((List.range ws.length).map fun i => ws.getD i 0 *
        ([(u0, u1, u2, x, y), (u0, u2, u1, x, y), (u1, u0, u2, x, y),
          (u1, u2, u0, x, y), (u2, u0, u1, x, y), (u2, u1, u0, x, y)].map
          fun t => (rainStep1 (arrOfPack pack i) p t).1).sum).sum = 0 :=
      hsum0 _ fun i => by rcases hzero_t i with ⟨z1, z2, z3, z4, z5, z6⟩; simp [z1, z2, z3, z4, z5, z6]
    have hd0 : ((List.range ws.length).map fun i => ws.getD i 0 *
        ([(u0, u1, u2, x, y), (u0, u2, u1, x, y), (u1, u0, u2, x, y),
          (u1, u2, u0, x, y), (u2, u0, u1, x, y), (u2, u1, u0, x, y)].map
          fun t => (rainStep1 (arrOfPack pack i) p t).2).sum).sum = 0 :=
      hsum0 _ fun i => by rcases hzero_t i with ⟨z1, z2, z3, z4, z5, z6⟩; simp [z1, z2, z3, z4, z5, z6]
    rw [hs0, hd0, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  · have hok : (p.edge u0 u1 == p.edge u0 u2 || p.edge u0 u1 == p.edge u1 u2 || p.edge u0 u2 == p.edge u1 u2) = false :=
      Bool.eq_false_iff.mpr hbad
    simp only [hok, Bool.false_eq_true, ↓reduceIte]
    have hok_all : ∀ a b c : ℕ, (a == b || a == c || b == c) = false →
        (a == b || a == c || b == c) = false ∧
        (b == a || b == c || a == c) = false ∧
        (a == c || a == b || c == b) = false ∧
        (c == a || c == b || a == b) = false ∧
        (b == c || b == a || c == a) = false ∧
        (c == b || c == a || b == a) = false := by
      intro a b c h
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h ⊢
      rcases h with ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩,
             ⟨⟨h1.symm, h3⟩, h2⟩,
             ⟨⟨h2, h1⟩, h3.symm⟩,
             ⟨⟨h2.symm, h3.symm⟩, h1⟩,
             ⟨⟨h3, h1.symm⟩, h2.symm⟩,
             ⟨⟨h3.symm, h2.symm⟩, h1.symm⟩⟩
    rcases hok_all (p.edge u0 u1) (p.edge u0 u2) (p.edge u1 u2) hok with ⟨ho1, ho2, ho3, ho4, ho5, ho6⟩
    rcases rem2Of5_perm ⟨p.edge u0 u1, h01⟩ ⟨p.edge u0 u2, h02⟩ ⟨p.edge u1 u2, h12⟩ with ⟨hp_acb, hp_bac, hp_bca, hp_cab, hp_cba⟩
    dsimp only at hp_acb hp_bac hp_bca hp_cab hp_cba
    have heven_sum : ∀ (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5),
        2 * (((List.range ws.length).map fun i => ws.getD i 0 * (rainStep1 (arrOfPack pack i) p t).1).sum / 2) =
        ((List.range ws.length).map fun i => ws.getD i 0 * (rainStep1 (arrOfPack pack i) p t).1).sum := by
      intro t
      have hev : ∀ (l : List ℕ), ∃ k : ℤ, (l.map fun i => ws.getD i 0 * (rainStep1 (arrOfPack pack i) p t).1).sum = 2 * k := by
        intro l; induction l with
        | nil => exact ⟨0, by simp⟩
        | cons a as ih =>
            rcases ih with ⟨k1, hk1⟩
            rcases rainStep1_first_even (arrOfPack pack a) p t with ⟨k2, hk2⟩
            exact ⟨ws.getD a 0 * k2 + k1, by simp only [List.map_cons, List.sum_cons, hk1, hk2]; ring⟩
      rcases hev (List.range ws.length) with ⟨k, hk⟩
      rw [hk]; omega
    let rr := rem2Of5 (p.edge u0 u1) (p.edge u0 u2) (p.edge u1 u2)
    set a1 := rainOrdStep ws pack (p.edge u0 u1) (p.edge u0 u2) (p.edge u1 u2) rr.1 rr.2
      (p.edge u0 x) (p.edge u1 x) (p.edge u2 x) (p.edge u0 y) (p.edge u1 y) (p.edge u2 y) acc
    set a2 := rainOrdStep ws pack (p.edge u0 u2) (p.edge u0 u1) (p.edge u1 u2) rr.1 rr.2
      (p.edge u0 x) (p.edge u2 x) (p.edge u1 x) (p.edge u0 y) (p.edge u2 y) (p.edge u1 y) a1
    set a3 := rainOrdStep ws pack (p.edge u0 u1) (p.edge u1 u2) (p.edge u0 u2) rr.1 rr.2
      (p.edge u1 x) (p.edge u0 x) (p.edge u2 x) (p.edge u1 y) (p.edge u0 y) (p.edge u2 y) a2
    set a4 := rainOrdStep ws pack (p.edge u1 u2) (p.edge u0 u1) (p.edge u0 u2) rr.1 rr.2
      (p.edge u1 x) (p.edge u2 x) (p.edge u0 x) (p.edge u1 y) (p.edge u2 y) (p.edge u0 y) a3
    set a5 := rainOrdStep ws pack (p.edge u0 u2) (p.edge u1 u2) (p.edge u0 u1) rr.1 rr.2
      (p.edge u2 x) (p.edge u0 x) (p.edge u1 x) (p.edge u2 y) (p.edge u0 y) (p.edge u1 y) a4
    have hstep1 := rainOrdStep_eq ws pack hlen p u0 u1 u2 x y h01 h02 h12 ho1 acc
    have hstep2 := rainOrdStep_eq ws pack hlen p u0 u2 u1 x y h02 h01 (by rw [hsym12]; exact h12) (by rw [hsym12]; exact ho2) a1
    simp only [hsym12, hp_bac] at hstep2
    have hstep3 := rainOrdStep_eq ws pack hlen p u1 u0 u2 x y (by rw [hsym01]; exact h01) h12 h02 (by rw [hsym01]; exact ho3) a2
    simp only [hsym01, hp_acb] at hstep3
    have hstep4 := rainOrdStep_eq ws pack hlen p u1 u2 u0 x y h12 (by rw [hsym01]; exact h01) (by rw [hsym02]; exact h02) (by rw [hsym01, hsym02]; exact ho4) a3
    simp only [hsym01, hsym02, hp_cab] at hstep4
    have hstep5 := rainOrdStep_eq ws pack hlen p u2 u0 u1 x y (by rw [hsym02]; exact h02) (by rw [hsym12]; exact h12) h01 (by rw [hsym02, hsym12]; exact ho5) a4
    simp only [hsym02, hsym12, hp_bca] at hstep5
    have hstep6 := rainOrdStep_eq ws pack hlen p u2 u1 u0 x y (by rw [hsym12]; exact h12) (by rw [hsym02]; exact h02) (by rw [hsym01]; exact h01) (by rw [hsym01, hsym02, hsym12]; exact ho6) a5
    simp only [hsym01, hsym02, hsym12, hp_cba] at hstep6
    dsimp only at hstep1 hstep2 hstep3 hstep4 hstep5 hstep6
    change 2 * (rainOrdStep ws pack (p.edge u1 u2) (p.edge u0 u2) (p.edge u0 u1) rr.1 rr.2
      (p.edge u2 x) (p.edge u1 x) (p.edge u0 x) (p.edge u2 y) (p.edge u1 y) (p.edge u0 y) a5).1 = _ ∧
      (rainOrdStep ws pack (p.edge u1 u2) (p.edge u0 u2) (p.edge u0 u1) rr.1 rr.2
      (p.edge u2 x) (p.edge u1 x) (p.edge u0 x) (p.edge u2 y) (p.edge u1 y) (p.edge u0 y) a5).2 = _
    rw [hstep6]
    change 2 * (a5.1 + _) = _ ∧ a5.2 + _ = _
    rw [show a5 = _ from hstep5, show a4 = _ from hstep4, show a3 = _ from hstep3,
        show a2 = _ from hstep2, show a1 = _ from hstep1]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add]
    repeat rw [hlist_add]
    constructor
    · have e1 := heven_sum (u0, u1, u2, x, y)
      have e2 := heven_sum (u0, u2, u1, x, y)
      have e3 := heven_sum (u1, u0, u2, x, y)
      have e4 := heven_sum (u1, u2, u0, x, y)
      have e5 := heven_sum (u2, u0, u1, x, y)
      have e6 := heven_sum (u2, u1, u0, x, y)
      linarith
    · ring

/-- Exact equivalence between `rainEvalPack` and the weighted sum of `rainS5`/`rainD4` over all cuts! -/
theorem rainEvalPack_eq (ws : List ℤ) (pack : Cut5 (List ℤ))
    (hlen : Cut5.allLen ws.length pack = true) {p : Pat5} (hp : p.Valid 5) :
    (rainEvalPack ws pack p).1 =
      ((List.range ws.length).map fun i => ws.getD i 0 * rainS5 (vCutOfPack pack i) p).sum ∧
    (rainEvalPack ws pack p).2 =
      ((List.range ws.length).map fun i => ws.getD i 0 * rainD4 (vCutOfPack pack i) p).sum := by
  have hcut : ∀ i : ℕ,
      rainS5 (vCutOfPack pack i) p = (triples60Grouped.map fun t => (rainStep1 (arrOfPack pack i) p t).1).sum ∧
      rainD4 (vCutOfPack pack i) p = (triples60Grouped.map fun t => (rainStep1 (arrOfPack pack i) p t).2).sum := by
    intro i
    have h1 := rain_eq_fast (arrOfPack pack i) hp
    rw [vCutOfArray_arrOfPack, rainEvalFast_eq_grouped] at h1
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  have hlist_add : ∀ (l : List ℕ) (f g : ℕ → ℤ),
      (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g; induction l with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  unfold rainEvalPack
  dsimp only
  set t0 := rainTriStep ws pack (p.edge 0 1) (p.edge 0 2) (p.edge 1 2) (p.edge 0 3) (p.edge 1 3) (p.edge 2 3) (p.edge 0 4) (p.edge 1 4) (p.edge 2 4) (0, 0)
  set t1 := rainTriStep ws pack (p.edge 0 1) (p.edge 0 3) (p.edge 1 3) (p.edge 0 2) (p.edge 1 2) (p.edge 3 2) (p.edge 0 4) (p.edge 1 4) (p.edge 3 4) t0
  set t2 := rainTriStep ws pack (p.edge 0 1) (p.edge 0 4) (p.edge 1 4) (p.edge 0 2) (p.edge 1 2) (p.edge 4 2) (p.edge 0 3) (p.edge 1 3) (p.edge 4 3) t1
  set t3 := rainTriStep ws pack (p.edge 0 2) (p.edge 0 3) (p.edge 2 3) (p.edge 0 1) (p.edge 2 1) (p.edge 3 1) (p.edge 0 4) (p.edge 2 4) (p.edge 3 4) t2
  set t4 := rainTriStep ws pack (p.edge 0 2) (p.edge 0 4) (p.edge 2 4) (p.edge 0 1) (p.edge 2 1) (p.edge 4 1) (p.edge 0 3) (p.edge 2 3) (p.edge 4 3) t3
  set t5 := rainTriStep ws pack (p.edge 0 3) (p.edge 0 4) (p.edge 3 4) (p.edge 0 1) (p.edge 3 1) (p.edge 4 1) (p.edge 0 2) (p.edge 3 2) (p.edge 4 2) t4
  set t6 := rainTriStep ws pack (p.edge 1 2) (p.edge 1 3) (p.edge 2 3) (p.edge 1 0) (p.edge 2 0) (p.edge 3 0) (p.edge 1 4) (p.edge 2 4) (p.edge 3 4) t5
  set t7 := rainTriStep ws pack (p.edge 1 2) (p.edge 1 4) (p.edge 2 4) (p.edge 1 0) (p.edge 2 0) (p.edge 4 0) (p.edge 1 3) (p.edge 2 3) (p.edge 4 3) t6
  set t8 := rainTriStep ws pack (p.edge 1 3) (p.edge 1 4) (p.edge 3 4) (p.edge 1 0) (p.edge 3 0) (p.edge 4 0) (p.edge 1 2) (p.edge 3 2) (p.edge 4 2) t7
  set t9 := rainTriStep ws pack (p.edge 2 3) (p.edge 2 4) (p.edge 3 4) (p.edge 2 0) (p.edge 3 0) (p.edge 4 0) (p.edge 2 1) (p.edge 3 1) (p.edge 4 1) t8
  have ht0 := rainTriStep_eq ws pack hlen hp 0 1 2 3 4 (by decide) (by decide) (by decide) (0, 0)
  have ht1 := rainTriStep_eq ws pack hlen hp 0 1 3 2 4 (by decide) (by decide) (by decide) t0
  have ht2 := rainTriStep_eq ws pack hlen hp 0 1 4 2 3 (by decide) (by decide) (by decide) t1
  have ht3 := rainTriStep_eq ws pack hlen hp 0 2 3 1 4 (by decide) (by decide) (by decide) t2
  have ht4 := rainTriStep_eq ws pack hlen hp 0 2 4 1 3 (by decide) (by decide) (by decide) t3
  have ht5 := rainTriStep_eq ws pack hlen hp 0 3 4 1 2 (by decide) (by decide) (by decide) t4
  have ht6 := rainTriStep_eq ws pack hlen hp 1 2 3 0 4 (by decide) (by decide) (by decide) t5
  have ht7 := rainTriStep_eq ws pack hlen hp 1 2 4 0 3 (by decide) (by decide) (by decide) t6
  have ht8 := rainTriStep_eq ws pack hlen hp 1 3 4 0 2 (by decide) (by decide) (by decide) t7
  have ht9 := rainTriStep_eq ws pack hlen hp 2 3 4 0 1 (by decide) (by decide) (by decide) t8
  change 2 * t0.1 = _ ∧ t0.2 = _ at ht0
  change 2 * t1.1 = _ ∧ t1.2 = _ at ht1
  change 2 * t2.1 = _ ∧ t2.2 = _ at ht2
  change 2 * t3.1 = _ ∧ t3.2 = _ at ht3
  change 2 * t4.1 = _ ∧ t4.2 = _ at ht4
  change 2 * t5.1 = _ ∧ t5.2 = _ at ht5
  change 2 * t6.1 = _ ∧ t6.2 = _ at ht6
  change 2 * t7.1 = _ ∧ t7.2 = _ at ht7
  change 2 * t8.1 = _ ∧ t8.2 = _ at ht8
  change 2 * t9.1 = _ ∧ t9.2 = _ at ht9
  have hgrpS : ((List.range ws.length).map fun i => ws.getD i 0 * rainS5 (vCutOfPack pack i) p).sum =
      ((List.range ws.length).map fun i => ws.getD i 0 * (triples60Grouped.map fun t => (rainStep1 (arrOfPack pack i) p t).1).sum).sum := by
    congr 1; exact List.map_congr_left fun i _ => by rw [(hcut i).1]
  have hgrpD : ((List.range ws.length).map fun i => ws.getD i 0 * rainD4 (vCutOfPack pack i) p).sum =
      ((List.range ws.length).map fun i => ws.getD i 0 * (triples60Grouped.map fun t => (rainStep1 (arrOfPack pack i) p t).2).sum).sum := by
    congr 1; exact List.map_congr_left fun i _ => by rw [(hcut i).2]
  rw [hgrpS, hgrpD]
  have hflat : ∀ (g : (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) → ℤ),
      (triples60Grouped.map g).sum =
      ([(0,1,2,3,4),(0,2,1,3,4),(1,0,2,3,4),(1,2,0,3,4),(2,0,1,3,4),(2,1,0,3,4)].map g).sum +
      ([(0,1,3,2,4),(0,3,1,2,4),(1,0,3,2,4),(1,3,0,2,4),(3,0,1,2,4),(3,1,0,2,4)].map g).sum +
      ([(0,1,4,2,3),(0,4,1,2,3),(1,0,4,2,3),(1,4,0,2,3),(4,0,1,2,3),(4,1,0,2,3)].map g).sum +
      ([(0,2,3,1,4),(0,3,2,1,4),(2,0,3,1,4),(2,3,0,1,4),(3,0,2,1,4),(3,2,0,1,4)].map g).sum +
      ([(0,2,4,1,3),(0,4,2,1,3),(2,0,4,1,3),(2,4,0,1,3),(4,0,2,1,3),(4,2,0,1,3)].map g).sum +
      ([(0,3,4,1,2),(0,4,3,1,2),(3,0,4,1,2),(3,4,0,1,2),(4,0,3,1,2),(4,3,0,1,2)].map g).sum +
      ([(1,2,3,0,4),(1,3,2,0,4),(2,1,3,0,4),(2,3,1,0,4),(3,1,2,0,4),(3,2,1,0,4)].map g).sum +
      ([(1,2,4,0,3),(1,4,2,0,3),(2,1,4,0,3),(2,4,1,0,3),(4,1,2,0,3),(4,2,1,0,3)].map g).sum +
      ([(1,3,4,0,2),(1,4,3,0,2),(3,1,4,0,2),(3,4,1,0,2),(4,1,3,0,2),(4,3,1,0,2)].map g).sum +
      ([(2,3,4,0,1),(2,4,3,0,1),(3,2,4,0,1),(3,4,2,0,1),(4,2,3,0,1),(4,3,2,0,1)].map g).sum := by
    intro g
    simp only [triples60Grouped, tris10List, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_append, List.sum_append]
    ring
  simp only [hflat, mul_add]
  repeat rw [hlist_add]
  constructor
  · change 2 * t9.1 = _
    rw [ht9.1, ht8.1, ht7.1, ht6.1, ht5.1, ht4.1, ht3.1, ht2.1, ht1.1, ht0.1]
    ring
  · change t9.2 = _
    rw [ht9.2, ht8.2, ht7.2, ht6.2, ht5.2, ht4.2, ht3.2, ht2.2, ht1.2, ht0.2]
    ring

/-! ### Section 6: Symmetry-Reduced Fast Pattern Detectors -/

@[inline] def allDiff5 (a b c d e : ℕ) : Bool :=
  a != b && a != c && a != d && a != e &&
  b != c && b != d && b != e &&
  c != d && c != e && d != e

@[inline] def allDiff6 (a b c d e f : ℕ) : Bool :=
  a != b && a != c && a != d && a != e && a != f &&
  b != c && b != d && b != e && b != f &&
  c != d && c != e && c != f &&
  d != e && d != f && e != f

private lemma mem_allVPerms5_of_nodup (v0 v1 v2 v3 v4 : Fin 5)
    (hnd : [v0, v1, v2, v3, v4].Nodup) :
    (v0, v1, v2, v3, v4) ∈ allVPerms5 := by
  have hall : ∀ a b c d e : Fin 5, [a, b, c, d, e].Nodup → (a, b, c, d, e) ∈ allVPerms5 := by
    decide +kernel
  exact hall v0 v1 v2 v3 v4 hnd

private lemma hasRainbow_K4Minus_of_tuple {p : Pat5} (v0 v1 v2 v3 v4 : Fin 5)
    (hnd : [v0, v1, v2, v3, v4].Nodup)
    (hd : allDiff5 (p.edge v0 v1) (p.edge v0 v2) (p.edge v0 v3) (p.edge v1 v2) (p.edge v1 v3) = true) :
    p.HasRainbow graphK4Minus := by
  apply patHasK4Minus_of_bool
  unfold patHasK4MinusBool
  rw [List.any_eq_true]
  exact ⟨(v0, v1, v2, v3, v4), mem_allVPerms5_of_nodup v0 v1 v2 v3 v4 hnd, hd⟩

private lemma hasRainbow_C5_of_tuple {p : Pat5} (v0 v1 v2 v3 v4 : Fin 5)
    (hnd : [v0, v1, v2, v3, v4].Nodup)
    (hd : allDiff5 (p.edge v0 v1) (p.edge v1 v2) (p.edge v2 v3) (p.edge v3 v4) (p.edge v4 v0) = true) :
    p.HasRainbow graphC5 := by
  apply patHasC5_of_bool
  unfold patHasC5Bool
  rw [List.any_eq_true]
  exact ⟨(v0, v1, v2, v3, v4), mem_allVPerms5_of_nodup v0 v1 v2 v3 v4 hnd, hd⟩

private lemma hasRainbow_House_of_tuple {p : Pat5} (v0 v1 v2 v3 v4 : Fin 5)
    (hnd : [v0, v1, v2, v3, v4].Nodup)
    (hd : allDiff6 (p.edge v0 v1) (p.edge v1 v2) (p.edge v2 v3) (p.edge v3 v0) (p.edge v0 v4) (p.edge v1 v4) = true) :
    p.HasRainbow graphHouse := by
  apply patHasHouse_of_bool
  unfold patHasHouseBool
  rw [List.any_eq_true]
  exact ⟨(v0, v1, v2, v3, v4), mem_allVPerms5_of_nodup v0 v1 v2 v3 v4 hnd, hd⟩

/-- Fast detector checking only the 30 distinct $K_4^-$ subgraphs of $K_5$. -/
def patHasK4MinusFast (p : Pat5) : Bool :=
  if !(4 ≤ p.e4 || 4 ≤ p.e5 || 4 ≤ p.e6 || 4 ≤ p.e7 || 4 ≤ p.e8 || 4 ≤ p.e9) then false
  else
    allDiff5 p.e0 p.e1 p.e2 p.e4 p.e5 ||
    allDiff5 p.e0 p.e1 p.e3 p.e4 p.e6 ||
    allDiff5 p.e0 p.e2 p.e3 p.e5 p.e6 ||
    allDiff5 p.e1 p.e0 p.e2 p.e4 p.e7 ||
    allDiff5 p.e1 p.e0 p.e3 p.e4 p.e8 ||
    allDiff5 p.e1 p.e2 p.e3 p.e7 p.e8 ||
    allDiff5 p.e2 p.e0 p.e1 p.e5 p.e7 ||
    allDiff5 p.e2 p.e0 p.e3 p.e5 p.e9 ||
    allDiff5 p.e2 p.e1 p.e3 p.e7 p.e9 ||
    allDiff5 p.e3 p.e0 p.e1 p.e6 p.e8 ||
    allDiff5 p.e3 p.e0 p.e2 p.e6 p.e9 ||
    allDiff5 p.e3 p.e1 p.e2 p.e8 p.e9 ||
    allDiff5 p.e4 p.e0 p.e5 p.e1 p.e7 ||
    allDiff5 p.e4 p.e0 p.e6 p.e1 p.e8 ||
    allDiff5 p.e4 p.e5 p.e6 p.e7 p.e8 ||
    allDiff5 p.e5 p.e0 p.e4 p.e2 p.e7 ||
    allDiff5 p.e5 p.e0 p.e6 p.e2 p.e9 ||
    allDiff5 p.e5 p.e4 p.e6 p.e7 p.e9 ||
    allDiff5 p.e6 p.e0 p.e4 p.e3 p.e8 ||
    allDiff5 p.e6 p.e0 p.e5 p.e3 p.e9 ||
    allDiff5 p.e6 p.e4 p.e5 p.e8 p.e9 ||
    allDiff5 p.e7 p.e1 p.e4 p.e2 p.e5 ||
    allDiff5 p.e7 p.e1 p.e8 p.e2 p.e9 ||
    allDiff5 p.e7 p.e4 p.e8 p.e5 p.e9 ||
    allDiff5 p.e8 p.e1 p.e4 p.e3 p.e6 ||
    allDiff5 p.e8 p.e1 p.e7 p.e3 p.e9 ||
    allDiff5 p.e8 p.e4 p.e7 p.e6 p.e9 ||
    allDiff5 p.e9 p.e2 p.e5 p.e3 p.e6 ||
    allDiff5 p.e9 p.e2 p.e7 p.e3 p.e8 ||
    allDiff5 p.e9 p.e5 p.e7 p.e6 p.e8

/-- Fast detector checking only the 12 distinct $C_5$ subgraphs of $K_5$. -/
def patHasC5Fast (p : Pat5) : Bool :=
  if !(4 ≤ p.e4 || 4 ≤ p.e5 || 4 ≤ p.e6 || 4 ≤ p.e7 || 4 ≤ p.e8 || 4 ≤ p.e9) then false
  else
    allDiff5 p.e0 p.e4 p.e7 p.e9 p.e3 ||
    allDiff5 p.e0 p.e4 p.e8 p.e9 p.e2 ||
    allDiff5 p.e0 p.e5 p.e7 p.e8 p.e3 ||
    allDiff5 p.e0 p.e5 p.e9 p.e8 p.e1 ||
    allDiff5 p.e0 p.e6 p.e8 p.e7 p.e2 ||
    allDiff5 p.e0 p.e6 p.e9 p.e7 p.e1 ||
    allDiff5 p.e1 p.e4 p.e5 p.e9 p.e3 ||
    allDiff5 p.e1 p.e4 p.e6 p.e9 p.e2 ||
    allDiff5 p.e1 p.e7 p.e5 p.e6 p.e3 ||
    allDiff5 p.e1 p.e8 p.e6 p.e5 p.e2 ||
    allDiff5 p.e2 p.e5 p.e4 p.e8 p.e3 ||
    allDiff5 p.e2 p.e7 p.e4 p.e6 p.e3

/-- Fast detector checking only the 60 distinct House subgraphs of $K_5$. -/
def patHasHouseFast (p : Pat5) : Bool :=
  if !(5 ≤ p.e5 || 5 ≤ p.e6 || 5 ≤ p.e7 || 5 ≤ p.e8 || 5 ≤ p.e9) then false
  else
    allDiff6 p.e0 p.e4 p.e7 p.e2 p.e3 p.e6 ||
    allDiff6 p.e0 p.e4 p.e8 p.e3 p.e2 p.e5 ||
    allDiff6 p.e0 p.e5 p.e7 p.e1 p.e3 p.e6 ||
    allDiff6 p.e0 p.e5 p.e9 p.e3 p.e1 p.e4 ||
    allDiff6 p.e0 p.e6 p.e8 p.e1 p.e2 p.e5 ||
    allDiff6 p.e0 p.e6 p.e9 p.e2 p.e1 p.e4 ||
    allDiff6 p.e1 p.e4 p.e5 p.e2 p.e3 p.e8 ||
    allDiff6 p.e1 p.e4 p.e6 p.e3 p.e2 p.e7 ||
    allDiff6 p.e1 p.e7 p.e5 p.e0 p.e3 p.e8 ||
    allDiff6 p.e1 p.e7 p.e9 p.e3 p.e0 p.e4 ||
    allDiff6 p.e1 p.e8 p.e6 p.e0 p.e2 p.e7 ||
    allDiff6 p.e1 p.e8 p.e9 p.e2 p.e0 p.e4 ||
    allDiff6 p.e2 p.e5 p.e4 p.e1 p.e3 p.e9 ||
    allDiff6 p.e2 p.e5 p.e6 p.e3 p.e1 p.e7 ||
    allDiff6 p.e2 p.e7 p.e4 p.e0 p.e3 p.e9 ||
    allDiff6 p.e2 p.e7 p.e8 p.e3 p.e0 p.e5 ||
    allDiff6 p.e2 p.e9 p.e6 p.e0 p.e1 p.e7 ||
    allDiff6 p.e2 p.e9 p.e8 p.e1 p.e0 p.e5 ||
    allDiff6 p.e3 p.e6 p.e4 p.e1 p.e2 p.e9 ||
    allDiff6 p.e3 p.e6 p.e5 p.e2 p.e1 p.e8 ||
    allDiff6 p.e3 p.e8 p.e4 p.e0 p.e2 p.e9 ||
    allDiff6 p.e3 p.e8 p.e7 p.e2 p.e0 p.e6 ||
    allDiff6 p.e3 p.e9 p.e5 p.e0 p.e1 p.e8 ||
    allDiff6 p.e3 p.e9 p.e7 p.e1 p.e0 p.e6 ||
    allDiff6 p.e4 p.e1 p.e2 p.e5 p.e6 p.e8 ||
    allDiff6 p.e4 p.e1 p.e3 p.e6 p.e5 p.e7 ||
    allDiff6 p.e4 p.e7 p.e2 p.e0 p.e6 p.e8 ||
    allDiff6 p.e4 p.e7 p.e9 p.e6 p.e0 p.e1 ||
    allDiff6 p.e4 p.e8 p.e3 p.e0 p.e5 p.e7 ||
    allDiff6 p.e4 p.e8 p.e9 p.e5 p.e0 p.e1 ||
    allDiff6 p.e5 p.e2 p.e1 p.e4 p.e6 p.e9 ||
    allDiff6 p.e5 p.e2 p.e3 p.e6 p.e4 p.e7 ||
    allDiff6 p.e5 p.e7 p.e1 p.e0 p.e6 p.e9 ||
    allDiff6 p.e5 p.e7 p.e8 p.e6 p.e0 p.e2 ||
    allDiff6 p.e5 p.e9 p.e3 p.e0 p.e4 p.e7 ||
    allDiff6 p.e5 p.e9 p.e8 p.e4 p.e0 p.e2 ||
    allDiff6 p.e6 p.e3 p.e1 p.e4 p.e5 p.e9 ||
    allDiff6 p.e6 p.e3 p.e2 p.e5 p.e4 p.e8 ||
    allDiff6 p.e6 p.e8 p.e1 p.e0 p.e5 p.e9 ||
    allDiff6 p.e6 p.e8 p.e7 p.e5 p.e0 p.e3 ||
    allDiff6 p.e6 p.e9 p.e2 p.e0 p.e4 p.e8 ||
    allDiff6 p.e6 p.e9 p.e7 p.e4 p.e0 p.e3 ||
    allDiff6 p.e7 p.e2 p.e0 p.e4 p.e8 p.e9 ||
    allDiff6 p.e7 p.e2 p.e3 p.e8 p.e4 p.e5 ||
    allDiff6 p.e7 p.e5 p.e0 p.e1 p.e8 p.e9 ||
    allDiff6 p.e7 p.e5 p.e6 p.e8 p.e1 p.e2 ||
    allDiff6 p.e7 p.e9 p.e3 p.e1 p.e4 p.e5 ||
    allDiff6 p.e7 p.e9 p.e6 p.e4 p.e1 p.e2 ||
    allDiff6 p.e8 p.e3 p.e0 p.e4 p.e7 p.e9 ||
    allDiff6 p.e8 p.e3 p.e2 p.e7 p.e4 p.e6 ||
    allDiff6 p.e8 p.e6 p.e0 p.e1 p.e7 p.e9 ||
    allDiff6 p.e8 p.e6 p.e5 p.e7 p.e1 p.e3 ||
    allDiff6 p.e8 p.e9 p.e2 p.e1 p.e4 p.e6 ||
    allDiff6 p.e8 p.e9 p.e5 p.e4 p.e1 p.e3 ||
    allDiff6 p.e9 p.e3 p.e0 p.e5 p.e7 p.e8 ||
    allDiff6 p.e9 p.e3 p.e1 p.e7 p.e5 p.e6 ||
    allDiff6 p.e9 p.e6 p.e0 p.e2 p.e7 p.e8 ||
    allDiff6 p.e9 p.e6 p.e4 p.e7 p.e2 p.e3 ||
    allDiff6 p.e9 p.e8 p.e1 p.e2 p.e5 p.e6 ||
    allDiff6 p.e9 p.e8 p.e4 p.e5 p.e2 p.e3

lemma patHasK4MinusFast_sound {p : Pat5} (h : patHasK4MinusFast p = true) :
    p.HasRainbow graphK4Minus := by
  unfold patHasK4MinusFast at h
  by_cases hg : (4 ≤ p.e4 || 4 ≤ p.e5 || 4 ≤ p.e6 || 4 ≤ p.e7 || 4 ≤ p.e8 || 4 ≤ p.e9) = true
  · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 3 4 1 2 0 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 3 4 0 2 1 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 3 4 0 1 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 2 4 1 3 0 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 2 4 0 3 1 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 2 4 0 1 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 2 3 1 4 0 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 2 3 0 4 1 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 2 3 0 1 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 1 4 2 3 0 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 1 4 0 3 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 1 4 0 2 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 1 3 2 4 0 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 1 3 0 4 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 1 3 0 2 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 1 2 3 4 0 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 1 2 0 4 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 1 2 0 3 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 0 4 2 3 1 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 0 4 1 3 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 0 4 1 2 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 0 3 2 4 1 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 0 3 1 4 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 0 3 1 2 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 0 2 3 4 1 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 0 2 1 4 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 0 2 1 3 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 0 1 3 4 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_K4Minus_of_tuple 0 1 2 4 3 (by decide) h
    exact hasRainbow_K4Minus_of_tuple 0 1 2 3 4 (by decide) h
  · simp [hg] at h

lemma patHasC5Fast_sound {p : Pat5} (h : patHasC5Fast p = true) :
    p.HasRainbow graphC5 := by
  unfold patHasC5Fast at h
  by_cases hg : (4 ≤ p.e4 || 4 ≤ p.e5 || 4 ≤ p.e6 || 4 ≤ p.e7 || 4 ≤ p.e8 || 4 ≤ p.e9) = true
  · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    swap; exact hasRainbow_C5_of_tuple 0 3 2 1 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_C5_of_tuple 0 3 1 2 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_C5_of_tuple 0 2 4 1 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_C5_of_tuple 0 2 3 1 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_C5_of_tuple 0 2 1 4 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_C5_of_tuple 0 2 1 3 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_C5_of_tuple 0 1 4 3 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_C5_of_tuple 0 1 4 2 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_C5_of_tuple 0 1 3 4 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_C5_of_tuple 0 1 3 2 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_C5_of_tuple 0 1 2 4 3 (by decide) h
    exact hasRainbow_C5_of_tuple 0 1 2 3 4 (by decide) h
  · simp [hg] at h

lemma patHasHouseFast_sound {p : Pat5} (h : patHasHouseFast p = true) :
    p.HasRainbow graphHouse := by
  unfold patHasHouseFast at h
  by_cases hg : (5 ≤ p.e5 || 5 ≤ p.e6 || 5 ≤ p.e7 || 5 ≤ p.e8 || 5 ≤ p.e9) = true
  · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 3 4 2 1 0 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 3 4 2 0 1 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 3 4 1 2 0 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 3 4 1 0 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 3 4 0 2 1 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 3 4 0 1 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 2 4 3 1 0 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 2 4 3 0 1 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 2 4 1 3 0 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 2 4 1 0 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 2 4 0 3 1 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 2 4 0 1 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 2 3 4 1 0 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 2 3 4 0 1 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 2 3 1 4 0 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 2 3 1 0 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 2 3 0 4 1 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 2 3 0 1 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 1 4 3 2 0 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 1 4 3 0 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 1 4 2 3 0 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 1 4 2 0 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 1 4 0 3 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 1 4 0 2 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 1 3 4 2 0 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 1 3 4 0 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 1 3 2 4 0 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 1 3 2 0 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 1 3 0 4 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 1 3 0 2 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 1 2 4 3 0 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 1 2 4 0 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 1 2 3 4 0 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 1 2 3 0 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 1 2 0 4 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 1 2 0 3 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 4 3 2 1 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 4 3 1 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 4 2 3 1 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 4 2 1 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 4 1 3 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 4 1 2 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 3 4 2 1 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 3 4 1 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 3 2 4 1 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 3 2 1 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 3 1 4 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 3 1 2 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 2 4 3 1 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 2 4 1 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 2 3 4 1 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 2 3 1 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 2 1 4 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 2 1 3 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 1 4 3 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 1 4 2 3 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 1 3 4 2 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 1 3 2 4 (by decide) h
    rcases h with h | h
    swap; exact hasRainbow_House_of_tuple 0 1 2 4 3 (by decide) h
    exact hasRainbow_House_of_tuple 0 1 2 3 4 (by decide) h
  · simp [hg] at h

/-! ### Section 7: Master Pure-Kernel Fast Certificate Bridge Theorems -/

/-- **Fast Pure-LP Certificate Bridge Theorem**:
Uses `Pat5Tree`, witness-stream RGS completeness, Bell-203 `YRowFn`, and single-pass `balAB20Fast`. -/
theorem hasRainbow_of_pureLP_fast {n m t k : ℕ} {H : SimpleGraph (Fin k)}
    (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (tree : Pat5Tree) (ws0 ws1 ws2 ws3 ws4 : WStream)
    (hasH : Pat5 → Bool) (yRow : YRowFn) (n₀ : ℕ)
    (hn0_ge5 : 5 ≤ n₀) (hn_ge : n₀ ≤ n)
    (hsound : ∀ p : Pat5, hasH p = true → p.HasRainbow H)
    (hcomplete : checkRGSWitness m tree ws0 ws1 ws2 ws3 ws4 = true)
    (hyS3 : checkYRowS3 yRow = true)
    (hcert : tree.all (fun p =>
      if hasH p then true
      else
        let ab := balAB20Fast m yRow p
        decide (0 < ab.1 ∧ ((n₀ : ℤ) - 4) * ab.1 > ab.2)) = true) :
    HasRainbow c H := by
  by_contra hno
  have hn5 : 5 ≤ n := le_trans hn0_ge5 hn_ge
  let yW := yWOfRow yRow
  have hpos_all : ∀ u ∈ U5 n,
      0 < (n - 4 : ℤ) * balA120 m yW (extractPat5 c u) - balB120 m yW (extractPat5 c u) := by
    intro u hu
    have hu_inj : Function.Injective u := (mem_filter.mp hu).2
    let p := extractPat5 c u
    rcases exists_canon5 p (extractPat5_valid c u) with ⟨π, σ, hval, hrgs, hmin⟩
    let q := (permPat5 π p).map (permFun σ)
    have hq_mem : tree.Mem q := mem_of_checkRGSWitness hcomplete q hval hrgs hmin
    have hq_noH : hasH q = false := by
      by_contra h
      have ht' : hasH q = true := by cases h1 : hasH q <;> simp_all
      have hrq : q.HasRainbow H := hsound q ht'
      have hrp : p.HasRainbow H :=
        Pat5.hasRainbow_perm π (Pat5.hasRainbow_recolor (permFun_injective σ) hrq)
      exact hno (hasRainbow_of_extractPat5 hu_inj hrp)
    have hball := Pat5Tree.all_sound hcert q hq_mem
    rw [hq_noH] at hball
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hball
    rw [balAB20Fast_eq m yRow hyS3 q] at hball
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

/-- **Fast `rain`-PSD Certificate Bridge Theorem (`m = 5`, Pure Integer)**:
Uses `Pat5Tree`, witness-stream RGS completeness, Bell-203 `YRowFn`, single-pass `balAB20Fast`,
and fused 10-triangle `Vec5`-cube `rainEvalPack`. -/
theorem hasRainbow_of_rainPSD_fast {n t k : ℕ} {H : SimpleGraph (Fin k)}
    (c : BalancedColoring n 5 t) (hn : n = 5 * t + 1)
    (tree : Pat5Tree) (ws0 ws1 ws2 ws3 ws4 : WStream)
    (hasH : Pat5 → Bool) (yRow : YRowFn)
    (ws : List ℤ) (pack : Cut5 (List ℤ)) (n₀ : ℕ)
    (hn0_ge5 : 5 ≤ n₀) (hn_ge : n₀ ≤ n)
    (hsound : ∀ p : Pat5, hasH p = true → p.HasRainbow H)
    (hcomplete : checkRGSWitness 5 tree ws0 ws1 ws2 ws3 ws4 = true)
    (hyS3 : checkYRowS3 yRow = true)
    (hw_pos : ws.all (fun w => decide (0 ≤ w)) = true)
    (hpack_len : Cut5.allLen ws.length pack = true)
    (hcert : tree.all (fun p =>
      if hasH p then true
      else
        let ab := balAB20Fast 5 yRow p
        let sd := rainEvalPack ws pack p
        let gap2 := 2 * ab.1 - sd.1
        let e4_2 := 2 * ab.2 + sd.2
        decide (0 < gap2 ∧ ((n₀ : ℤ) - 4) * gap2 > e4_2)) = true) :
    HasRainbow c H := by
  by_contra hno
  have hn5 : 5 ≤ n := le_trans hn0_ge5 hn_ge
  let yW := yWOfRow yRow
  let psdSum (p : Pat5) : ℤ :=
    ((List.range ws.length).map fun i =>
      ws.getD i 0 * ((n - 4 : ℤ) * rainS5 (vCutOfPack pack i) p + rainD4 (vCutOfPack pack i) p)).sum
  have hpsd_nonneg : 0 ≤ ∑ u ∈ U5 n, psdSum (extractPat5 c u) := by
    have hswap : ∀ l : List ℕ,
        ∑ u ∈ U5 n, (l.map fun i =>
          ws.getD i 0 * ((n - 4 : ℤ) * rainS5 (vCutOfPack pack i) (extractPat5 c u) +
                         rainD4 (vCutOfPack pack i) (extractPat5 c u))).sum =
        (l.map fun i =>
          ws.getD i 0 * ∑ u ∈ U5 n, ((n - 4 : ℤ) * rainS5 (vCutOfPack pack i) (extractPat5 c u) +
                                     rainD4 (vCutOfPack pack i) (extractPat5 c u))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons idx rest ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    rw [show (∑ u ∈ U5 n, psdSum (extractPat5 c u)) = _ from hswap (List.range ws.length)]
    refine List.sum_nonneg ?_
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hi_lt : i < ws.length := List.mem_range.mp hi
    have hget : ws.getD i 0 = ws[i] := by simp [List.getD, hi_lt]
    have hw : 0 ≤ ws.getD i 0 := by
      rw [hget]
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hw_pos ws[i] (List.getElem_mem hi_lt))
    exact mul_nonneg hw (sum_rain_psd_nonneg c hn5 (vCutOfPack pack i))
  have htotal_le : ∑ u ∈ U5 n,
      (2 * ((n - 4 : ℤ) * balA120 5 yW (extractPat5 c u) - balB120 5 yW (extractPat5 c u)) -
       6 * psdSum (extractPat5 c u)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_balance_eq_zero c hn hn5 yW]
    linarith
  have hpos_all : ∀ u ∈ U5 n,
      0 < 2 * ((n - 4 : ℤ) * balA120 5 yW (extractPat5 c u) - balB120 5 yW (extractPat5 c u)) -
          6 * psdSum (extractPat5 c u) := by
    intro u hu
    have hu_inj : Function.Injective u := (mem_filter.mp hu).2
    let p := extractPat5 c u
    have hp_val : p.Valid 5 := extractPat5_valid c u
    rcases exists_canon5 p hp_val with ⟨π, σ, hval, hrgs, hmin⟩
    let q := (permPat5 π p).map (permFun σ)
    have hq_mem : tree.Mem q := mem_of_checkRGSWitness hcomplete q hval hrgs hmin
    have hq_noH : hasH q = false := by
      by_contra h
      have ht' : hasH q = true := by cases h1 : hasH q <;> simp_all
      have hrq : q.HasRainbow H := hsound q ht'
      have hrp : p.HasRainbow H :=
        Pat5.hasRainbow_perm π (Pat5.hasRainbow_recolor (permFun_injective σ) hrq)
      exact hno (hasRainbow_of_extractPat5 hu_inj hrp)
    have hball := Pat5Tree.all_sound hcert q hq_mem
    rw [hq_noH] at hball
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hball
    rw [balAB20Fast_eq 5 yRow hyS3 q] at hball
    rcases hball with ⟨hgap_pos, hgap_n0⟩
    have hA : balA120 5 yW p = 6 * balA20Fast 5 yW q := by
      rw [← balA120_perm 5 yW π p, ← balA120_recolor yW σ (permPat5 π p), balA120_eq_six_mul_fast]
    have hB : balB120 5 yW p = 6 * balB20Fast 5 yW q := by
      rw [← balB120_perm 5 yW π p, ← balB120_recolor yW σ (permPat5 π p), balB120_eq_six_mul_fast]
    have hpack := rainEvalPack_eq ws pack hpack_len hval
    have hpsd_eq : psdSum p =
        (n - 4 : ℤ) * (rainEvalPack ws pack q).1 + (rainEvalPack ws pack q).2 := by
      rw [hpack.1, hpack.2]
      have hlin : ∀ (l : List ℕ),
          (l.map fun i => ws.getD i 0 * ((n - 4 : ℤ) * rainS5 (vCutOfPack pack i) p + rainD4 (vCutOfPack pack i) p)).sum =
          (n - 4 : ℤ) * (l.map fun i => ws.getD i 0 * rainS5 (vCutOfPack pack i) q).sum +
          (l.map fun i => ws.getD i 0 * rainD4 (vCutOfPack pack i) q).sum := by
        intro l
        induction l with
        | nil => simp
        | cons idx rest ih =>
            have hinvS : rainS5 (vCutOfPack pack idx) p = rainS5 (vCutOfPack pack idx) q := by
              rw [← rainS5_perm _ π p, ← rainS5_recolor _ σ (permPat5_valid π hp_val)]
            have hinvD : rainD4 (vCutOfPack pack idx) p = rainD4 (vCutOfPack pack idx) q := by
              rw [← rainD4_perm _ π p, ← rainD4_recolor _ σ (permPat5_valid π hp_val)]
            simp only [List.map_cons, List.sum_cons]
            rw [ih, hinvS, hinvD]
            ring
      exact hlin (List.range ws.length)
    rw [hA, hB, hpsd_eq]
    have hn_le : (n₀ : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn_ge
    nlinarith
  have hsum_pos : 0 < ∑ u ∈ U5 n,
      (2 * ((n - 4 : ℤ) * balA120 5 yW (extractPat5 c u) - balB120 5 yW (extractPat5 c u)) -
       6 * psdSum (extractPat5 c u)) :=
    Finset.sum_pos hpos_all (card_U5_pos hn5)
  omega

end Erdos811
