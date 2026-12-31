import Erdos811.ShearerIndep
import Erdos811.TheoryOf811
import Erdos811.TheoryOf811Extensions
import Erdos811.ZeroDensityBarriers
import Erdos811.UniversalLawsTierA
import Erdos811.SlackEndToEnd
import Erdos811.CliqueMatchingLaw
import Erdos811.ConsumptionSubtractedAbel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Complete Multipartite Log-Saving Degeneracy Law (`MultipartiteMatchingLaw.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

Proves, for ALL `r ≥ 2`, ALL part sizes `a : Fin r → ℕ` with max part `B = a i_max`,
degeneracy `d = A = (∑ i, a i) - B` (`2 ≤ A`), edge count `e`, and **ALL `t ≥ 1`**:
1. **Exact Multipartite Identities:** `backDeg ≤ A` and `A * (A + B) ≤ 2 * e`.
2. **Theorem M0 (`hasRainbow_joinCliqueIndep_of_cube_and_log`):**
   If `16 * A³ ≤ m` and `60 * A² * B ≤ m * ln(A + 2)`, then `HasRainbow c (K_A + K̄_B)`
   (for `A < 10^8`: `ConsumptionSubtractedAbel.hasRainbow_consumption_general_178`;
    for `A ≥ 10^8`: simultaneous averaging over `W_S` of size `2A` + `V_valid(S)` +
    `tri(G_S) ≤ tri(G_{W_S}) ≤ 928 m A³ t³` + `ShearerIndep.shearer_subsample_indepSet_lb`
    with `D₀ = ⌊A^{1/4}⌋`!).
3. **Theorem M1 (`hasRainbow_multipartite_full_log`):**
   Full `O(d * e / ln(d + 2))` law whenever `B ≤ A` OR `A * ln(A + 2) ≤ 3 * B`!
4. **Theorem M2 (`hasRainbow_multipartite_all_cubeRootLog`):**
   **UNCONDITIONAL, ZERO MIDDLE-BAND GAP, ALL `r ≥ 2`, ALL `a`, ALL `t ≥ 1`:**
   `(3,200,000 * d * e)³ ≤ m³ * ln(d + 2) → HasRainbow c (graphMultipartite a)`!
5. Direct `FormalConjectures` bridge `fc_hasRainbow_multipartite_all_cubeRootLog`.
-/

namespace Erdos811.MultipartiteMatchingLaw

open Finset SimpleGraph Erdos811 Erdos811.ShearerIndep
open Erdos811.TheoryOf811 Erdos811.ZeroDensityBarriers Erdos811.EndToEnd
open scoped BigOperators

/-! ### 3. Part B — 87-Pattern Triangle Counting Table & Soundness -/

/-- Return `some (q, a1, b1)` if placing `v` after `seen` completes an edge `{v, q}` whose color
is already forced by a completed edge `{a1, b1}` inside `seen` in pattern `p`. -/
private def findWitness (p seen : List ℕ) (v : ℕ) : Option (ℕ × ℕ × ℕ) :=
  let p0 := 3 + p.getD 0 0
  let p1 := 3 + p.getD 1 0
  let p2 := 3 + p.getD 2 0
  let p3 := 3 + p.getD 3 0
  let p4 := 3 + p.getD 4 0
  let p5 := 3 + p.getD 5 0
  let pairs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
    [((0, p0), (1, p1)), ((1, p2), (2, p3)), ((2, p4), (0, p5))]
  pairs.findSome? fun ((a1, b1), (a2, b2)) =>
    if seen.contains a1 && seen.contains b1 then
      if v == a2 && seen.contains b2 && b2 != v then some (b2, a1, b1)
      else if v == b2 && seen.contains a2 && a2 != v then some (a2, a1, b1)
      else none
    else if seen.contains a2 && seen.contains b2 then
      if v == a1 && seen.contains b1 && b1 != v then some (b1, a2, b2)
      else if v == b1 && seen.contains a1 && a1 != v then some (a1, a2, b2)
      else none
    else none

/-- Count `(free, triggered)` steps along ordering `rem` starting from `seen`. -/
private def countSteps (p : List ℕ) (seen rem : List ℕ) : ℕ × ℕ :=
  match rem with
  | [] => (0, 0)
  | v :: vs =>
    let (en, et) := countSteps p (v :: seen) vs
    match findWitness p seen v with
    | some _ => (en, et + 1)
    | none => (en + 1, et)

/-- Check that a table row `(s, p, ord, en, et)` is a valid witness ordering. -/
private def checkRow (row : ℕ × List ℕ × List ℕ × ℕ × ℕ) : Bool :=
  let (s, p, ord, en, et) := row
  (p.length == 6) &&
  (p.all (fun x => x < s)) &&
  (ord.length == 3 + s) &&
  ord.Nodup &&
  (ord.all (fun x => x < 3 + s)) &&
  (countSteps p [] ord == (en, et))

/-- Generate all canonical restricted-growth strings of length `6` avoiding
`p0 = p5`, `p1 = p2`, `p3 = p4`. -/
private def genRGS (idx nb : ℕ) (cur : List ℕ) : List (List ℕ) :=
  match idx with
  | 0 =>
    let p := cur.reverse
    if p.getD 0 0 == p.getD 5 0 || p.getD 1 0 == p.getD 2 0 || p.getD 3 0 == p.getD 4 0 then []
    else [p]
  | k + 1 =>
    (List.range (nb + 1)).flatMap fun b => genRGS k (max nb (b + 1)) (b :: cur)

private def allRGS : List (List ℕ) := genRGS 6 0 []

private def table_s2 : List (ℕ × List ℕ × List ℕ × ℕ × ℕ) := [
  (2, [0, 0, 1, 0, 1, 1], [0, 3, 1, 2, 4], 3, 2),
  (2, [0, 0, 1, 1, 0, 1], [0, 3, 1, 2, 4], 3, 2),
  (2, [0, 1, 0, 0, 1, 1], [0, 1, 3, 2, 4], 3, 2),
  (2, [0, 1, 0, 1, 0, 1], [0, 1, 3, 4, 2], 3, 2)
]
private def table_s3c : List (ℕ × List ℕ × List ℕ × ℕ × ℕ) := [
  (3, [0, 0, 1, 1, 2, 2], [0, 3, 1, 4, 2, 5], 4, 2),
  (3, [0, 0, 1, 2, 1, 2], [0, 3, 1, 2, 4, 5], 4, 2),
  (3, [0, 1, 0, 1, 2, 2], [0, 1, 3, 4, 2, 5], 4, 2),
  (3, [0, 1, 0, 2, 1, 2], [0, 1, 2, 3, 4, 5], 4, 2),
  (3, [0, 1, 2, 0, 1, 2], [0, 1, 2, 3, 4, 5], 4, 2),
  (3, [0, 1, 2, 0, 2, 1], [0, 1, 2, 3, 4, 5], 4, 2),
  (3, [0, 1, 2, 1, 0, 2], [0, 1, 2, 3, 4, 5], 4, 2),
  (3, [0, 1, 2, 2, 0, 1], [0, 1, 3, 4, 2, 5], 4, 2)
]
private def table_s3d : List (ℕ × List ℕ × List ℕ × ℕ × ℕ) := [
  (3, [0, 0, 1, 0, 1, 2], [0, 3, 1, 2, 4, 5], 3, 3),
  (3, [0, 0, 1, 0, 2, 1], [0, 3, 1, 2, 4, 5], 3, 3),
  (3, [0, 0, 1, 0, 2, 2], [0, 3, 1, 5, 2, 4], 3, 3),
  (3, [0, 0, 1, 1, 0, 2], [0, 3, 1, 4, 2, 5], 3, 3),
  (3, [0, 0, 1, 1, 2, 1], [0, 3, 1, 4, 2, 5], 3, 3),
  (3, [0, 0, 1, 2, 0, 1], [0, 3, 1, 2, 4, 5], 3, 3),
  (3, [0, 0, 1, 2, 0, 2], [0, 3, 1, 2, 5, 4], 3, 3),
  (3, [0, 0, 1, 2, 1, 1], [0, 3, 1, 4, 2, 5], 3, 3),
  (3, [0, 1, 0, 0, 1, 2], [0, 1, 3, 2, 4, 5], 3, 3),
  (3, [0, 1, 0, 0, 2, 1], [0, 1, 3, 2, 4, 5], 3, 3),
  (3, [0, 1, 0, 0, 2, 2], [0, 5, 2, 3, 1, 4], 3, 3),
  (3, [0, 1, 0, 1, 0, 2], [0, 1, 3, 4, 2, 5], 3, 3),
  (3, [0, 1, 0, 1, 2, 1], [0, 1, 3, 4, 2, 5], 3, 3),
  (3, [0, 1, 0, 2, 0, 1], [0, 1, 3, 4, 2, 5], 3, 3),
  (3, [0, 1, 0, 2, 0, 2], [0, 2, 3, 5, 1, 4], 3, 3),
  (3, [0, 1, 0, 2, 1, 1], [0, 1, 4, 2, 3, 5], 3, 3),
  (3, [0, 1, 2, 0, 1, 1], [0, 1, 4, 2, 3, 5], 3, 3),
  (3, [0, 1, 2, 0, 2, 2], [0, 1, 5, 2, 3, 4], 3, 3),
  (3, [0, 1, 2, 1, 0, 1], [0, 1, 3, 4, 2, 5], 3, 3),
  (3, [0, 1, 2, 1, 2, 1], [0, 2, 4, 5, 1, 3], 3, 3),
  (3, [0, 1, 2, 1, 2, 2], [0, 1, 5, 2, 4, 3], 3, 3),
  (3, [0, 1, 2, 2, 0, 2], [0, 1, 5, 2, 3, 4], 3, 3),
  (3, [0, 1, 2, 2, 1, 1], [0, 4, 2, 5, 1, 3], 3, 3),
  (3, [0, 1, 2, 2, 1, 2], [0, 1, 5, 2, 4, 3], 3, 3)
]
private def table_s4 : List (ℕ × List ℕ × List ℕ × ℕ × ℕ) := [
  (4, [0, 0, 1, 0, 2, 3], [0, 3, 1, 2, 4, 5, 6], 4, 3),
  (4, [0, 0, 1, 1, 2, 3], [0, 3, 1, 4, 2, 5, 6], 4, 3),
  (4, [0, 0, 1, 2, 0, 3], [0, 3, 1, 2, 4, 5, 6], 4, 3),
  (4, [0, 0, 1, 2, 1, 3], [0, 3, 1, 2, 4, 5, 6], 4, 3),
  (4, [0, 0, 1, 2, 3, 1], [0, 3, 1, 2, 4, 5, 6], 4, 3),
  (4, [0, 0, 1, 2, 3, 2], [0, 3, 1, 2, 4, 5, 6], 4, 3),
  (4, [0, 0, 1, 2, 3, 3], [0, 3, 1, 6, 2, 4, 5], 4, 3),
  (4, [0, 1, 0, 0, 2, 3], [0, 1, 3, 2, 4, 5, 6], 4, 3),
  (4, [0, 1, 0, 1, 2, 3], [0, 1, 3, 4, 2, 5, 6], 4, 3),
  (4, [0, 1, 0, 2, 0, 3], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 0, 2, 1, 3], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 0, 2, 3, 1], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 0, 2, 3, 2], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 0, 2, 3, 3], [0, 1, 6, 2, 3, 4, 5], 4, 3),
  (4, [0, 1, 2, 0, 1, 3], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 0, 2, 3], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 0, 3, 1], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 0, 3, 2], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 0, 3, 3], [0, 1, 6, 2, 3, 4, 5], 4, 3),
  (4, [0, 1, 2, 1, 0, 3], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 1, 2, 3], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 1, 3, 1], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 1, 3, 2], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 1, 3, 3], [0, 1, 6, 2, 3, 4, 5], 4, 3),
  (4, [0, 1, 2, 2, 0, 3], [0, 1, 5, 2, 3, 4, 6], 4, 3),
  (4, [0, 1, 2, 2, 1, 3], [0, 1, 5, 2, 3, 4, 6], 4, 3),
  (4, [0, 1, 2, 2, 3, 1], [0, 1, 5, 2, 3, 4, 6], 4, 3),
  (4, [0, 1, 2, 2, 3, 2], [0, 1, 5, 2, 3, 4, 6], 4, 3),
  (4, [0, 1, 2, 2, 3, 3], [0, 6, 2, 5, 1, 3, 4], 4, 3),
  (4, [0, 1, 2, 3, 0, 1], [0, 1, 3, 4, 2, 5, 6], 4, 3),
  (4, [0, 1, 2, 3, 0, 2], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 3, 0, 3], [0, 1, 2, 3, 4, 6, 5], 4, 3),
  (4, [0, 1, 2, 3, 1, 1], [0, 1, 4, 2, 3, 5, 6], 4, 3),
  (4, [0, 1, 2, 3, 1, 2], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 3, 1, 3], [0, 1, 2, 3, 4, 6, 5], 4, 3),
  (4, [0, 1, 2, 3, 2, 1], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 3, 2, 2], [0, 1, 5, 2, 3, 4, 6], 4, 3),
  (4, [0, 1, 2, 3, 2, 3], [0, 2, 5, 6, 1, 3, 4], 4, 3)
]
private def table_s5 : List (ℕ × List ℕ × List ℕ × ℕ × ℕ) := [
  (5, [0, 0, 1, 2, 3, 4], [0, 3, 1, 2, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 0, 2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 2, 0, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 2, 1, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 2, 2, 3, 4], [0, 1, 5, 2, 3, 4, 6, 7], 5, 3),
  (5, [0, 1, 2, 3, 0, 4], [0, 1, 2, 3, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 2, 3, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 2, 3, 2, 4], [0, 1, 2, 3, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 2, 3, 4, 1], [0, 1, 2, 3, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 2, 3, 4, 2], [0, 1, 2, 3, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 2, 3, 4, 3], [0, 1, 2, 3, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 2, 3, 4, 4], [0, 1, 7, 2, 3, 4, 5, 6], 5, 3)
]
private def table_s6 : List (ℕ × List ℕ × List ℕ × ℕ × ℕ) := [
  (6, [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8], 6, 3)
]

private def allTable : List (ℕ × List ℕ × List ℕ × ℕ × ℕ) :=
  table_s2 ++ table_s3c ++ table_s3d ++ table_s4 ++ table_s5 ++ table_s6

private lemma check_s2 : table_s2.all checkRow = true := by decide
private lemma check_s3c : table_s3c.all checkRow = true := by decide
private lemma check_s3d : table_s3d.all checkRow = true := by decide
private lemma check_s4 : table_s4.all checkRow = true := by decide
private lemma check_s5 : table_s5.all checkRow = true := by decide
private lemma check_s6 : table_s6.all checkRow = true := by decide

private lemma check_all_covered :
    allRGS.all (fun p => allTable.any (fun r => r.2.1 == p && r.1 == (p.foldl max 0) + 1)) = true := by decide

private lemma check_table_all : allTable.all checkRow = true := by
  simp only [allTable, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨check_s2, check_s3c⟩, check_s3d⟩, check_s4⟩, check_s5⟩, check_s6⟩

/-- Check that `bs` is a valid restricted-growth continuation starting from next-available label `nb`. -/
private def isRGS : List ℕ → ℕ → Bool
  | [], _ => true
  | b :: bs, nb => (b ≤ nb) && isRGS bs (max nb (b + 1))

private def goRGS (idx nb : ℕ) (cur : List ℕ) : List (List ℕ) :=
  match idx with
  | 0 => [cur.reverse]
  | k + 1 => (List.range (nb + 1)).flatMap fun b => goRGS k (max nb (b + 1)) (b :: cur)

private lemma mem_goRGS_of_isRGS :
    ∀ (k nb : ℕ) (cur bs : List ℕ), bs.length = k → isRGS bs nb = true →
      cur.reverse ++ bs ∈ goRGS k nb cur := by
  intro k
  induction k with
  | zero =>
    intro nb cur bs hlen _
    cases bs with
    | nil => simp [goRGS]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro nb cur bs hlen hok
    cases bs with
    | nil => simp at hlen
    | cons b bs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [isRGS, Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [goRGS, List.mem_flatMap, List.mem_range]
      refine ⟨b, by omega, ?_⟩
      have h := ih (max nb (b + 1)) (b :: cur) bs' hlen hok.2
      simpa [List.reverse_cons, List.append_assoc] using h

private lemma genRGS_eq_filter :
    ∀ (k nb : ℕ) (cur : List ℕ),
      genRGS k nb cur =
        (goRGS k nb cur).filter (fun p =>
          !(p.getD 0 0 == p.getD 5 0 || p.getD 1 0 == p.getD 2 0 || p.getD 3 0 == p.getD 4 0)) := by
  intro k
  induction k with
  | zero =>
    intro nb cur
    simp only [genRGS, goRGS, List.filter_cons, List.filter_nil]
    by_cases h : (cur.reverse.getD 0 0 == cur.reverse.getD 5 0 ||
        cur.reverse.getD 1 0 == cur.reverse.getD 2 0 ||
        cur.reverse.getD 3 0 == cur.reverse.getD 4 0) = true
    · simp only [h, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    · simp only [h, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
  | succ k ih =>
    intro nb cur
    simp only [genRGS, goRGS, List.filter_flatMap]
    congr 1; funext b
    exact ih (max nb (b + 1)) (b :: cur)

/-- Canonicalize a list of values into `(rgs_indices, unique_list)`. -/
private def canonStep {α : Type*} [DecidableEq α] (acc : List α) (x : α) : List α × ℕ :=
  match acc.idxOf? x with
  | some i => (acc, i)
  | none => (acc ++ [x], acc.length)

private def canonList {α : Type*} [DecidableEq α] : List α → List α → List ℕ × List α
  | acc, [] => ([], acc)
  | acc, x :: xs =>
    let (acc1, i) := canonStep acc x
    let (is, acc2) := canonList acc1 xs
    (i :: is, acc2)

private lemma canonList_sound {α : Type*} [DecidableEq α] (d : α) :
    ∀ (xs acc : List α), acc.Nodup →
      let res := canonList acc xs
      res.1.length = xs.length ∧
      isRGS res.1 acc.length = true ∧
      res.2.Nodup ∧
      acc.length ≤ res.2.length ∧
      (∀ y ∈ res.2, y ∈ acc ∨ y ∈ xs) ∧
      (∀ i, i < acc.length → res.2.getD i d = acc.getD i d) ∧
      (∀ i, i < xs.length → res.1.getD i 0 < res.2.length ∧ res.2.getD (res.1.getD i 0) d = xs.getD i d) ∧
      (∀ j, acc.length ≤ j → j < res.2.length → ∃ i, i < xs.length ∧ res.1.getD i 0 = j) := by
  intro xs
  induction xs with
  | nil =>
    intro acc hnd
    refine ⟨rfl, rfl, hnd, le_rfl, fun y hy => Or.inl hy, fun _ _ => rfl,
      fun i hi => by simp at hi, fun j h1 h2 => by dsimp [canonList] at h2; omega⟩
  | cons x xs ih =>
    intro acc hnd
    cases hidx : acc.idxOf? x with
    | some i =>
      have hi_lt : i < acc.length := (List.idxOf?_eq_some_iff.mp hidx).1
      have hi_eq : acc.getD i d = x := by
        have hget := (List.idxOf?_eq_some_iff.mp hidx).2.1
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
        exact hget
      have hih := ih acc hnd
      have hmax : max acc.length (i + 1) = acc.length := Nat.max_eq_left (by omega)
      simp only [canonList, canonStep, hidx]
      refine ⟨by simp [hih.1], ?_, hih.2.2.1, hih.2.2.2.1, ?_, hih.2.2.2.2.2.1, ?_, ?_⟩
      · simp only [isRGS, Bool.and_eq_true, decide_eq_true_eq, hmax]
        exact ⟨Nat.le_of_lt hi_lt, hih.2.1⟩
      · intro y hy
        rcases hih.2.2.2.2.1 y hy with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem x h)
      · intro idx hlt
        cases idx with
        | zero =>
          simp only [List.getD_cons_zero]
          exact ⟨lt_of_lt_of_le hi_lt hih.2.2.2.1, by rw [hih.2.2.2.2.2.1 i hi_lt, hi_eq]⟩
        | succ k =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hlt
          simp only [List.getD_cons_succ]
          exact hih.2.2.2.2.2.2.1 k hlt
      · intro j hj1 hj2
        rcases hih.2.2.2.2.2.2.2 j hj1 hj2 with ⟨k, hk, hkeq⟩
        exact ⟨k + 1, by simp; omega, by simpa using hkeq⟩
    | none =>
      have hx_not : x ∉ acc := List.idxOf?_eq_none_iff.mp hidx
      have hnd1 : (acc ++ [x]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton x, fun a ha b hb hab => by
          rw [List.mem_singleton.mp hb] at hab
          exact hx_not (hab ▸ ha)⟩
      have hih := ih (acc ++ [x]) hnd1
      have hlen1 : (acc ++ [x]).length = acc.length + 1 := by simp
      have hmax : max acc.length (acc.length + 1) = acc.length + 1 := Nat.max_eq_right (Nat.le_succ _)
      simp only [canonList, canonStep, hidx]
      refine ⟨by simp [hih.1], ?_, hih.2.2.1, Nat.le_trans (Nat.le_succ _) (by
        have := hih.2.2.2.1; rw [hlen1] at this; exact this), ?_, ?_, ?_, ?_⟩
      · simp only [isRGS, Bool.and_eq_true, decide_eq_true_eq, hmax]
        exact ⟨le_rfl, by rw [← hlen1]; exact hih.2.1⟩
      · intro y hy
        rcases hih.2.2.2.2.1 y hy with h | h
        · rcases List.mem_append.mp h with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h2)))
        · exact Or.inr (List.mem_cons_of_mem x h)
      · intro i hi
        have h1 := hih.2.2.2.2.2.1 i (by rw [hlen1]; omega)
        rw [h1]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · intro idx hlt
        cases idx with
        | zero =>
          simp only [List.getD_cons_zero]
          refine ⟨by have := hih.2.2.2.1; rw [hlen1] at this; omega, ?_⟩
          have h1 := hih.2.2.2.2.2.1 acc.length (by rw [hlen1]; omega)
          rw [h1]
          simp [List.getD_eq_getElem?_getD]
        | succ k =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hlt
          simp only [List.getD_cons_succ]
          exact hih.2.2.2.2.2.2.1 k hlt
      · intro j hj1 hj2
        by_cases hj : j = acc.length
        · subst hj
          exact ⟨0, by simp, rfl⟩
        · rcases hih.2.2.2.2.2.2.2 j (by rw [hlen1]; omega) hj2 with ⟨k, hk, hkeq⟩
          exact ⟨k + 1, by simp; omega, hkeq⟩

/-- Pair constraint satisfaction for a tuple `f : Fin (3 + s) → Fin n` on pattern `p`. -/
private def satisfiesPat {n m t s : ℕ} (c : BalancedColoring n m t) (p : List ℕ)
    (f : Fin (3 + s) → Fin n) : Prop :=
  (∀ (i : Fin 3) (j : Fin s), f ⟨i.val, by omega⟩ ≠ f ⟨3 + j.val, by omega⟩) ∧
  (∀ (h0 : p.getD 0 0 < s) (h1 : p.getD 1 0 < s),
    c.color (f ⟨0, by omega⟩) (f ⟨3 + p.getD 0 0, by omega⟩) =
    c.color (f ⟨1, by omega⟩) (f ⟨3 + p.getD 1 0, by omega⟩)) ∧
  (∀ (h2 : p.getD 2 0 < s) (h3 : p.getD 3 0 < s),
    c.color (f ⟨1, by omega⟩) (f ⟨3 + p.getD 2 0, by omega⟩) =
    c.color (f ⟨2, by omega⟩) (f ⟨3 + p.getD 3 0, by omega⟩)) ∧
  (∀ (h4 : p.getD 4 0 < s) (h5 : p.getD 5 0 < s),
    c.color (f ⟨2, by omega⟩) (f ⟨3 + p.getD 4 0, by omega⟩) =
    c.color (f ⟨0, by omega⟩) (f ⟨3 + p.getD 5 0, by omega⟩))

/-- Soundness of `findWitness`: if it returns `some (q, a1, b1)`, any solution `f` forces
`f v ∈ c.colorNeighbors (f q) (c.color (f a1) (f b1))`. -/
private lemma findWitness_sound {n m t s : ℕ} (c : BalancedColoring n m t)
    (p seen : List ℕ) (hp : p.all (fun x => x < s) = true) (hplen : p.length = 6)
    (v q a1 b1 : ℕ) (hw : findWitness p seen v = some (q, a1, b1)) :
    q ∈ seen ∧ a1 ∈ seen ∧ b1 ∈ seen ∧ q ≠ v ∧
    ∃ (hv : v < 3 + s) (hq : q < 3 + s) (ha1 : a1 < 3 + s) (hb1 : b1 < 3 + s),
      ∀ f : Fin (3 + s) → Fin n, satisfiesPat c p f →
        f ⟨v, hv⟩ ∈ c.colorNeighbors (f ⟨q, hq⟩) (c.color (f ⟨a1, ha1⟩) (f ⟨b1, hb1⟩)) := by
  have hp_lt : ∀ idx, idx < 6 → p.getD idx 0 < s := fun idx hidx => by
    have h := List.all_eq_true.mp hp
    have hlen : idx < p.length := by omega
    have hm : p[idx]'hlen ∈ p := List.getElem_mem hlen
    have : p.getD idx 0 = p[idx]'hlen := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    exact this ▸ of_decide_eq_true (h _ hm)
  have hp0 := hp_lt 0 (by omega)
  have hp1 := hp_lt 1 (by omega)
  have hp2 := hp_lt 2 (by omega)
  have hp3 := hp_lt 3 (by omega)
  have hp4 := hp_lt 4 (by omega)
  have hp5 := hp_lt 5 (by omega)
  dsimp only [findWitness] at hw
  simp only [List.findSome?_cons, List.findSome?_nil] at hw
  have handle : ∀ (x1 y1 x2 y2 : ℕ)
      (hx1 : x1 < 3) (hx2 : x2 < 3) (hy1l : 3 ≤ y1) (hy1u : y1 < 3 + s) (hy2l : 3 ≤ y2) (hy2u : y2 < 3 + s),
      (∀ f, satisfiesPat c p f →
        c.color (f ⟨x1, by omega⟩) (f ⟨y1, hy1u⟩) =
        c.color (f ⟨x2, by omega⟩) (f ⟨y2, hy2u⟩)) →
      (if seen.contains x1 && seen.contains y1 then
        if v == x2 && seen.contains y2 && y2 != v then some (y2, x1, y1)
        else if v == y2 && seen.contains x2 && x2 != v then some (x2, x1, y1)
        else none
      else if seen.contains x2 && seen.contains y2 then
        if v == x1 && seen.contains y1 && y1 != v then some (y1, x2, y2)
        else if v == y1 && seen.contains x1 && x1 != v then some (x1, x2, y2)
        else none
      else none) = some (q, a1, b1) →
      q ∈ seen ∧ a1 ∈ seen ∧ b1 ∈ seen ∧ q ≠ v ∧
      ∃ (hv : v < 3 + s) (hq : q < 3 + s) (ha1 : a1 < 3 + s) (hb1 : b1 < 3 + s),
        ∀ f : Fin (3 + s) → Fin n, satisfiesPat c p f →
          f ⟨v, hv⟩ ∈ c.colorNeighbors (f ⟨q, hq⟩) (c.color (f ⟨a1, ha1⟩) (f ⟨b1, hb1⟩)) := by
    intro x1 y1 x2 y2 hx1 hx2 hy1l hy1u hy2l hy2u hcol hif
    have hmem : ∀ u, seen.contains u = true → u ∈ seen := fun u hu => List.contains_iff_mem.mp hu
    split_ifs at hif with hA hB hC hD hE hF
    · rcases Prod.mk.inj (Option.some.inj hif) with ⟨rfl, hp_eq⟩
      rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hA hB
      rcases hB with ⟨⟨hv_eq, hy2s⟩, hne⟩
      have hv_lt : v < 3 + s := by rw [hv_eq]; omega
      refine ⟨hmem _ hy2s, hmem _ hA.1, hmem _ hA.2, hne, hv_lt, hy2u, by omega, hy1u, ?_⟩
      intro f hf
      rw [c.mem_colorNeighbors]
      refine ⟨(hf.1 ⟨x2, hx2⟩ ⟨y2 - 3, by omega⟩ |> fun h => by
        simpa [hv_eq, show 3 + (y2 - 3) = y2 by omega] using h), ?_⟩
      have hv_f : f ⟨v, hv_lt⟩ = f ⟨x2, by omega⟩ := by congr 1; exact Fin.ext hv_eq
      rw [hv_f, c.symm, (hcol f hf).symm]
    · rcases Prod.mk.inj (Option.some.inj hif) with ⟨rfl, hp_eq⟩
      rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hA hC
      rcases hC with ⟨⟨hv_eq, hx2s⟩, hne⟩
      have hv_lt : v < 3 + s := by rw [hv_eq]; exact hy2u
      refine ⟨hmem _ hx2s, hmem _ hA.1, hmem _ hA.2, hne, hv_lt, by omega, by omega, hy1u, ?_⟩
      intro f hf
      rw [c.mem_colorNeighbors]
      refine ⟨(hf.1 ⟨x2, hx2⟩ ⟨y2 - 3, by omega⟩ |> fun h => by
        simpa [hv_eq, show 3 + (y2 - 3) = y2 by omega] using h.symm), ?_⟩
      have hv_f : f ⟨v, hv_lt⟩ = f ⟨y2, hy2u⟩ := by congr 1; exact Fin.ext hv_eq
      rw [hv_f]; exact (hcol f hf).symm
    · rcases Prod.mk.inj (Option.some.inj hif) with ⟨rfl, hp_eq⟩
      rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hD hE
      rcases hE with ⟨⟨hv_eq, hy1s⟩, hne⟩
      have hv_lt : v < 3 + s := by rw [hv_eq]; omega
      refine ⟨hmem _ hy1s, hmem _ hD.1, hmem _ hD.2, hne, hv_lt, hy1u, by omega, hy2u, ?_⟩
      intro f hf
      rw [c.mem_colorNeighbors]
      refine ⟨(hf.1 ⟨x1, hx1⟩ ⟨y1 - 3, by omega⟩ |> fun h => by
        simpa [hv_eq, show 3 + (y1 - 3) = y1 by omega] using h), ?_⟩
      have hv_f : f ⟨v, hv_lt⟩ = f ⟨x1, by omega⟩ := by congr 1; exact Fin.ext hv_eq
      rw [hv_f, c.symm, hcol f hf]
    · rcases Prod.mk.inj (Option.some.inj hif) with ⟨rfl, hp_eq⟩
      rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hD hF
      rcases hF with ⟨⟨hv_eq, hx1s⟩, hne⟩
      have hv_lt : v < 3 + s := by rw [hv_eq]; exact hy1u
      refine ⟨hmem _ hx1s, hmem _ hD.1, hmem _ hD.2, hne, hv_lt, by omega, by omega, hy2u, ?_⟩
      intro f hf
      rw [c.mem_colorNeighbors]
      refine ⟨(hf.1 ⟨x1, hx1⟩ ⟨y1 - 3, by omega⟩ |> fun h => by
        simpa [hv_eq, show 3 + (y1 - 3) = y1 by omega] using h.symm), ?_⟩
      have hv_f : f ⟨v, hv_lt⟩ = f ⟨y1, hy1u⟩ := by congr 1; exact Fin.ext hv_eq
      rw [hv_f]; exact hcol f hf
  cases h1 : (if seen.contains 0 && seen.contains (3 + p.getD 0 0) then
      if v == 1 && seen.contains (3 + p.getD 1 0) && (3 + p.getD 1 0) != v then some (3 + p.getD 1 0, 0, 3 + p.getD 0 0)
      else if v == 3 + p.getD 1 0 && seen.contains 1 && 1 != v then some (1, 0, 3 + p.getD 0 0)
      else none
    else if seen.contains 1 && seen.contains (3 + p.getD 1 0) then
      if v == 0 && seen.contains (3 + p.getD 0 0) && (3 + p.getD 0 0) != v then some (3 + p.getD 0 0, 1, 3 + p.getD 1 0)
      else if v == 3 + p.getD 0 0 && seen.contains 0 && 0 != v then some (0, 1, 3 + p.getD 1 0)
      else none
    else none) with
  | some val =>
    rw [h1] at hw; dsimp at hw; rw [Option.some.inj hw] at h1
    exact handle 0 (3 + p.getD 0 0) 1 (3 + p.getD 1 0) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (fun f hf => hf.2.1 hp0 hp1) h1
  | none =>
    rw [h1] at hw; dsimp at hw
    cases h2 : (if seen.contains 1 && seen.contains (3 + p.getD 2 0) then
        if v == 2 && seen.contains (3 + p.getD 3 0) && (3 + p.getD 3 0) != v then some (3 + p.getD 3 0, 1, 3 + p.getD 2 0)
        else if v == 3 + p.getD 3 0 && seen.contains 2 && 2 != v then some (2, 1, 3 + p.getD 2 0)
        else none
      else if seen.contains 2 && seen.contains (3 + p.getD 3 0) then
        if v == 1 && seen.contains (3 + p.getD 2 0) && (3 + p.getD 2 0) != v then some (3 + p.getD 2 0, 2, 3 + p.getD 3 0)
        else if v == 3 + p.getD 2 0 && seen.contains 1 && 1 != v then some (1, 2, 3 + p.getD 3 0)
        else none
      else none) with
    | some val =>
      rw [h2] at hw; dsimp at hw; rw [Option.some.inj hw] at h2
      exact handle 1 (3 + p.getD 2 0) 2 (3 + p.getD 3 0) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun f hf => hf.2.2.1 hp2 hp3) h2
    | none =>
      rw [h2] at hw; dsimp at hw
      have hw3 : (if seen.contains 2 && seen.contains (3 + p.getD 4 0) then
          if v == 0 && seen.contains (3 + p.getD 5 0) && (3 + p.getD 5 0) != v then some (3 + p.getD 5 0, 2, 3 + p.getD 4 0)
          else if v == 3 + p.getD 5 0 && seen.contains 0 && 0 != v then some (0, 2, 3 + p.getD 4 0)
          else none
        else if seen.contains 0 && seen.contains (3 + p.getD 5 0) then
          if v == 2 && seen.contains (3 + p.getD 4 0) && (3 + p.getD 4 0) != v then some (3 + p.getD 4 0, 0, 3 + p.getD 5 0)
          else if v == 3 + p.getD 4 0 && seen.contains 2 && 2 != v then some (2, 0, 3 + p.getD 5 0)
          else none
        else none) = some (q, a1, b1) := by
        cases h3 : (if seen.contains 2 && seen.contains (3 + p.getD 4 0) then
            if v == 0 && seen.contains (3 + p.getD 5 0) && (3 + p.getD 5 0) != v then some (3 + p.getD 5 0, 2, 3 + p.getD 4 0)
            else if v == 3 + p.getD 5 0 && seen.contains 0 && 0 != v then some (0, 2, 3 + p.getD 4 0)
            else none
          else if seen.contains 0 && seen.contains (3 + p.getD 5 0) then
            if v == 2 && seen.contains (3 + p.getD 4 0) && (3 + p.getD 4 0) != v then some (3 + p.getD 4 0, 0, 3 + p.getD 5 0)
            else if v == 3 + p.getD 4 0 && seen.contains 2 && 2 != v then some (2, 0, 3 + p.getD 5 0)
            else none
          else none) with
        | none => rw [h3] at hw; cases hw
        | some val => rw [h3] at hw; exact hw
      exact handle 2 (3 + p.getD 4 0) 0 (3 + p.getD 5 0) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun f hf => hf.2.2.2 hp4 hp5) hw3

open Classical in
/-- General step-induction bound for any verified row `(s, p, ord, en, et)`. -/
private lemma card_pat_solutions_le {n m t s en et : ℕ} (c : BalancedColoring n m t)
    (p ord : List ℕ) (hck : checkRow (s, p, ord, en, et) = true) :
    (Finset.univ.filter (fun f : Fin (3 + s) → Fin n => satisfiesPat c p f)).card ≤
      n ^ en * t ^ et := by
  simp only [checkRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨hplen, hpall⟩, hordlen⟩, hordnd⟩, hordlt⟩, hcnt⟩
  let Sol : Finset (Fin (3 + s) → Fin n) := Finset.univ.filter (satisfiesPat c p)
  have hstep : ∀ (rem seen : List ℕ),
      (∀ v ∈ rem, v < 3 + s) →
      (∀ i : Fin (3 + s), i.val ∈ seen ∨ i.val ∈ rem) →
      ∀ g : Fin (3 + s) → Fin n,
        (Sol.filter (fun f => ∀ i : Fin (3 + s), i.val ∈ seen → f i = g i)).card ≤
          n ^ (countSteps p seen rem).1 * t ^ (countSteps p seen rem).2 := by
    intro rem
    induction rem with
    | nil =>
      intro seen _ hcov g
      have hsub : Sol.filter (fun f => ∀ i : Fin (3 + s), i.val ∈ seen → f i = g i) ⊆ {g} := by
        intro f hf; rw [mem_singleton]; funext i
        have hi : i.val ∈ seen := (hcov i).resolve_right (by simp)
        exact (mem_filter.mp hf).2 i hi
      calc _ ≤ ({g} : Finset _).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton g
        _ = n ^ (countSteps p seen []).1 * t ^ (countSteps p seen []).2 := by simp [countSteps]
    | cons v vs ih =>
      intro seen hremlt hcov g
      have hv_lt : v < 3 + s := hremlt v (List.mem_cons_self ..)
      let vi : Fin (3 + s) := ⟨v, hv_lt⟩
      let E := Sol.filter (fun f => ∀ i : Fin (3 + s), i.val ∈ seen → f i = g i)
      have hcov' : ∀ i : Fin (3 + s), i.val ∈ v :: seen ∨ i.val ∈ vs := fun i => by
        rcases hcov i with h | h
        · exact Or.inl (List.mem_cons_of_mem v h)
        · rcases List.mem_cons.mp h with heq | h'
          · exact Or.inl (heq ▸ List.mem_cons_self ..)
          · exact Or.inr h'
      have hvs_lt : ∀ w ∈ vs, w < 3 + s := fun w hw => hremlt w (List.mem_cons_of_mem v hw)
      have hfiber_le : ∀ x : Fin n,
          (E.filter (fun f => f vi = x)).card ≤
            n ^ (countSteps p (v :: seen) vs).1 * t ^ (countSteps p (v :: seen) vs).2 := by
        intro x
        have hsub : E.filter (fun f => f vi = x) ⊆
            Sol.filter (fun f => ∀ i : Fin (3 + s), i.val ∈ v :: seen → f i = Function.update g vi x i) := by
          intro f hf
          rcases mem_filter.mp hf with ⟨hfE, hfx⟩
          rcases mem_filter.mp hfE with ⟨hfS, hfg⟩
          refine mem_filter.mpr ⟨hfS, fun i hi => ?_⟩
          by_cases hiv : i = vi
          · subst hiv; simp [hfx]
          · rw [Function.update_of_ne hiv]
            rcases List.mem_cons.mp hi with heq | hs
            · exact absurd (Fin.ext heq) hiv
            · exact hfg i hs
        exact (Finset.card_le_card hsub).trans (ih (v :: seen) hvs_lt hcov' (Function.update g vi x))
      cases hfw : findWitness p seen v with
      | none =>
        have hpart : E.card = ∑ x : Fin n, (E.filter (fun f => f vi = x)).card := by
          simpa using (Finset.card_eq_sum_card_fiberwise (f := fun f : Fin (3 + s) → Fin n => f vi)
            (s := E) (t := Finset.univ) (fun _ _ => mem_univ _))
        rw [hpart]
        calc ∑ x : Fin n, (E.filter (fun f => f vi = x)).card
            ≤ ∑ _x : Fin n, n ^ (countSteps p (v :: seen) vs).1 * t ^ (countSteps p (v :: seen) vs).2 :=
              Finset.sum_le_sum fun x _ => hfiber_le x
          _ = n * (n ^ (countSteps p (v :: seen) vs).1 * t ^ (countSteps p (v :: seen) vs).2) := by simp
          _ = n ^ (countSteps p seen (v :: vs)).1 * t ^ (countSteps p seen (v :: vs)).2 := by
              simp only [countSteps, hfw, pow_succ']; ring
      | some w =>
        rcases w with ⟨q, a1, b1⟩
        have hps : p.all (fun x => x < s) = true := List.all_eq_true.mpr hpall
        rcases findWitness_sound c p seen hps hplen v q a1 b1 hfw with
          ⟨hq_mem, ha1_mem, hb1_mem, _, hv', hq', ha1', hb1', hsound⟩
        let allowed := c.colorNeighbors (g ⟨q, hq'⟩) (c.color (g ⟨a1, ha1'⟩) (g ⟨b1, hb1'⟩))
        have hmap : ∀ f ∈ E, f vi ∈ allowed := fun f hf => by
          rcases mem_filter.mp hf with ⟨hfS, hfg⟩
          have hs := hsound f (mem_filter.mp hfS).2
          rw [hfg ⟨q, hq'⟩ hq_mem, hfg ⟨a1, ha1'⟩ ha1_mem, hfg ⟨b1, hb1'⟩ hb1_mem] at hs
          exact hs
        have hpart : E.card = ∑ x ∈ allowed, (E.filter (fun f => f vi = x)).card :=
          Finset.card_eq_sum_card_fiberwise (f := fun f : Fin (3 + s) → Fin n => f vi) hmap
        rw [hpart]
        calc ∑ x ∈ allowed, (E.filter (fun f => f vi = x)).card
            ≤ ∑ _x ∈ allowed, n ^ (countSteps p (v :: seen) vs).1 * t ^ (countSteps p (v :: seen) vs).2 :=
              Finset.sum_le_sum fun x _ => hfiber_le x
          _ = allowed.card * (n ^ (countSteps p (v :: seen) vs).1 * t ^ (countSteps p (v :: seen) vs).2) := by
              simp
          _ = t * (n ^ (countSteps p (v :: seen) vs).1 * t ^ (countSteps p (v :: seen) vs).2) := by
              rw [c.card_colorNeighbors]
          _ = n ^ (countSteps p seen (v :: vs)).1 * t ^ (countSteps p seen (v :: vs)).2 := by
              simp only [countSteps, hfw, pow_succ']; ring
  have hord_cov : ∀ i : Fin (3 + s), i.val ∈ ([] : List ℕ) ∨ i.val ∈ ord := by
    intro i; right
    have hsub : ord.toFinset ⊆ Finset.range (3 + s) := fun x hx =>
      Finset.mem_range.mpr (by simpa using hordlt x (List.mem_toFinset.mp hx))
    have hcard : ord.toFinset.card = (Finset.range (3 + s)).card := by
      rw [List.toFinset_card_of_nodup (of_decide_eq_true hordnd), hordlen, Finset.card_range]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    exact List.mem_toFinset.mp (heq.symm ▸ Finset.mem_range.mpr i.isLt)
  by_cases hn0 : n = 0
  · subst hn0
    have hemp : Sol = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun f _ => (f ⟨0, by omega⟩).elim0
    change Sol.card ≤ 0 ^ en * t ^ et
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hfinal := hstep ord [] (fun v hv => by simpa using hordlt v hv) hord_cov
      (fun _ => ⟨0, hpos⟩)
    rw [hcnt] at hfinal
    convert hfinal using 2
    ext f; simp [Sol]

/-! ### 4. Conflict Graph `G_A` and Exact Averaging Bounds -/

/-- Vertices outside `A` whose `a` edges into `A` have pairwise distinct colors. -/
private def Vgood {n m t : ℕ} (c : BalancedColoring n m t) (A : Finset (Fin n)) : Finset (Fin n) :=
  (Finset.univ \ A).filter (fun v => ∀ u₁ ∈ A, ∀ u₂ ∈ A, u₁ ≠ u₂ → c.color v u₁ ≠ c.color v u₂)

/-- Conflict graph `G_A`: two distinct vertices `x, y` conflict iff `∃ u, w ∈ A, c(x,u) = c(y,w)`. -/
private def GA {n m t : ℕ} (c : BalancedColoring n m t) (A : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∃ u ∈ A, ∃ w ∈ A, c.color x u = c.color y w
  symm := ⟨fun _ _ ⟨hne, u, hu, w, hw, hc⟩ => ⟨hne.symm, w, hw, u, hu, hc.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private instance {n m t : ℕ} (c : BalancedColoring n m t) (A : Finset (Fin n)) :
    DecidableRel (GA c A).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ ∃ u ∈ A, ∃ w ∈ A, c.color x u = c.color y w))

/-- An independent set of size `b` inside `Vgood c A` yields a rainbow `K_{a,b}`. -/
private lemma hasRainbow_Kab_of_indepSet {n m t a b : ℕ} (c : BalancedColoring n m t)
    (A : Finset (Fin n)) (hAc : A.card = a)
    (I : Finset (Fin n)) (hIsub : I ⊆ Vgood c A) (hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ (GA c A).Adj x y)
    (hb : b ≤ I.card) :
    HasRainbow c (graphKab a b) := by
  classical
  rcases Finset.exists_subset_card_eq hb with ⟨B, hBI, hBc⟩
  have hBgood : B ⊆ Vgood c A := hBI.trans hIsub
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    exact (mem_sdiff.mp (mem_filter.mp (hBgood hxB)).1).2 hxA
  let eA : Fin a ≃ A := Fintype.equivOfCardEq (by simp [hAc])
  let eB : Fin b ≃ B := Fintype.equivOfCardEq (by simp [hBc])
  let f : Fin (a + b) → Fin n := fun i =>
    if hi : i.val < a then (eA ⟨i.val, hi⟩).1
    else (eB ⟨i.val - a, by have := i.isLt; omega⟩).1
  have hinj : Function.Injective f := by
    intro i j heq
    by_cases hi : i.val < a <;> by_cases hj : j.val < a
    · dsimp [f] at heq; rw [dif_pos hi, dif_pos hj] at heq
      have := congrArg Fin.val (eA.injective (Subtype.ext heq)); exact Fin.ext this
    · exfalso; dsimp [f] at heq; rw [dif_pos hi, dif_neg hj] at heq
      exact Finset.disjoint_left.mp hdisj (eA ⟨i.val, hi⟩).2 (heq ▸ (eB ⟨j.val - a, by omega⟩).2)
    · exfalso; dsimp [f] at heq; rw [dif_neg hi, dif_pos hj] at heq
      exact Finset.disjoint_left.mp hdisj (eA ⟨j.val, hj⟩).2 (heq.symm ▸ (eB ⟨i.val - a, by omega⟩).2)
    · dsimp [f] at heq; rw [dif_neg hi, dif_neg hj] at heq
      have := congrArg Fin.val (eB.injective (Subtype.ext heq)); dsimp at this
      exact Fin.ext (by omega)
  refine ⟨⟨f, hinj⟩, ?_⟩
  intro u₁ v₁ u₂ v₂ h1 h2 hcol
  change c.color (f u₁) (f v₁) = c.color (f u₂) (f v₂) at hcol
  -- Orient each edge so `x ∈ B, u ∈ A`.
  have horient : ∀ u v : Fin (a + b), (graphKab a b).Adj u v →
      ∃ x ∈ B, ∃ y ∈ A, s(u, v) = (if u.val < a then s(u, v) else s(v, u)) ∧
      f (if u.val < a then v else u) = x ∧ f (if u.val < a then u else v) = y ∧
      c.color (f u) (f v) = c.color x y := by
    intro u v hadj
    change (u.val < a) ≠ (v.val < a) at hadj
    by_cases hu : u.val < a
    · have hv : ¬ v.val < a := fun h => hadj (by simp [hu, h])
      refine ⟨f v, by dsimp [f]; rw [dif_neg hv]; exact (eB _).2,
              f u, by dsimp [f]; rw [dif_pos hu]; exact (eA _).2,
              by simp [hu], by simp [hu], by simp [hu], c.symm _ _⟩
    · have hv : v.val < a := by by_contra h; exact hadj (by simp [hu, h])
      refine ⟨f u, by dsimp [f]; rw [dif_neg hu]; exact (eB _).2,
              f v, by dsimp [f]; rw [dif_pos hv]; exact (eA _).2,
              by simp [hu], by simp [hu], by simp [hu], rfl⟩
  rcases horient u₁ v₁ h1 with ⟨x₁, hx₁B, y₁, hy₁A, _, hfx1, hfy1, hc1⟩
  rcases horient u₂ v₂ h2 with ⟨x₂, hx₂B, y₂, hy₂A, _, hfx2, hfy2, hc2⟩
  rw [hc1, hc2] at hcol
  have hx_eq : x₁ = x₂ := by
    by_contra hne
    exact hIind x₁ (hBI hx₁B) x₂ (hBI hx₂B) ⟨hne, y₁, hy₁A, y₂, hy₂A, hcol⟩
  subst hx_eq
  have hy_eq : y₁ = y₂ := by
    by_contra hne
    exact (mem_filter.mp (hBgood hx₁B)).2 y₁ hy₁A y₂ hy₂A hne hcol
  subst hy_eq
  have h1x := hinj (hfx1.trans hfx2.symm)
  have h1y := hinj (hfy1.trans hfy2.symm)
  by_cases hu₁ : u₁.val < a <;> by_cases hu₂ : u₂.val < a <;>
    simp only [if_pos, hu₁, hu₂] at h1x h1y
  · exact Sym2.eq_iff.mpr (Or.inl ⟨h1y, h1x⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨h1y, h1x⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨h1x, h1y⟩)
  · exact Sym2.eq_iff.mpr (Or.inl ⟨h1x, h1y⟩)

/-- Helper: number of `a`-subsets of `Fin n` containing a fixed `k`-subset `T`. -/
private lemma card_powersetCard_superset {n a : ℕ} (T : Finset (Fin n)) (hTa : T.card ≤ a) :
    ((Finset.univ : Finset (Fin n)).powersetCard a |>.filter (fun A => T ⊆ A)).card =
      (n - T.card).choose (a - T.card) := by
  have hrhs : ((Finset.univ \ T).powersetCard (a - T.card)).card = (n - T.card).choose (a - T.card) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (subset_univ T),
        Finset.card_univ, Fintype.card_fin]
  rw [← hrhs]
  refine Finset.card_bij (fun A _ => A \ T) ?_ ?_ ?_
  · intro A hA
    rcases mem_filter.mp hA with ⟨hAp, hTA⟩
    refine mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (subset_univ _) (Subset.refl T), ?_⟩
    have := Finset.card_sdiff_add_card_eq_card hTA
    have hAc := (mem_powersetCard.mp hAp).2
    omega
  · intro A₁ h1 A₂ h2 heq
    have hT1 := (mem_filter.mp h1).2
    have hT2 := (mem_filter.mp h2).2
    ext x; by_cases hx : x ∈ T
    · simp [hT1 hx, hT2 hx]
    · have := Finset.ext_iff.mp heq x; simpa [hx] using this
  · intro B hB
    rcases mem_powersetCard.mp hB with ⟨hBs, hBc⟩
    have hdisj : Disjoint T B := by
      rw [Finset.disjoint_left]; intro x hxT hxB
      exact (mem_sdiff.mp (hBs hxB)).2 hxT
    refine ⟨T ∪ B, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
      rw [Finset.card_union_of_disjoint hdisj, hBc]; omega⟩, subset_union_left⟩, ?_⟩
    ext x; simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hxT | hxB, hnx⟩; exact absurd hxT hnx; exact hxB
    · intro hxB; exact ⟨Or.inr hxB, (mem_sdiff.mp (hBs hxB)).2⟩

/-- Exact binomial inequality: `(n - s).choose (a - s) * n ^ s ≤ n.choose a * a ^ s`. -/
private lemma choose_sub_mul_pow_le {n a s : ℕ} (hsa : s ≤ a) (han : a ≤ n) :
    (n - s).choose (a - s) * n ^ s ≤ n.choose a * a ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    have hstep : (n - k) * (n - (k + 1)).choose (a - (k + 1)) =
        (a - k) * (n - k).choose (a - k) := by
      have h := Nat.add_one_mul_choose_eq (n - k - 1) (a - k - 1)
      have h1 : n - k - 1 + 1 = n - k := by omega
      have h2 : a - k - 1 + 1 = a - k := by omega
      rw [h1, h2] at h
      have h3 : n - (k + 1) = n - k - 1 := by omega
      have h4 : a - (k + 1) = a - k - 1 := by omega
      rw [h3, h4]
      linarith
    have hrat : (a - k) * n ≤ a * (n - k) := by
      zify [show k ≤ a by omega, show k ≤ n by omega]; nlinarith
    have hih := ih (by omega)
    have hpos : 0 < n - k := by omega
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc (n - k) * ((n - (k + 1)).choose (a - (k + 1)) * n ^ (k + 1))
        = ((n - k) * (n - (k + 1)).choose (a - (k + 1))) * n * n ^ k := by rw [pow_succ']; ring
      _ = ((a - k) * n) * ((n - k).choose (a - k) * n ^ k) := by rw [hstep]; ring
      _ ≤ (a * (n - k)) * (n.choose a * a ^ k) := Nat.mul_le_mul hrat hih
      _ = (n - k) * (n.choose a * a ^ (k + 1)) := by rw [pow_succ']; ring

/-- Averaging lower bound on `|Vgood c A|`. -/
private lemma sum_card_Vgood_ge {n m t a : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ha : 2 ≤ a) (han : a ≤ n) :
    n.choose a * n ≤
      (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a, (Vgood c A).card) +
        n.choose a * (a + a ^ 2 * t) := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard a
  let badPairs (A : Finset (Fin n)) : ℕ :=
    ∑ u₁ ∈ A, ∑ u₂ ∈ A.erase u₁,
      (Finset.univ.filter (fun v : Fin n => v ≠ u₁ ∧ v ≠ u₂ ∧ c.color v u₁ = c.color v u₂)).card
  have hcov : ∀ A ∈ P, n ≤ (Vgood c A).card + a + badPairs A := by
    intro A hA
    have hAc : A.card = a := (mem_powersetCard.mp hA).2
    let Vbad := (Finset.univ \ A).filter (fun v =>
      ∃ u₁ ∈ A, ∃ u₂ ∈ A, u₁ ≠ u₂ ∧ c.color v u₁ = c.color v u₂)
    have hpart : (Finset.univ \ A).card = (Vgood c A).card + Vbad.card := by
      have hp := Finset.card_filter_add_card_filter_not (s := Finset.univ \ A)
        (p := fun v => ∀ u₁ ∈ A, ∀ u₂ ∈ A, u₁ ≠ u₂ → c.color v u₁ ≠ c.color v u₂)
      have heq_bad : ((Finset.univ \ A).filter (fun v => ¬ ∀ u₁ ∈ A, ∀ u₂ ∈ A, u₁ ≠ u₂ → c.color v u₁ ≠ c.color v u₂)) = Vbad := by
        ext v; simp [Vbad]
      rw [heq_bad] at hp
      exact hp.symm
    have hsd : (Finset.univ \ A).card + a = n := by
      have := Finset.card_sdiff_add_card_eq_card (subset_univ A)
      rw [hAc, Finset.card_univ, Fintype.card_fin] at this; exact this
    have hbad_le : Vbad.card ≤ badPairs A := by
      have hsub : Vbad ⊆ A.biUnion fun u₁ => (A.erase u₁).biUnion fun u₂ =>
          Finset.univ.filter (fun v : Fin n => v ≠ u₁ ∧ v ≠ u₂ ∧ c.color v u₁ = c.color v u₂) := by
        intro v hv
        rcases mem_filter.mp hv with ⟨hvs, u₁, h1, u₂, h2, hne, hcol⟩
        have hnv : v ∉ A := (mem_sdiff.mp hvs).2
        exact mem_biUnion.mpr ⟨u₁, h1, mem_biUnion.mpr ⟨u₂, mem_erase.mpr ⟨hne.symm, h2⟩,
          mem_filter.mpr ⟨mem_univ _, fun e => hnv (e ▸ h1), fun e => hnv (e ▸ h2), hcol⟩⟩⟩
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    omega
  have hsum_bad : ∑ A ∈ P, badPairs A = n.choose a * (a * (a - 1) * (t - 1)) := by
    let sc (u₁ u₂ : Fin n) : ℕ :=
      (Finset.univ.filter (fun v : Fin n => v ≠ u₁ ∧ v ≠ u₂ ∧ c.color v u₁ = c.color v u₂)).card
    have hswap : ∑ A ∈ P, badPairs A =
        ∑ u₁ : Fin n, ∑ u₂ ∈ Finset.univ.erase u₁,
          (P.filter (fun A => u₁ ∈ A ∧ u₂ ∈ A)).card * sc u₁ u₂ := by
      calc _ = ∑ A ∈ P, ∑ u₁ : Fin n, ∑ u₂ ∈ Finset.univ.erase u₁,
                if u₁ ∈ A ∧ u₂ ∈ A then sc u₁ u₂ else 0 := by
              refine Finset.sum_congr rfl fun A _ => ?_
              dsimp only [badPairs, sc]
              have hinner : ∀ u₁ ∈ A,
                  ∑ u₂ ∈ A.erase u₁, (Finset.univ.filter (fun v : Fin n => v ≠ u₁ ∧ v ≠ u₂ ∧ c.color v u₁ = c.color v u₂)).card =
                  ∑ u₂ ∈ Finset.univ.erase u₁, (if u₁ ∈ A ∧ u₂ ∈ A then
                    (Finset.univ.filter (fun v : Fin n => v ≠ u₁ ∧ v ≠ u₂ ∧ c.color v u₁ = c.color v u₂)).card else 0) := by
                intro u₁ hu₁
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext u₂; simp [hu₁]
              rw [Finset.sum_congr rfl hinner]
              calc ∑ u₁ ∈ A, ∑ u₂ ∈ Finset.univ.erase u₁,
                      (if u₁ ∈ A ∧ u₂ ∈ A then (Finset.univ.filter (fun v : Fin n => v ≠ u₁ ∧ v ≠ u₂ ∧ c.color v u₁ = c.color v u₂)).card else 0)
                  = ∑ u₁ ∈ (Finset.univ : Finset (Fin n)).filter (· ∈ A), ∑ u₂ ∈ Finset.univ.erase u₁,
                      (if u₁ ∈ A ∧ u₂ ∈ A then (Finset.univ.filter (fun v : Fin n => v ≠ u₁ ∧ v ≠ u₂ ∧ c.color v u₁ = c.color v u₂)).card else 0) := by
                      congr 1; ext u₁; simp
                _ = ∑ u₁ : Fin n, (if u₁ ∈ A then ∑ u₂ ∈ Finset.univ.erase u₁,
                      (if u₁ ∈ A ∧ u₂ ∈ A then (Finset.univ.filter (fun v : Fin n => v ≠ u₁ ∧ v ≠ u₂ ∧ c.color v u₁ = c.color v u₂)).card else 0) else 0) :=
                      Finset.sum_filter _ _
                _ = _ := Finset.sum_congr rfl fun u₁ _ => by
                      by_cases h1 : u₁ ∈ A <;> simp [h1]
        _ = ∑ u₁ : Fin n, ∑ u₂ ∈ Finset.univ.erase u₁,
              ∑ A ∈ P, if u₁ ∈ A ∧ u₂ ∈ A then sc u₁ u₂ else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [hswap]
    have hcp : ∀ u₁ : Fin n, ∀ u₂ ∈ Finset.univ.erase u₁,
        (P.filter (fun A => u₁ ∈ A ∧ u₂ ∈ A)).card = (n - 2).choose (a - 2) := by
      intro u₁ u₂ hu₂
      have hne : u₁ ≠ u₂ := (mem_erase.mp hu₂).1.symm
      have hsub := card_powersetCard_superset (n := n) (a := a) {u₁, u₂} (by rw [Finset.card_pair hne]; exact ha)
      rw [Finset.card_pair hne] at hsub
      rw [← hsub]
      congr 1; ext A; simp [P, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    have hsc_sum : ∑ u₁ : Fin n, ∑ u₂ ∈ Finset.univ.erase u₁, sc u₁ u₂ = n * (n - 1) * (t - 1) := by
      have h1 : ∀ u₁ : Fin n, ∑ u₂ ∈ Finset.univ.erase u₁, sc u₁ u₂ = (n - 1) * (t - 1) := by
        intro u₁
        calc ∑ u₂ ∈ Finset.univ.erase u₁, sc u₁ u₂
            = ∑ u₂ ∈ Finset.univ.erase u₁, ∑ v ∈ Finset.univ.erase u₁,
                if v ≠ u₂ ∧ c.color v u₁ = c.color v u₂ then 1 else 0 := by
                refine Finset.sum_congr rfl fun u₂ _ => ?_
                dsimp only [sc]
                rw [← Finset.card_filter]
                congr 1; ext v; simp [mem_erase]
          _ = ∑ v ∈ Finset.univ.erase u₁,
                ((Finset.univ.erase u₁).filter (fun u₂ => v ≠ u₂ ∧ c.color v u₁ = c.color v u₂)).card := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
          _ = ∑ _v ∈ Finset.univ.erase u₁, (t - 1) := by
                refine Finset.sum_congr rfl fun v hv => ?_
                have hvu : u₁ ≠ v := (mem_erase.mp hv).1.symm
                have heq : (Finset.univ.erase u₁).filter (fun u₂ => v ≠ u₂ ∧ c.color v u₁ = c.color v u₂) =
                    (c.colorNeighbors v (c.color v u₁)).erase u₁ := by
                  ext u₂; simp only [mem_filter, mem_erase, mem_univ, and_true, c.mem_colorNeighbors]
                  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, h3.symm⟩,
                         fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, h3.symm⟩⟩
                rw [heq, Finset.card_erase_of_mem (c.mem_colorNeighbors.mpr ⟨hvu, rfl⟩),
                    c.card_colorNeighbors]
          _ = (n - 1) * (t - 1) := by simp [Finset.card_erase_of_mem (mem_univ u₁)]
      rw [Finset.sum_congr rfl fun u₁ _ => h1 u₁]; simp; ring
    have hbinom : (n - 2).choose (a - 2) * (n * (n - 1)) = n.choose a * (a * (a - 1)) := by
      have s1 := Nat.add_one_mul_choose_eq (n - 1) (a - 1)
      have s2 := Nat.add_one_mul_choose_eq (n - 2) (a - 2)
      have hne1 : n - 1 + 1 = n := by omega
      have hne2 : a - 1 + 1 = a := by omega
      have hne3 : n - 2 + 1 = n - 1 := by omega
      have hne4 : a - 2 + 1 = a - 1 := by omega
      rw [hne1, hne2] at s1
      rw [hne3, hne4] at s2
      calc (n - 2).choose (a - 2) * (n * (n - 1))
          = n * ((n - 1) * (n - 2).choose (a - 2)) := by ring
        _ = n * ((n - 1).choose (a - 1) * (a - 1)) := by rw [s2]
        _ = (n * (n - 1).choose (a - 1)) * (a - 1) := by ring
        _ = (n.choose a * a) * (a - 1) := by rw [s1]
        _ = n.choose a * (a * (a - 1)) := by ring
    calc ∑ u₁ : Fin n, ∑ u₂ ∈ Finset.univ.erase u₁,
            (P.filter (fun A => u₁ ∈ A ∧ u₂ ∈ A)).card * sc u₁ u₂
        = (n - 2).choose (a - 2) * (∑ u₁ : Fin n, ∑ u₂ ∈ Finset.univ.erase u₁, sc u₁ u₂) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u₁ _ => by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u₂ hu₂ => by rw [hcp u₁ u₂ hu₂]
      _ = (n - 2).choose (a - 2) * (n * (n - 1)) * (t - 1) := by rw [hsc_sum]; ring
      _ = n.choose a * (a * (a - 1) * (t - 1)) := by rw [hbinom]; ring
  have hsum := Finset.sum_le_sum hcov
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hsum_bad] at hsum
  have hPcard : P.card = n.choose a := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hPcard] at hsum
  have ha_sq : a * (a - 1) * (t - 1) ≤ a ^ 2 * t := by
    calc a * (a - 1) * (t - 1) ≤ a * a * t :=
          Nat.mul_le_mul (Nat.mul_le_mul_left a (Nat.sub_le a 1)) (Nat.sub_le t 1)
      _ = a ^ 2 * t := by ring
  nlinarith

/-- Averaging upper bound on `|edgePairs (GA c A) (Vgood c A)|`. -/
private lemma sum_card_edgePairs_GA_le {n m t a : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ha : 2 ≤ a) (_han : a ≤ n) :
    ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
      (edgePairs (GA c A) (Vgood c A)).card ≤ n.choose a * (n * a ^ 2 * t) := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard a
  let pairCnt (u w : Fin n) : ℕ :=
    (Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 ≠ u ∧ p.2 ≠ w ∧ c.color p.1 u = c.color p.2 w)).card
  have hpair_le : ∀ u w : Fin n, pairCnt u w ≤ m * t ^ 2 := by
    intro u w
    have hsub : Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 ≠ u ∧ p.2 ≠ w ∧ c.color p.1 u = c.color p.2 w) ⊆
        (Finset.univ : Finset (Fin m)).biUnion fun col =>
          c.colorNeighbors u col ×ˢ c.colorNeighbors w col := by
      intro ⟨x, y⟩ hp
      rcases (mem_filter.mp hp).2 with ⟨hxu, hyw, hcol⟩
      exact mem_biUnion.mpr ⟨c.color u x, mem_univ _,
        mem_product.mpr ⟨c.mem_colorNeighbors.mpr ⟨hxu, rfl⟩,
          c.mem_colorNeighbors.mpr ⟨hyw, by rw [c.symm w y, ← hcol, c.symm u x]⟩⟩⟩
    calc pairCnt u w
        ≤ ∑ col : Fin m, (c.colorNeighbors u col ×ˢ c.colorNeighbors w col).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ = ∑ _col : Fin m, t * t :=
          Finset.sum_congr rfl fun col _ => by
            rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors]
      _ = m * t ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hcov : ∀ A ∈ P, (edgePairs (GA c A) (Vgood c A)).card ≤
      ∑ u ∈ A, pairCnt u u + ∑ u ∈ A, ∑ w ∈ A.erase u, pairCnt u w := by
    intro A _
    let S1 := A.biUnion fun u =>
      Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ u ∧ p.2 ≠ u ∧ c.color p.1 u = c.color p.2 u)
    let S2 := A.biUnion fun u => (A.erase u).biUnion fun w =>
      Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ u ∧ p.2 ≠ w ∧ c.color p.1 u = c.color p.2 w)
    have hsub : edgePairs (GA c A) (Vgood c A) ⊆ S1 ∪ S2 := by
      intro ⟨x, y⟩ hp
      rcases mem_filter.mp hp with ⟨hprod, _, u, huA, w, hwA, hcol⟩
      rcases mem_product.mp hprod with ⟨hx, hy⟩
      have hxn : x ∉ A := (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hyn : y ∉ A := (mem_sdiff.mp (mem_filter.mp hy).1).2
      by_cases huw : u = w
      · subst huw
        exact mem_union_left _ (mem_biUnion.mpr ⟨u, huA,
          mem_filter.mpr ⟨mem_univ _, fun e => hxn (by dsimp at e; exact e ▸ huA),
            fun e => hyn (by dsimp at e; exact e ▸ huA), hcol⟩⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨u, huA, mem_biUnion.mpr ⟨w,
          mem_erase.mpr ⟨Ne.symm huw, hwA⟩,
          mem_filter.mpr ⟨mem_univ _, fun e => hxn (by dsimp at e; exact e ▸ huA),
            fun e => hyn (by dsimp at e; exact e ▸ hwA), hcol⟩⟩⟩)
    calc (edgePairs (GA c A) (Vgood c A)).card
        ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
      _ ≤ S1.card + S2.card := Finset.card_union_le _ _
      _ ≤ ∑ u ∈ A, pairCnt u u + ∑ u ∈ A, ∑ w ∈ A.erase u, pairCnt u w :=
          Nat.add_le_add Finset.card_biUnion_le
            (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
  have h1 : ∑ A ∈ P, ∑ u ∈ A, pairCnt u u ≤ n.choose a * (a * m * t ^ 2) := by
    calc ∑ A ∈ P, ∑ u ∈ A, pairCnt u u
        ≤ ∑ A ∈ P, ∑ _u ∈ A, m * t ^ 2 :=
          Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun u _ => hpair_le u u
      _ = ∑ A ∈ P, a * (m * t ^ 2) :=
          Finset.sum_congr rfl fun A hA => by rw [Finset.sum_const, (mem_powersetCard.mp hA).2, smul_eq_mul]
      _ = n.choose a * (a * m * t ^ 2) := by
          simp only [Finset.sum_const, smul_eq_mul]
          have hP : P.card = n.choose a := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          rw [hP]; ring
  have h2 : ∑ A ∈ P, ∑ u ∈ A, ∑ w ∈ A.erase u, pairCnt u w ≤ n.choose a * (a * (a - 1) * m * t ^ 2) := by
    calc ∑ A ∈ P, ∑ u ∈ A, ∑ w ∈ A.erase u, pairCnt u w
        ≤ ∑ A ∈ P, ∑ u ∈ A, ∑ _w ∈ A.erase u, m * t ^ 2 :=
          Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun u _ =>
            Finset.sum_le_sum fun w _ => hpair_le u w
      _ = ∑ A ∈ P, a * ((a - 1) * (m * t ^ 2)) :=
          Finset.sum_congr rfl fun A hA => by
            have hAc := (mem_powersetCard.mp hA).2
            rw [Finset.sum_congr rfl fun u hu => by
              rw [Finset.sum_const, Finset.card_erase_of_mem hu, hAc, smul_eq_mul]]
            rw [Finset.sum_const, hAc, smul_eq_mul]
      _ = n.choose a * (a * (a - 1) * m * t ^ 2) := by
          simp only [Finset.sum_const, smul_eq_mul]
          have hP : P.card = n.choose a := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          rw [hP]; ring
  have hsum := Finset.sum_le_sum hcov
  rw [Finset.sum_add_distrib] at hsum
  have htot : a * m * t ^ 2 + a * (a - 1) * m * t ^ 2 ≤ n * a ^ 2 * t := by
    have ha1 : a + a * (a - 1) = a ^ 2 := by
      have hsub : a * (a - 1) + a = a * a := by
        have := Nat.mul_succ a (a - 1)
        rw [show (a - 1).succ = a by omega] at this
        linarith
      linarith [sq a]
    have hmt : m * t ≤ n := by omega
    calc a * m * t ^ 2 + a * (a - 1) * m * t ^ 2
        = (a + a * (a - 1)) * (m * t) * t := by ring
      _ = a ^ 2 * (m * t) * t := by rw [ha1]
      _ ≤ a ^ 2 * n * t := Nat.mul_le_mul_right t (Nat.mul_le_mul_left _ hmt)
      _ = n * a ^ 2 * t := by ring
  calc _ ≤ n.choose a * (a * m * t ^ 2) + n.choose a * (a * (a - 1) * m * t ^ 2) :=
        hsum.trans (Nat.add_le_add h1 h2)
    _ = n.choose a * (a * m * t ^ 2 + a * (a - 1) * m * t ^ 2) := by ring
    _ ≤ n.choose a * (n * a ^ 2 * t) := Nat.mul_le_mul_left _ htot

/-- Upper bound on Type-1 triangles (at least one repeated vertex `u0=u5`, `u1=u2`, or `u3=u4`). -/
private lemma card_T1_eq_case_le {n m t : ℕ} (c : BalancedColoring n m t) (A : Finset (Fin n)) :
    (Finset.univ.filter (fun q : Fin n × Fin n × Fin n =>
      ∃ u ∈ A, ∃ v ∈ A, ∃ w ∈ A,
        q.1 ≠ u ∧ q.2.1 ≠ v ∧ q.2.2 ≠ w ∧
        c.color q.1 u = c.color q.2.1 v ∧ c.color q.1 u = c.color q.2.2 w)).card ≤
      m * A.card ^ 3 * t ^ 3 := by
  let S := (Finset.univ : Finset (Fin m)).biUnion fun col =>
    A.biUnion fun u => A.biUnion fun v => A.biUnion fun w =>
      c.colorNeighbors u col ×ˢ (c.colorNeighbors v col ×ˢ c.colorNeighbors w col)
  have hsub : Finset.univ.filter (fun q : Fin n × Fin n × Fin n =>
      ∃ u ∈ A, ∃ v ∈ A, ∃ w ∈ A,
        q.1 ≠ u ∧ q.2.1 ≠ v ∧ q.2.2 ≠ w ∧
        c.color q.1 u = c.color q.2.1 v ∧ c.color q.1 u = c.color q.2.2 w) ⊆ S := by
    intro ⟨x, y, z⟩ hq
    rcases (mem_filter.mp hq).2 with ⟨u, hu, v, hv, w, hw, hxu, hyv, hzw, hc1, hc2⟩
    refine mem_biUnion.mpr ⟨c.color u x, mem_univ _,
      mem_biUnion.mpr ⟨u, hu, mem_biUnion.mpr ⟨v, hv, mem_biUnion.mpr ⟨w, hw, ?_⟩⟩⟩⟩
    exact mem_product.mpr ⟨c.mem_colorNeighbors.mpr ⟨hxu, rfl⟩,
      mem_product.mpr ⟨c.mem_colorNeighbors.mpr ⟨hyv, by rw [c.symm v y, ← hc1, c.symm u x]⟩,
        c.mem_colorNeighbors.mpr ⟨hzw, by rw [c.symm w z, ← hc2, c.symm u x]⟩⟩⟩
  calc _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ ∑ _col : Fin m, ∑ _u ∈ A, ∑ _v ∈ A, ∑ _w ∈ A, t * (t * t) := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun col _ =>
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ =>
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ =>
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ => by
                rw [Finset.card_product, Finset.card_product,
                    c.card_colorNeighbors, c.card_colorNeighbors, c.card_colorNeighbors]))))
    _ = m * A.card ^ 3 * t ^ 3 := by simp; ring

/-- List-indexed union of finsets (avoids `DecidableEq`/`toFinset` recursion on nested lists). -/
private def unionCoverList {α β : Type*} [DecidableEq β] (f : α → Finset β) : List α → Finset β
  | [] => ∅
  | r :: rs => f r ∪ unionCoverList f rs

private lemma mem_unionCoverList {α β : Type*} [DecidableEq β] (f : α → Finset β) :
    ∀ (l : List α) r q, r ∈ l → q ∈ f r → q ∈ unionCoverList f l
  | [], _, _, h, _ => by simp at h
  | hd :: tl, r, q, hr, hq => by
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact Finset.mem_union_left _ hq
    · exact Finset.mem_union_right _ (mem_unionCoverList f tl r q hr' hq)

private lemma card_unionCoverList_le {α β : Type*} [DecidableEq β] (f : α → Finset β) (g : α → ℕ)
    (hfg : ∀ r, (f r).card ≤ g r) :
    ∀ l : List α, (unionCoverList f l).card ≤ (l.map g).sum
  | [] => by simp [unionCoverList]
  | hd :: tl => by
    simp only [unionCoverList, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hfg hd) (card_unionCoverList_le f g hfg tl))

/-- Averaging upper bound on ALL ordered triangles in `GA c A` (`T1 + T2` via 87-pattern table). -/
private lemma sum_card_tri_GA_le {n m t a : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ha : 100 ≤ a) (han : a ≤ n) (hm24 : 24 ≤ m) (_ht : 1 ≤ t) :
    ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
      (triFinset (GA c A) (Vgood c A)).card ≤
      n.choose a * (28 * m * a ^ 3 * t ^ 3 + 2 * a ^ 6 * t ^ 3) := by
  classical
  let P := (Finset.univ : Finset (Fin n)).powersetCard a
  -- Type-1 set for a fixed A.
  let T1 (A : Finset (Fin n)) : Finset (Fin n × Fin n × Fin n) :=
    (triFinset (GA c A) (Vgood c A)).filter (fun q =>
      ∃ u0 ∈ A, ∃ u1 ∈ A, ∃ u2 ∈ A, ∃ u3 ∈ A, ∃ u4 ∈ A, ∃ u5 ∈ A,
        c.color q.1 u0 = c.color q.2.1 u1 ∧
        c.color q.2.1 u2 = c.color q.2.2 u3 ∧
        c.color q.2.2 u4 = c.color q.1 u5 ∧
        (u0 = u5 ∨ u1 = u2 ∨ u3 = u4))
  -- For each table row, count pairs (A, q) generated by a solution f ∈ Sol(row) with g(Fin s) ⊆ A.
  let rowContrib (row : ℕ × List ℕ × List ℕ × ℕ × ℕ) : ℕ :=
    let (s, p, _, _, _) := row
    let Sol := Finset.univ.filter (fun f : Fin (3 + s) → Fin n => satisfiesPat c p f)
    (n - s).choose (a - s) * Sol.card
  let T2Sum : ℕ := ∑ A ∈ P, ((triFinset (GA c A) (Vgood c A)) \ T1 A).card
  -- Bound each T1 A by 3 * m * a^3 * t^3.
  have hT1_le : ∀ A ∈ P, (T1 A).card ≤ 3 * m * a ^ 3 * t ^ 3 := by
    intro A hA
    have hAc : A.card = a := (mem_powersetCard.mp hA).2
    let C0 := Finset.univ.filter (fun q : Fin n × Fin n × Fin n =>
      ∃ u ∈ A, ∃ v ∈ A, ∃ w ∈ A, q.1 ≠ u ∧ q.2.1 ≠ v ∧ q.2.2 ≠ w ∧
        c.color q.1 u = c.color q.2.1 v ∧ c.color q.1 u = c.color q.2.2 w)
    let C1 := C0.image (fun q => (q.2.1, q.1, q.2.2))
    let C2 := C0.image (fun q => (q.2.2, q.2.1, q.1))
    have hsub : T1 A ⊆ C0 ∪ (C1 ∪ C2) := by
      intro ⟨x, y, z⟩ hq
      rcases mem_filter.mp hq with ⟨htri, u0, h0, u1, h1, u2, h2, u3, h3, u4, h4, u5, h5,
        hc1, hc2, hc3, hrep⟩
      rcases mem_product.mp (mem_filter.mp htri).1 with ⟨hx, hyz⟩
      rcases mem_product.mp hyz with ⟨hy, hz⟩
      have hxn : x ∉ A := (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hyn : y ∉ A := (mem_sdiff.mp (mem_filter.mp hy).1).2
      have hzn : z ∉ A := (mem_sdiff.mp (mem_filter.mp hz).1).2
      rcases hrep with rfl | rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, u0, h0, u1, h1, u4, h4,
          fun e => hxn (by dsimp at e; exact e ▸ h0), fun e => hyn (by dsimp at e; exact e ▸ h1),
          fun e => hzn (by dsimp at e; exact e ▸ h4), hc1, hc3.symm⟩)
      · refine mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨(y, x, z),
          mem_filter.mpr ⟨mem_univ _, u1, h1, u0, h0, u3, h3,
            fun e => hyn (by dsimp at e; exact e ▸ h1), fun e => hxn (by dsimp at e; exact e ▸ h0),
            fun e => hzn (by dsimp at e; exact e ▸ h3), hc1.symm, hc2⟩, rfl⟩))
      · refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(z, y, x),
          mem_filter.mpr ⟨mem_univ _, u3, h3, u2, h2, u5, h5,
            fun e => hzn (by dsimp at e; exact e ▸ h3), fun e => hyn (by dsimp at e; exact e ▸ h2),
            fun e => hxn (by dsimp at e; exact e ▸ h5), hc2.symm, hc3⟩, rfl⟩))
    have hc0 : C0.card ≤ m * a ^ 3 * t ^ 3 := hAc ▸ card_T1_eq_case_le c A
    have hc1 : C1.card ≤ m * a ^ 3 * t ^ 3 := Finset.card_image_le.trans hc0
    have hc2 : C2.card ≤ m * a ^ 3 * t ^ 3 := Finset.card_image_le.trans hc0
    calc (T1 A).card ≤ (C0 ∪ (C1 ∪ C2)).card := Finset.card_le_card hsub
      _ ≤ C0.card + (C1.card + C2.card) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ 3 * m * a ^ 3 * t ^ 3 := by linarith
  -- Bound T2Sum by ∑ row ∈ allTable, rowContrib row via canonical RGS injection.
  have hT2_le : T2Sum ≤ (allTable.map rowContrib).sum := by
    let BigPairs : Finset (Finset (Fin n) × (Fin n × Fin n × Fin n)) :=
      P.biUnion fun A => ((triFinset (GA c A) (Vgood c A)) \ T1 A).image (fun q => (A, q))
    have hBigCard : BigPairs.card = T2Sum := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun A _ =>
          Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
      · intro A₁ _ A₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨A, q⟩ h1 h2
        rcases mem_image.mp h1 with ⟨_, _, e1⟩
        rcases mem_image.mp h2 with ⟨_, _, e2⟩
        exact hne ((congrArg Prod.fst e1).trans (congrArg Prod.fst e2).symm)
    rw [← hBigCard]
    let CoverOf (row : ℕ × List ℕ × List ℕ × ℕ × ℕ) :
        Finset (Finset (Fin n) × (Fin n × Fin n × Fin n)) :=
      let (s, p, _, _, _) := row
      let Sol := Finset.univ.filter (fun f : Fin (3 + s) → Fin n =>
        satisfiesPat c p f ∧ Function.Injective (fun j : Fin s => f ⟨3 + j.val, by omega⟩))
      Sol.biUnion fun f =>
        let Gimg : Finset (Fin n) := Finset.univ.image (fun j : Fin s => f ⟨3 + j.val, by omega⟩)
        (P.filter (fun A => Gimg ⊆ A)).image (fun A => (A, (f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩)))
    have hCover_card : ∀ row, (CoverOf row).card ≤ rowContrib row := by
      intro ⟨s, p, ord, en, et⟩
      dsimp only [CoverOf, rowContrib]
      let SolInj := Finset.univ.filter (fun f : Fin (3 + s) → Fin n =>
        satisfiesPat c p f ∧ Function.Injective (fun j : Fin s => f ⟨3 + j.val, by omega⟩))
      let Sol := Finset.univ.filter (fun f : Fin (3 + s) → Fin n => satisfiesPat c p f)
      have hsub_sol : SolInj ⊆ Sol := fun f hf =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.1⟩
      have hpart : ∀ f ∈ SolInj,
          ((P.filter (fun A => Finset.univ.image (fun j : Fin s => f ⟨3 + j.val, by omega⟩) ⊆ A)).image
            (fun A => (A, (f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩)))).card ≤
          (n - s).choose (a - s) := by
        intro f hf
        have hinj : Function.Injective (fun j : Fin s => f ⟨3 + j.val, by omega⟩) :=
          (mem_filter.mp hf).2.2
        let Gimg : Finset (Fin n) := Finset.univ.image (fun j : Fin s => f ⟨3 + j.val, by omega⟩)
        have hgcard : Gimg.card = s := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        refine Finset.card_image_le.trans ?_
        by_cases hsa : s ≤ a
        · have hc := card_powersetCard_superset (n := n) (a := a) Gimg (by rw [hgcard]; exact hsa)
          rw [hgcard] at hc
          exact le_of_eq (by simpa [P] using hc)
        · have hemp : P.filter (fun A => Gimg ⊆ A) = ∅ := by
            refine Finset.eq_empty_iff_forall_notMem.mpr fun A hA => ?_
            have hle := Finset.card_le_card (mem_filter.mp hA).2
            rw [hgcard, (mem_powersetCard.mp (mem_filter.mp hA).1).2] at hle
            exact hsa hle
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      calc (SolInj.biUnion _).card
          ≤ ∑ f ∈ SolInj, _ := Finset.card_biUnion_le
        _ ≤ ∑ _f ∈ SolInj, (n - s).choose (a - s) := Finset.sum_le_sum hpart
        _ = (n - s).choose (a - s) * SolInj.card := by simp [mul_comm]
        _ ≤ (n - s).choose (a - s) * Sol.card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub_sol)
    have hBigSub : BigPairs ⊆ unionCoverList CoverOf allTable := by
      intro ⟨A, ⟨x, y, z⟩⟩ hmem
      rcases mem_biUnion.mp hmem with ⟨A', hA'P, himg⟩
      rcases mem_image.mp himg with ⟨q', hq'diff, heq⟩
      have hA_eq : A' = A := congrArg Prod.fst heq
      have hq_eq : q' = (x, y, z) := congrArg Prod.snd heq
      rw [hA_eq] at hq'diff hA'P
      rw [hq_eq] at hq'diff
      rcases mem_sdiff.mp hq'diff with ⟨htri, hnT1⟩
      rcases mem_filter.mp htri with ⟨hprod, ha1, ha2, ha3⟩
      rcases mem_product.mp hprod with ⟨hx, hyz⟩
      rcases mem_product.mp hyz with ⟨hy, hz⟩
      have hxn : x ∉ A := (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hyn : y ∉ A := (mem_sdiff.mp (mem_filter.mp hy).1).2
      have hzn : z ∉ A := (mem_sdiff.mp (mem_filter.mp hz).1).2
      rcases ha1 with ⟨_, u0, hu0, u1, hu1, hc1⟩
      rcases ha2 with ⟨_, u2, hu2, u3, hu3, hc2⟩
      rcases ha3 with ⟨_, u5, hu5, u4, hu4, hc3_raw⟩
      have hc3 : c.color (x, y, z).2.2 u4 = c.color (x, y, z).1 u5 := hc3_raw.symm
      have hne05 : u0 ≠ u5 := fun e => hnT1 (mem_filter.mpr
        ⟨htri, u0, hu0, u1, hu1, u2, hu2, u3, hu3, u4, hu4, u5, hu5, hc1, hc2, hc3, Or.inl e⟩)
      have hne12 : u1 ≠ u2 := fun e => hnT1 (mem_filter.mpr
        ⟨htri, u0, hu0, u1, hu1, u2, hu2, u3, hu3, u4, hu4, u5, hu5, hc1, hc2, hc3, Or.inr (Or.inl e)⟩)
      have hne34 : u3 ≠ u4 := fun e => hnT1 (mem_filter.mpr
        ⟨htri, u0, hu0, u1, hu1, u2, hu2, u3, hu3, u4, hu4, u5, hu5, hc1, hc2, hc3, Or.inr (Or.inr e)⟩)
      let xs : List (Fin n) := [u0, u1, u2, u3, u4, u5]
      have hcs := canonList_sound x xs [] List.nodup_nil
      set res := canonList [] xs with hres_def
      set p := res.1
      set acc := res.2
      have hp_len : p.length = 6 := hcs.1
      have hp_rgs : isRGS p 0 = true := hcs.2.1
      have hacc_nd : acc.Nodup := hcs.2.2.1
      have hacc_inA : ∀ w ∈ acc, w ∈ A := fun w hw => by
        rcases hcs.2.2.2.2.1 w hw with h | h
        · simp at h
        · simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have hget : ∀ i, i < 6 → p.getD i 0 < acc.length ∧ acc.getD (p.getD i 0) x = xs.getD i x :=
        fun i hi => hcs.2.2.2.2.2.2.1 i (by simpa [xs] using hi)
      have hsurj : ∀ j, j < acc.length → ∃ i, i < 6 ∧ p.getD i 0 = j :=
        fun j hj => by simpa [xs] using hcs.2.2.2.2.2.2.2 j (Nat.zero_le j) (by simpa using hj)
      have hp_ne05 : p.getD 0 0 ≠ p.getD 5 0 := fun e => hne05 (by
        have h0 := (hget 0 (by omega)).2; have h5 := (hget 5 (by omega)).2
        rw [e] at h0; simpa [xs] using h0.symm.trans h5)
      have hp_ne12 : p.getD 1 0 ≠ p.getD 2 0 := fun e => hne12 (by
        have h1 := (hget 1 (by omega)).2; have h2 := (hget 2 (by omega)).2
        rw [e] at h1; simpa [xs] using h1.symm.trans h2)
      have hp_ne34 : p.getD 3 0 ≠ p.getD 4 0 := fun e => hne34 (by
        have h3 := (hget 3 (by omega)).2; have h4 := (hget 4 (by omega)).2
        rw [e] at h3; simpa [xs] using h3.symm.trans h4)
      have hp_mem : p ∈ allRGS := by
        dsimp only [allRGS]
        rw [genRGS_eq_filter]
        refine List.mem_filter.mpr ⟨?_, ?_⟩
        · simpa using mem_goRGS_of_isRGS 6 0 [] p hp_len hp_rgs
        · simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨⟨hp_ne05, hp_ne12⟩, hp_ne34⟩
      have hcov_p := List.all_eq_true.mp check_all_covered p hp_mem
      rcases List.any_eq_true.mp hcov_p with ⟨row, hrow_mem, hrow_eq⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hrow_eq
      rcases row with ⟨s, p', ord, en, et⟩
      have hp_eq : p' = p := hrow_eq.1
      subst hp_eq
      have hs_eq : s = p.foldl max 0 + 1 := hrow_eq.2
      have hfold_lt : p.foldl max 0 < acc.length := by
        have hgen : ∀ (l : List ℕ) (init : ℕ), init < acc.length → (∀ v ∈ l, v < acc.length) →
            l.foldl max init < acc.length := by
          intro l; induction l with
          | nil => intro init hi _; exact hi
          | cons b bs ih =>
            intro init hi hall
            exact ih (max init b) (max_lt hi (hall b (List.mem_cons_self ..)))
              (fun v hv => hall v (List.mem_cons_of_mem b hv))
        have hpos_acc : 0 < acc.length := lt_of_le_of_lt (Nat.zero_le _) (hget 0 (by omega)).1
        refine hgen p 0 hpos_acc fun v hv => ?_
        rcases List.getElem_of_mem hv with ⟨idx, hidx, rfl⟩
        have h := (hget idx (by omega)).1
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx] using h
      have hle_fold : ∀ j, j < acc.length → j ≤ p.foldl max 0 := by
        intro j hj
        rcases hsurj j hj with ⟨idx, hidx, heq⟩
        have hgen : ∀ (l : List ℕ) (init : ℕ), init ≤ l.foldl max init ∧
            ∀ v ∈ l, v ≤ l.foldl max init := by
          intro l; induction l with
          | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
          | cons b bs ih =>
            intro init
            have h1 := ih (max init b)
            refine ⟨(le_max_left init b).trans h1.1, fun v hv => ?_⟩
            rcases List.mem_cons.mp hv with hv_eq | hv'
            · rw [hv_eq]; exact (le_max_right init b).trans h1.1
            · exact h1.2 v hv'
        have hidx' : idx < p.length := by omega
        have hmem_p : p.getD idx 0 ∈ p := by
          have : p.getD idx 0 = p[idx]'hidx' := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx']
          exact this ▸ List.getElem_mem hidx'
        exact heq ▸ (hgen p 0).2 _ hmem_p
      have hacc_len : acc.length = s := by
        rw [hs_eq]
        have h1 : p.foldl max 0 + 1 ≤ acc.length := hfold_lt
        have h2 : acc.length - 1 ≤ p.foldl max 0 := hle_fold (acc.length - 1) (by omega)
        omega
      -- Construct f : Fin (3 + s) → Fin n.
      let f : Fin (3 + s) → Fin n := fun i =>
        if i.val = 0 then x
        else if i.val = 1 then y
        else if i.val = 2 then z
        else acc.getD (i.val - 3) x
      have hfj : ∀ j : Fin s, f ⟨3 + j.val, by omega⟩ = acc.getD j.val x := fun j => by
        dsimp [f]; simp [show 3 + j.val ≠ 1 by omega, show 3 + j.val ≠ 2 by omega]
      have hfj_inA : ∀ j : Fin s, f ⟨3 + j.val, by omega⟩ ∈ A := fun j => by
        rw [hfj j]
        have hjlt : j.val < acc.length := by omega
        have hm : acc[j.val]'hjlt ∈ acc := List.getElem_mem hjlt
        have heq : acc.getD j.val x = acc[j.val]'hjlt := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt]
        exact heq ▸ hacc_inA _ hm
      have hf_inj : Function.Injective (fun j : Fin s => f ⟨3 + j.val, by omega⟩) := by
        intro j1 j2 heq
        dsimp only at heq
        rw [hfj j1, hfj j2] at heq
        have h1 : j1.val < acc.length := by omega
        have h2 : j2.val < acc.length := by omega
        have e1 : acc.getD j1.val x = acc[j1.val]'h1 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
        have e2 : acc.getD j2.val x = acc[j2.val]'h2 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
        rw [e1, e2] at heq
        have hget_eq : acc[j1.val]'h1 = acc[j2.val]'h2 := heq
        have hfin : (⟨j1.val, h1⟩ : Fin acc.length) = ⟨j2.val, h2⟩ :=
          (List.nodup_iff_injective_getElem.mp hacc_nd) hget_eq
        exact Fin.ext (Fin.mk.inj hfin)
      have hf_sat : satisfiesPat c p f := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i j heq
          have hi_val : f ⟨i.val, by omega⟩ = x ∨ f ⟨i.val, by omega⟩ = y ∨ f ⟨i.val, by omega⟩ = z := by
            fin_cases i <;> simp [f]
          have hin : f ⟨3 + j.val, by omega⟩ ∈ A := hfj_inA j
          rcases hi_val with h | h | h <;> rw [h] at heq
          · exact hxn (heq ▸ hin)
          · exact hyn (heq ▸ hin)
          · exact hzn (heq ▸ hin)
        · intro h0 h1
          have e0 := (hget 0 (by omega)).2; have e1 := (hget 1 (by omega)).2
          rw [hfj ⟨p.getD 0 0, h0⟩, hfj ⟨p.getD 1 0, h1⟩, e0, e1]
          simpa [f, xs] using hc1
        · intro h2 h3
          have e2 := (hget 2 (by omega)).2; have e3 := (hget 3 (by omega)).2
          rw [hfj ⟨p.getD 2 0, h2⟩, hfj ⟨p.getD 3 0, h3⟩, e2, e3]
          simpa [f, xs] using hc2
        · intro h4 h5
          have e4 := (hget 4 (by omega)).2; have e5 := (hget 5 (by omega)).2
          rw [hfj ⟨p.getD 4 0, h4⟩, hfj ⟨p.getD 5 0, h5⟩, e4, e5]
          simpa [f, xs] using hc3
      refine mem_unionCoverList CoverOf allTable (s, p, ord, en, et) (A, (x, y, z)) hrow_mem ?_
      refine mem_biUnion.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hf_sat, hf_inj⟩, ?_⟩
      refine mem_image.mpr ⟨A, mem_filter.mpr ⟨hA'P, fun w hw => ?_⟩, ?_⟩
      · rcases mem_image.mp hw with ⟨j, _, rfl⟩; exact hfj_inA j
      · simp [f]
    exact (Finset.card_le_card hBigSub).trans (card_unionCoverList_le CoverOf rowContrib hCover_card allTable)
  -- Bound each of the 6 table groups.
  have hgroup_le : ∀ (l : List (ℕ × List ℕ × List ℕ × ℕ × ℕ)) (s0 en0 et0 : ℕ),
      l.all (fun r => checkRow r && r.1 == s0 && r.2.2.2.1 == en0 && r.2.2.2.2 == et0) = true →
      s0 ≤ en0 → s0 ≤ a →
      (l.map rowContrib).sum ≤ l.length * (n.choose a * (a ^ s0 * n ^ (en0 - s0) * t ^ et0)) := by
    intro l s0 en0 et0 hall hs_en hs_a
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
      rcases hall with ⟨⟨⟨⟨hck, hs⟩, hen⟩, het⟩, htl⟩
      rcases hd with ⟨s, p, ord, en, et⟩
      dsimp only at hs hen het
      subst s; subst en; subst et
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 : rowContrib (s0, p, ord, en0, et0) ≤ n.choose a * (a ^ s0 * n ^ (en0 - s0) * t ^ et0) := by
        dsimp only [rowContrib]
        have hsol := card_pat_solutions_le c p ord hck
        have hbin := choose_sub_mul_pow_le (n := n) (a := a) (s := s0) hs_a han
        calc (n - s0).choose (a - s0) * (Finset.univ.filter (fun f : Fin (3 + s0) → Fin n => satisfiesPat c p f)).card
            ≤ (n - s0).choose (a - s0) * (n ^ en0 * t ^ et0) := Nat.mul_le_mul_left _ hsol
          _ = ((n - s0).choose (a - s0) * n ^ s0) * (n ^ (en0 - s0) * t ^ et0) := by
              have : n ^ en0 = n ^ s0 * n ^ (en0 - s0) := by rw [← pow_add, show s0 + (en0 - s0) = en0 by omega]
              rw [this]; ring
          _ ≤ (n.choose a * a ^ s0) * (n ^ (en0 - s0) * t ^ et0) := Nat.mul_le_mul_right _ hbin
          _ = n.choose a * (a ^ s0 * n ^ (en0 - s0) * t ^ et0) := by ring
      have h2 := ih htl
      nlinarith
  have hs2_ck : table_s2.all (fun r => checkRow r && r.1 == 2 && r.2.2.2.1 == 3 && r.2.2.2.2 == 2) = true := by decide
  have hs3c_ck : table_s3c.all (fun r => checkRow r && r.1 == 3 && r.2.2.2.1 == 4 && r.2.2.2.2 == 2) = true := by decide
  have hs3d_ck : table_s3d.all (fun r => checkRow r && r.1 == 3 && r.2.2.2.1 == 3 && r.2.2.2.2 == 3) = true := by decide
  have hs4_ck : table_s4.all (fun r => checkRow r && r.1 == 4 && r.2.2.2.1 == 4 && r.2.2.2.2 == 3) = true := by decide
  have hs5_ck : table_s5.all (fun r => checkRow r && r.1 == 5 && r.2.2.2.1 == 5 && r.2.2.2.2 == 3) = true := by decide
  have hs6_ck : table_s6.all (fun r => checkRow r && r.1 == 6 && r.2.2.2.1 == 6 && r.2.2.2.2 == 3) = true := by decide
  have b_s2 := hgroup_le table_s2 2 3 2 hs2_ck (by omega) (by omega)
  have b_s3c := hgroup_le table_s3c 3 4 2 hs3c_ck (by omega) (by omega)
  have b_s3d := hgroup_le table_s3d 3 3 3 hs3d_ck (by omega) (by omega)
  have b_s4 := hgroup_le table_s4 4 4 3 hs4_ck (by omega) (by omega)
  have b_s5 := hgroup_le table_s5 5 5 3 hs5_ck (by omega) (by omega)
  have b_s6 := hgroup_le table_s6 6 6 3 hs6_ck (by omega) (by omega)
  have hlen_all : table_s2.length = 4 ∧ table_s3c.length = 8 ∧ table_s3d.length = 24 ∧
      table_s4.length = 38 ∧ table_s5.length = 12 ∧ table_s6.length = 1 := by decide
  rcases hlen_all with ⟨l2, l3c, l3d, l4, l5, l6⟩
  rw [l2] at b_s2; rw [l3c] at b_s3c; rw [l3d] at b_s3d
  rw [l4] at b_s4; rw [l5] at b_s5; rw [l6] at b_s6
  have hsplit_sum : ∑ A ∈ P, (triFinset (GA c A) (Vgood c A)).card =
      (∑ A ∈ P, (T1 A).card) + T2Sum := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hsub : T1 A ⊆ triFinset (GA c A) (Vgood c A) := Finset.filter_subset _ _
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hT1_sum : ∑ A ∈ P, (T1 A).card ≤ n.choose a * (3 * m * a ^ 3 * t ^ 3) := by
    have hP : P.card = n.choose a := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    calc _ ≤ ∑ _A ∈ P, 3 * m * a ^ 3 * t ^ 3 := Finset.sum_le_sum hT1_le
      _ = n.choose a * (3 * m * a ^ 3 * t ^ 3) := by rw [Finset.sum_const, hP, smul_eq_mul]
  have hnt : n ≤ 2 * m * t := by
    have h1 : 1 ≤ m * t := by nlinarith
    linarith [hn]
  have hT2_final : T2Sum ≤ n.choose a * (25 * m * a ^ 3 * t ^ 3 + 2 * a ^ 6 * t ^ 3) := by
    have hall_sum : (allTable.map rowContrib).sum =
        (table_s2.map rowContrib).sum + (table_s3c.map rowContrib).sum +
        (table_s3d.map rowContrib).sum + (table_s4.map rowContrib).sum +
        (table_s5.map rowContrib).sum + (table_s6.map rowContrib).sum := by
      simp only [allTable, List.map_append, List.sum_append]
    have h2_b : 4 * (a ^ 2 * n * t ^ 2) ≤ 8 * m * a ^ 3 * t ^ 3 := by
      have ha23 : a ^ 2 ≤ a ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      calc 4 * (a ^ 2 * n * t ^ 2) ≤ 4 * (a ^ 3 * (2 * m * t) * t ^ 2) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha23 hnt))
        _ = 8 * m * a ^ 3 * t ^ 3 := by ring
    have h3c_b : 8 * (a ^ 3 * n * t ^ 2) ≤ 16 * m * a ^ 3 * t ^ 3 := by
      calc 8 * (a ^ 3 * n * t ^ 2) ≤ 8 * (a ^ 3 * (2 * m * t) * t ^ 2) :=
            Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnt))
        _ = 16 * m * a ^ 3 * t ^ 3 := by ring
    have h3d_b : 24 * (a ^ 3 * t ^ 3) ≤ m * a ^ 3 * t ^ 3 := by
      calc 24 * (a ^ 3 * t ^ 3) ≤ m * (a ^ 3 * t ^ 3) := Nat.mul_le_mul_right _ hm24
        _ = m * a ^ 3 * t ^ 3 := by ring
    have h456_b : 38 * a ^ 4 + 12 * a ^ 5 + a ^ 6 ≤ 2 * a ^ 6 := by
      have h1238 : 38 + 12 * a ≤ a ^ 2 := by
        have h1 : 100 * a ≤ a * a := Nat.mul_le_mul_right a ha
        have h2 : 38 + 12 * a ≤ 100 * a := by omega
        calc 38 + 12 * a ≤ 100 * a := h2
          _ ≤ a * a := h1
          _ = a ^ 2 := (sq a).symm
      calc 38 * a ^ 4 + 12 * a ^ 5 + a ^ 6
          = (38 + 12 * a) * a ^ 4 + a ^ 6 := by ring
        _ ≤ a ^ 2 * a ^ 4 + a ^ 6 := Nat.add_le_add_right (Nat.mul_le_mul_right _ h1238) _
        _ = 2 * a ^ 6 := by ring
    have hsum6 : (table_s2.map rowContrib).sum + (table_s3c.map rowContrib).sum +
        (table_s3d.map rowContrib).sum + (table_s4.map rowContrib).sum +
        (table_s5.map rowContrib).sum + (table_s6.map rowContrib).sum ≤
        n.choose a * (4 * (a ^ 2 * n * t ^ 2) + 8 * (a ^ 3 * n * t ^ 2) +
          24 * (a ^ 3 * t ^ 3) + (38 * a ^ 4 + 12 * a ^ 5 + a ^ 6) * t ^ 3) := by
      have hsub1 : (table_s2.map rowContrib).sum ≤ n.choose a * (4 * (a ^ 2 * n * t ^ 2)) := by
        calc _ ≤ 4 * (n.choose a * (a ^ 2 * n ^ (3 - 2) * t ^ 2)) := b_s2
          _ = n.choose a * (4 * (a ^ 2 * n * t ^ 2)) := by norm_num; ring
      have hsub2 : (table_s3c.map rowContrib).sum ≤ n.choose a * (8 * (a ^ 3 * n * t ^ 2)) := by
        calc _ ≤ 8 * (n.choose a * (a ^ 3 * n ^ (4 - 3) * t ^ 2)) := b_s3c
          _ = n.choose a * (8 * (a ^ 3 * n * t ^ 2)) := by norm_num; ring
      have hsub3 : (table_s3d.map rowContrib).sum ≤ n.choose a * (24 * (a ^ 3 * t ^ 3)) := by
        calc _ ≤ 24 * (n.choose a * (a ^ 3 * n ^ (3 - 3) * t ^ 3)) := b_s3d
          _ = n.choose a * (24 * (a ^ 3 * t ^ 3)) := by norm_num; ring
      have hsub4 : (table_s4.map rowContrib).sum ≤ n.choose a * (38 * a ^ 4 * t ^ 3) := by
        calc _ ≤ 38 * (n.choose a * (a ^ 4 * n ^ (4 - 4) * t ^ 3)) := b_s4
          _ = n.choose a * (38 * a ^ 4 * t ^ 3) := by norm_num; ring
      have hsub5 : (table_s5.map rowContrib).sum ≤ n.choose a * (12 * a ^ 5 * t ^ 3) := by
        calc _ ≤ 12 * (n.choose a * (a ^ 5 * n ^ (5 - 5) * t ^ 3)) := b_s5
          _ = n.choose a * (12 * a ^ 5 * t ^ 3) := by norm_num; ring
      have hsub6 : (table_s6.map rowContrib).sum ≤ n.choose a * (a ^ 6 * t ^ 3) := by
        calc _ ≤ 1 * (n.choose a * (a ^ 6 * n ^ (6 - 6) * t ^ 3)) := b_s6
          _ = n.choose a * (a ^ 6 * t ^ 3) := by norm_num
      have hadd := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add hsub1 hsub2) hsub3) hsub4) hsub5) hsub6
      calc _ ≤ _ := hadd
        _ = n.choose a * (4 * (a ^ 2 * n * t ^ 2) + 8 * (a ^ 3 * n * t ^ 2) +
              24 * (a ^ 3 * t ^ 3) + (38 * a ^ 4 + 12 * a ^ 5 + a ^ 6) * t ^ 3) := by ring
    calc T2Sum
        ≤ (allTable.map rowContrib).sum := hT2_le
      _ = _ := hall_sum
      _ ≤ _ := hsum6
      _ ≤ n.choose a * (8 * m * a ^ 3 * t ^ 3 + 16 * m * a ^ 3 * t ^ 3 +
            m * a ^ 3 * t ^ 3 + 2 * a ^ 6 * t ^ 3) := by
          apply Nat.mul_le_mul_left
          have h456t := Nat.mul_le_mul_right (t ^ 3) h456_b
          omega
      _ = n.choose a * (25 * m * a ^ 3 * t ^ 3 + 2 * a ^ 6 * t ^ 3) := by ring
  rw [hsplit_sum]
  calc (∑ A ∈ P, (T1 A).card) + T2Sum
      ≤ n.choose a * (3 * m * a ^ 3 * t ^ 3) + n.choose a * (25 * m * a ^ 3 * t ^ 3 + 2 * a ^ 6 * t ^ 3) :=
        Nat.add_le_add hT1_sum hT2_final
    _ = n.choose a * (28 * m * a ^ 3 * t ^ 3 + 2 * a ^ 6 * t ^ 3) := by ring


/-! ### 5. Complete Multipartite Graph Definitions & Exact Identities -/

/-- Join `K_A + K̄_B` on `Fin (A + B)`: vertices `< A` form a clique completely joined to `≥ A`. -/
def graphJoinCliqueIndep (A B : ℕ) : SimpleGraph (Fin (A + B)) where
  Adj u v := u ≠ v ∧ (u.val < A ∨ v.val < A)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableAdjJoin (A B : ℕ) : DecidableRel (graphJoinCliqueIndep A B).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (u.val < A ∨ v.val < A)))

lemma card_edges_graphJoinCliqueIndep_le (A B : ℕ) :
    (graphJoinCliqueIndep A B).edgeFinset.card ≤ A * (A - 1) / 2 + A * B := by
  -- Direct bound via `2 * e = ∑ deg`!
  have h2e : 2 * (graphJoinCliqueIndep A B).edgeFinset.card =
      A * (A - 1) + 2 * A * B := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin (A + B) => u.val < A)]
    have hdeg_in : ∀ u : Fin (A + B), u.val < A → (graphJoinCliqueIndep A B).degree u = A + B - 1 := by
      intro u hu
      have h : (graphJoinCliqueIndep A B).neighborFinset u = Finset.univ.erase u := by
        ext v
        rw [SimpleGraph.mem_neighborFinset, mem_erase]
        simp only [mem_univ, and_true, graphJoinCliqueIndep]
        exact ⟨fun ⟨hne, _⟩ => hne.symm, fun hne => ⟨hne.symm, Or.inl hu⟩⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, h, Finset.card_erase_of_mem (mem_univ u),
        Finset.card_univ, Fintype.card_fin]
    have hc_in : (Finset.univ.filter (fun u : Fin (A + B) => u.val < A)).card = A := by
      refine (Finset.card_bij (s := Finset.univ.filter (fun u : Fin (A + B) => u.val < A))
        (t := (Finset.univ : Finset (Fin A)))
        (fun u hu => ⟨u.val, (mem_filter.mp hu).2⟩)
        (fun _ _ => mem_univ _)
        (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun y _ => ⟨⟨y.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, y.isLt⟩, rfl⟩)).trans (by simp)
    have hdeg_out : ∀ u : Fin (A + B), ¬ u.val < A → (graphJoinCliqueIndep A B).degree u = A := by
      intro u hu
      have h : (graphJoinCliqueIndep A B).neighborFinset u =
          Finset.univ.filter (fun v : Fin (A + B) => v.val < A) := by
        ext v
        rw [SimpleGraph.mem_neighborFinset, mem_filter]
        simp only [mem_univ, true_and, graphJoinCliqueIndep]
        exact ⟨fun ⟨_, hor⟩ => hor.resolve_left hu, fun hv => ⟨fun e => hu (e ▸ hv), Or.inr hv⟩⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, h, hc_in]
    have hc_out : (Finset.univ.filter (fun u : Fin (A + B) => ¬ u.val < A)).card = B := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (A + B))))
        (p := fun u => u.val < A)
      rw [Finset.card_univ, Fintype.card_fin, hc_in] at this; omega
    rw [Finset.sum_congr rfl fun u hu => hdeg_in u (mem_filter.mp hu).2,
      Finset.sum_congr rfl fun u hu => hdeg_out u (mem_filter.mp hu).2,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hc_in, hc_out]
    cases A with
    | zero => simp
    | succ a =>
      have h1 : a + 1 + B - 1 = a + B := by omega
      have h2 : a + 1 - 1 = a := by omega
      rw [h1, h2]; ring
  have hdvd : 2 ∣ A * (A - 1) := (Nat.even_mul_pred_self A).two_dvd
  have hdiv : 2 * (A * (A - 1) / 2) = A * (A - 1) := Nat.mul_div_cancel' hdvd
  have h2eq : 2 * (graphJoinCliqueIndep A B).edgeFinset.card = 2 * (A * (A - 1) / 2 + A * B) := by
    calc 2 * (graphJoinCliqueIndep A B).edgeFinset.card = A * (A - 1) + 2 * A * B := h2e
      _ = 2 * (A * (A - 1) / 2) + 2 * A * B := by rw [hdiv]
      _ = 2 * (A * (A - 1) / 2 + A * B) := by ring
  exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2eq).le

lemma backDeg_graphJoinCliqueIndep_le (A B : ℕ) (i : Fin (A + B)) :
    LinearDegeneracy.backDeg (graphJoinCliqueIndep A B) i ≤ A := by
  dsimp only [LinearDegeneracy.backDeg]
  have hsub : Finset.univ.filter (fun j : Fin (A + B) => j.val < i.val ∧ (graphJoinCliqueIndep A B).Adj j i) ⊆
      Finset.univ.filter (fun j : Fin (A + B) => j.val < A) := by
    intro j hj
    rcases (mem_filter.mp hj).2 with ⟨hlt, _, hor⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases hor with hj' | hi
    · exact hj'
    · omega
  refine (Finset.card_le_card hsub).trans ?_
  have hc : (Finset.univ.filter (fun j : Fin (A + B) => j.val < A)).card = A :=
    (Finset.card_bij (fun (v : Fin (A + B)) hv => (⟨v.val, (mem_filter.mp hv).2⟩ : Fin A))
      (fun _ _ => mem_univ _)
      (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
      (fun y _ => ⟨⟨y.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, y.isLt⟩, rfl⟩)).trans (by simp)
  exact hc.le

/-- Prefix offset for part `i` of a complete multipartite graph. -/
def partOff {r : ℕ} (a : Fin r → ℕ) (i : Fin r) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin r => j < i), a j

/-- Part index of vertex `u : Fin (∑ i, a i)`. -/
private lemma part_uniq {r : ℕ} (a : Fin r → ℕ) (u : Fin (∑ i, a i)) :
    ∃! i : Fin r, partOff a i ≤ u.val ∧ u.val < partOff a i + a i := by
  have hr : 0 < r := by
    by_contra h0; push Not at h0
    have hr0 : r = 0 := by omega
    subst hr0; exact absurd u.isLt (by simp)
  have hex : ∃ i : Fin r, partOff a i ≤ u.val ∧ u.val < partOff a i + a i := by
    let S := Finset.univ.filter (fun i : Fin r => partOff a i ≤ u.val)
    have hSne : S.Nonempty := ⟨⟨0, hr⟩, mem_filter.mpr ⟨mem_univ _, by
      have h0 : partOff a ⟨0, hr⟩ = 0 := by
        dsimp [partOff]
        have : Finset.univ.filter (fun j : Fin r => j < ⟨0, hr⟩) = ∅ := by
          ext j; simp [Fin.lt_def]
        rw [this, Finset.sum_empty]
      rw [h0]; exact Nat.zero_le _⟩⟩
    let i := S.max' hSne
    refine ⟨i, (mem_filter.mp (Finset.max'_mem S hSne)).2, ?_⟩
    by_contra hge; push Not at hge
    by_cases hlast : i.val + 1 = r
    · have htot : partOff a i + a i = ∑ j, a j := by
        have hf : Finset.univ.filter (fun j : Fin r => j < i) = Finset.univ.erase i := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
          exact ⟨fun h => ne_of_lt h, fun hne => Fin.lt_def.mpr (by
            have hne' : j.val ≠ i.val := fun e => hne (Fin.ext e)
            have hj := j.isLt; have hi := i.isLt; omega)⟩
        dsimp [partOff]; rw [hf, add_comm, Finset.add_sum_erase Finset.univ a (mem_univ i)]
      have := u.isLt; omega
    · let i1 : Fin r := ⟨i.val + 1, by omega⟩
      have hstep : partOff a i1 = partOff a i + a i := by
        have hf : Finset.univ.filter (fun j : Fin r => j < i1) =
            insert i (Finset.univ.filter (fun j : Fin r => j < i)) := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]
          constructor
          · intro h; by_cases he : j = i
            · exact Or.inl he
            · exact Or.inr (Fin.lt_def.mpr (by have : j.val < i.val + 1 := h; have : j.val ≠ i.val := fun e => he (Fin.ext e); omega))
          · rintro (rfl | h)
            · exact Fin.lt_def.mpr (by dsimp [i1]; omega)
            · exact Fin.lt_def.mpr (by have : j.val < i.val := h; dsimp [i1]; omega)
        dsimp [partOff]; rw [hf, Finset.sum_insert (by simp), add_comm]
      have hle := Finset.le_max' S i1 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
      have : i1.val ≤ i.val := hle; dsimp [i1] at this; omega
  rcases hex with ⟨i, h1, h2⟩
  refine ⟨i, ⟨h1, h2⟩, fun j ⟨hj1, hj2⟩ => ?_⟩
  by_contra hne
  have hord : ∀ x y : Fin r, x < y → partOff a x + a x ≤ partOff a y := by
    intro x y hxy
    have hsub : insert x (Finset.univ.filter (fun z : Fin r => z < x)) ⊆
        Finset.univ.filter (fun z : Fin r => z < y) := fun z hz => by
      rcases mem_insert.mp hz with rfl | hzx
      · exact mem_filter.mpr ⟨mem_univ _, hxy⟩
      · exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hzx).2 hxy⟩
    calc partOff a x + a x
        = ∑ z ∈ insert x (Finset.univ.filter (fun z : Fin r => z < x)), a z := by
            rw [Finset.sum_insert (by simp), add_comm]; rfl
      _ ≤ partOff a y := Finset.sum_le_sum_of_subset hsub
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hord j i hlt; omega
  · have := hord i j hgt; omega

noncomputable def partOf {r : ℕ} (a : Fin r → ℕ) (u : Fin (∑ i, a i)) : Fin r :=
  (part_uniq a u).choose

/-- Complete multipartite graph `K_{a₀, ..., a_{r-1}}` on `Fin (∑ i, a i)`. -/
noncomputable def graphMultipartite {r : ℕ} (a : Fin r → ℕ) : SimpleGraph (Fin (∑ i, a i)) where
  Adj u v := partOf a u ≠ partOf a v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

noncomputable instance instDecidableRelGraphMultipartite {r : ℕ} (a : Fin r → ℕ) :
    DecidableRel (graphMultipartite a).Adj :=
  Classical.decRel _

lemma card_partOf_eq {r : ℕ} (a : Fin r → ℕ) (i : Fin r) :
    (Finset.univ.filter (fun u : Fin (∑ j, a j) => partOf a u = i)).card = a i := by
  have hrend : partOff a i + a i ≤ ∑ j, a j := by
    rw [← Finset.add_sum_erase Finset.univ a (mem_univ i), add_comm (a i)]
    exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset fun j hj =>
      mem_erase.mpr ⟨ne_of_lt (mem_filter.mp hj).2, mem_univ _⟩) _
  have hbij : (Finset.univ.filter (fun u : Fin (∑ j, a j) => partOf a u = i)).card =
      (Finset.Ico (partOff a i) (partOff a i + a i)).card :=
    Finset.card_bij (fun u _ => u.val)
      (fun u hu => by
        have heq : partOf a u = i := (mem_filter.mp hu).2
        have hsp := (part_uniq a u).choose_spec.1
        rw [show (part_uniq a u).choose = partOf a u from rfl, heq] at hsp
        exact mem_Ico.mpr hsp)
      (fun _ _ _ _ h => Fin.ext h)
      (fun y hy => ⟨⟨y, lt_of_lt_of_le (mem_Ico.mp hy).2 hrend⟩,
        mem_filter.mpr ⟨mem_univ _, ((part_uniq a ⟨y, lt_of_lt_of_le (mem_Ico.mp hy).2 hrend⟩).choose_spec.2 i
          (mem_Ico.mp hy)).symm⟩, rfl⟩)
  rw [hbij, Nat.card_Ico]; omega

/-- **Exact Edge Lower Bound for ALL Complete Multipartite Graphs:**
If `i_max` has maximum part `B = a i_max` and `A = (∑ i, a i) - B`, then `A * (A + B) ≤ 2 * e`! -/
lemma multipartite_edges_lb {r : ℕ} (a : Fin r → ℕ) (i_max : Fin r)
    (hmax : ∀ i : Fin r, a i ≤ a i_max) :
    let B := a i_max
    let A := (∑ i, a i) - B
    A * (A + B) ≤ 2 * (graphMultipartite a).edgeFinset.card := by
  classical
  intro B A
  let V := ∑ i, a i
  have hAB : A + B = V := by
    have : B ≤ V := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i_max)
    omega
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ u : Fin V, V - a (partOf a u) ≤ (graphMultipartite a).degree u := by
    intro u
    have hnb : (graphMultipartite a).neighborFinset u =
        Finset.univ.filter (fun v : Fin V => partOf a v ≠ partOf a u) := by
      ext v; rw [SimpleGraph.mem_neighborFinset, mem_filter]
      simp only [mem_univ, true_and, graphMultipartite, ne_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb]
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin V)))
      (p := fun v => partOf a v = partOf a u)
    rw [Finset.card_univ, Fintype.card_fin, card_partOf_eq a (partOf a u)] at hsplit
    have hne : (Finset.univ.filter (fun v : Fin V => ¬ partOf a v = partOf a u)) =
        Finset.univ.filter (fun v : Fin V => partOf a v ≠ partOf a u) := by ext v; simp
    rw [hne] at hsplit; omega
  have hsum_lb : V * A ≤ ∑ u : Fin V, (graphMultipartite a).degree u := by
    calc V * A = ∑ _u : Fin V, A := by simp
      _ ≤ ∑ u : Fin V, (V - a (partOf a u)) := Finset.sum_le_sum fun u _ => by
            have := hmax (partOf a u); omega
      _ ≤ ∑ u : Fin V, (graphMultipartite a).degree u := Finset.sum_le_sum fun u _ => hdeg u
  rw [hAB, mul_comm]; exact hsum_lb

/-- Embedding `K_{a₀, ..., a_{r-1}}` into `K_A + K̄_B` (where `B = a i_max`, `A = V - B`). -/
lemma hasRainbow_multipartite_of_join {n m t r : ℕ} (c : BalancedColoring n m t)
    (a : Fin r → ℕ) (i_max : Fin r) :
    let B := a i_max
    let A := (∑ i, a i) - B
    HasRainbow c (graphJoinCliqueIndep A B) → HasRainbow c (graphMultipartite a) := by
  classical
  intro B A ⟨⟨φ, hφ_inj⟩, hφ_rain⟩
  let V := ∑ i, a i
  have hB_le : B ≤ V := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i_max)
  have hAB : A + B = V := by omega
  let SA : Finset (Fin V) := Finset.univ.filter (fun u => partOf a u ≠ i_max)
  let SB : Finset (Fin V) := Finset.univ.filter (fun u => partOf a u = i_max)
  have hSB_c : SB.card = B := card_partOf_eq a i_max
  have hSA_c : SA.card = A := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin V)))
      (p := fun u => partOf a u = i_max)
    rw [Finset.card_univ, Fintype.card_fin, hSB_c] at this
    have heq : SA = Finset.univ.filter (fun u : Fin V => ¬ partOf a u = i_max) := by ext u; simp [SA]
    rw [heq]; omega
  let eA : SA ≃ Fin A := Fintype.equivFinOfCardEq (by simp [hSA_c])
  let eB : SB ≃ Fin B := Fintype.equivFinOfCardEq (by simp [hSB_c])
  let emb : Fin V → Fin (A + B) := fun u =>
    if h : partOf a u ≠ i_max then ⟨(eA ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩⟩).val, by omega⟩
    else ⟨A + (eB ⟨u, mem_filter.mpr ⟨mem_univ _, not_not.mp h⟩⟩).val, by omega⟩
  have hemb_inj : Function.Injective emb := by
    intro u₁ u₂ heq
    by_cases h1 : partOf a u₁ ≠ i_max <;> by_cases h2 : partOf a u₂ ≠ i_max
    · dsimp [emb] at heq; rw [dif_pos h1, dif_pos h2] at heq
      have := congrArg Fin.val heq; simp at this
      exact congrArg Subtype.val (eA.injective (Fin.ext this))
    · exfalso; dsimp [emb] at heq; rw [dif_pos h1, dif_neg h2] at heq
      have := congrArg Fin.val heq; simp at this
      have := (eA ⟨u₁, mem_filter.mpr ⟨mem_univ _, h1⟩⟩).isLt; omega
    · exfalso; dsimp [emb] at heq; rw [dif_neg h1, dif_pos h2] at heq
      have := congrArg Fin.val heq; simp at this
      have := (eA ⟨u₂, mem_filter.mpr ⟨mem_univ _, h2⟩⟩).isLt; omega
    · dsimp [emb] at heq; rw [dif_neg h1, dif_neg h2] at heq
      have := congrArg Fin.val heq; simp at this
      exact congrArg Subtype.val (eB.injective (Fin.ext (by omega)))
  have hemb_adj : ∀ u v : Fin V, (graphMultipartite a).Adj u v → (graphJoinCliqueIndep A B).Adj (emb u) (emb v) := by
    intro u v hadj
    refine ⟨hemb_inj.ne hadj.ne, ?_⟩
    by_cases hu : partOf a u ≠ i_max
    · left; dsimp [emb]; rw [dif_pos hu]; exact (eA _).isLt
    · right; have hv : partOf a v ≠ i_max := fun h => hadj ((not_not.mp hu).trans h.symm)
      dsimp [emb]; rw [dif_pos hv]; exact (eA _).isLt
  refine ⟨⟨fun u => φ (emb u), hφ_inj.comp hemb_inj⟩, ?_⟩
  intro u₁ v₁ u₂ v₂ h1 h2 hcol
  have hs := hφ_rain (hemb_adj u₁ v₁ h1) (hemb_adj u₂ v₂ h2) hcol
  rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨hemb_inj ha, hemb_inj hb⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨hemb_inj ha, hemb_inj hb⟩)

/-! ### 6. Double-Counting Monochromatic Edge-Pairs Inside Random `W` -/

/-- Unordered pairs of distinct monochromatic edges inside `W` (using canonical orientation). -/
private def monoPairs {n m t : ℕ} (c : BalancedColoring n m t) (W : Finset (Fin n)) :
    Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  Finset.univ.filter fun p =>
    p.1.1 ∈ W ∧ p.1.2 ∈ W ∧ p.2.1 ∈ W ∧ p.2.2 ∈ W ∧
    p.1.1.val < p.1.2.val ∧ p.2.1.val < p.2.2.val ∧
    (p.1.1.val < p.2.1.val ∨ (p.1.1.val = p.2.1.val ∧ p.1.2.val < p.2.2.val)) ∧
    c.color p.1.1 p.1.2 = c.color p.2.1 p.2.2

/-- Deleting one vertex per monochromatic pair yields a rainbow clique inside `W`! -/
private lemma exists_rainbow_clique_subset {n m t A : ℕ} (c : BalancedColoring n m t)
    (W : Finset (Fin n)) (hWc : W.card = 2 * A) (hmp : (monoPairs c W).card ≤ A) :
    ∃ S : Finset (Fin n), S ⊆ W ∧ S.card = A ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x ≠ y → z ≠ w →
        c.color x y = c.color z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  let del : Finset (Fin n) := (monoPairs c W).image (fun p => p.1.1)
  have hdel_le : del.card ≤ A := Finset.card_image_le.trans hmp
  have hrem_ge : A ≤ (W \ del).card := by
    have := Finset.card_sdiff_add_card_inter W del
    have : (W ∩ del).card ≤ A := (Finset.card_le_card Finset.inter_subset_right).trans hdel_le
    omega
  rcases Finset.exists_subset_card_eq hrem_ge with ⟨S, hS_sub, hSc⟩
  refine ⟨S, hS_sub.trans Finset.sdiff_subset, hSc, ?_⟩
  intro x hx y hy z hz w hw hxy hzw hcol
  by_contra hne
  let x1 : Fin n := if x.val < y.val then x else y
  let y1 : Fin n := if x.val < y.val then y else x
  let x2 : Fin n := if z.val < w.val then z else w
  let y2 : Fin n := if z.val < w.val then w else z
  have h1S : x1 ∈ S ∧ y1 ∈ S := by dsimp [x1, y1]; split_ifs <;> exact ⟨‹_›, ‹_›⟩
  have h2S : x2 ∈ S ∧ y2 ∈ S := by dsimp [x2, y2]; split_ifs <;> exact ⟨‹_›, ‹_›⟩
  have hl1 : x1.val < y1.val := by
    dsimp [x1, y1]; split_ifs with h
    · exact h
    · have : x.val ≠ y.val := fun e => hxy (Fin.ext e); omega
  have hl2 : x2.val < y2.val := by
    dsimp [x2, y2]; split_ifs with h
    · exact h
    · have : z.val ≠ w.val := fun e => hzw (Fin.ext e); omega
  have hc1 : c.color x1 y1 = c.color x y := by dsimp [x1, y1]; split_ifs <;> simp [c.symm]
  have hc2 : c.color x2 y2 = c.color z w := by dsimp [x2, y2]; split_ifs <;> simp [c.symm]
  have hpair_ne : (x1, y1) ≠ (x2, y2) := by
    intro heq
    rcases Prod.mk.inj heq with ⟨hx_e, hy_e⟩
    apply hne
    dsimp [x1, y1, x2, y2] at hx_e hy_e
    split_ifs at hx_e hy_e <;> simp_all
  have hord : (x1.val < x2.val ∨ (x1.val = x2.val ∧ y1.val < y2.val)) ∨
      (x2.val < x1.val ∨ (x2.val = x1.val ∧ y2.val < y1.val)) := by
    by_cases hx_eq : x1.val = x2.val
    · have hy_ne : y1.val ≠ y2.val := fun e => hpair_ne (Prod.ext (Fin.ext hx_eq) (Fin.ext e))
      omega
    · omega
  rcases hord with ho | ho
  · have hmem : ((x1, y1), (x2, y2)) ∈ monoPairs c W :=
      mem_filter.mpr ⟨mem_univ _, (hS_sub.trans Finset.sdiff_subset) h1S.1,
        (hS_sub.trans Finset.sdiff_subset) h1S.2, (hS_sub.trans Finset.sdiff_subset) h2S.1,
        (hS_sub.trans Finset.sdiff_subset) h2S.2, hl1, hl2, ho, hc1.trans (hcol.trans hc2.symm)⟩
    exact (mem_sdiff.mp (hS_sub h1S.1)).2 (mem_image.mpr ⟨_, hmem, rfl⟩)
  · have hmem : ((x2, y2), (x1, y1)) ∈ monoPairs c W :=
      mem_filter.mpr ⟨mem_univ _, (hS_sub.trans Finset.sdiff_subset) h2S.1,
        (hS_sub.trans Finset.sdiff_subset) h2S.2, (hS_sub.trans Finset.sdiff_subset) h1S.1,
        (hS_sub.trans Finset.sdiff_subset) h1S.2, hl2, hl1, ho, hc2.trans (hcol.symm.trans hc1.symm)⟩
    exact (mem_sdiff.mp (hS_sub h2S.1)).2 (mem_image.mpr ⟨_, hmem, rfl⟩)

/-- Double-counting bound on `∑ W, |monoPairs c W|`:
`∑ W ∈ powersetCard a' univ, |monoPairs c W| ≤ C(n, a') * (a'^4 / (8 m) + a'^3 / (2 m))`
(stated integer-exact multiplied by `8 * m`). -/
private lemma sum_card_monoPairs_le {n m t a' : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ha' : 4 ≤ a') (han : a' ≤ n) (_hm : 1 ≤ m) :
    8 * m * ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard a', (monoPairs c W).card ≤
      n.choose a' * (a' ^ 4 + 4 * a' ^ 3) := by
  classical
  let P := (Finset.univ : Finset (Fin n)).powersetCard a'
  let allMP := monoPairs c Finset.univ
  have hswap : ∑ W ∈ P, (monoPairs c W).card =
      ∑ p ∈ allMP, (P.filter (fun W => ({p.1.1, p.1.2, p.2.1, p.2.2} : Finset (Fin n)) ⊆ W)).card := by
    have h1 : ∀ W : Finset (Fin n), (monoPairs c W).card =
        ∑ p ∈ allMP, if ({p.1.1, p.1.2, p.2.1, p.2.2} : Finset (Fin n)) ⊆ W then 1 else 0 := by
      intro W
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1; ext p; simp [monoPairs, allMP, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      tauto
    rw [Finset.sum_congr rfl fun W _ => h1 W, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  rw [hswap]
  let MP3 := allMP.filter (fun p => ({p.1.1, p.1.2, p.2.1, p.2.2} : Finset (Fin n)).card = 3)
  let MP4 := allMP.filter (fun p => ({p.1.1, p.1.2, p.2.1, p.2.2} : Finset (Fin n)).card = 4)
  have hsplit : allMP = MP3 ∪ MP4 := by
    ext p; simp only [MP3, MP4, mem_union, mem_filter]
    constructor
    · intro hp
      rcases (mem_filter.mp hp).2 with ⟨_, _, _, _, h1, h2, h3, _⟩
      have hcard_ge3 : 3 ≤ ({p.1.1, p.1.2, p.2.1, p.2.2} : Finset (Fin n)).card := by
        by_contra hlt; push Not at hlt
        have h12 : p.1.1 ≠ p.1.2 := fun e => by rw [e] at h1; omega
        have h34 : p.2.1 ≠ p.2.2 := fun e => by rw [e] at h2; omega
        have hsub : ({p.1.1, p.1.2} : Finset (Fin n)) ⊆ {p.1.1, p.1.2, p.2.1, p.2.2} := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair h12]; omega)
        have h3m : p.2.1 ∈ ({p.1.1, p.1.2} : Finset (Fin n)) := heq ▸ by simp
        have h4m : p.2.2 ∈ ({p.1.1, p.1.2} : Finset (Fin n)) := heq ▸ by simp
        simp only [mem_insert, mem_singleton] at h3m h4m
        rcases h3m with e3 | e3 <;> rcases h4m with e4 | e4 <;>
          simp [Fin.ext_iff] at e3 e4 <;> omega
      have hcard_le4 : ({p.1.1, p.1.2, p.2.1, p.2.2} : Finset (Fin n)).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
      have : ({p.1.1, p.1.2, p.2.1, p.2.2} : Finset (Fin n)).card = 3 ∨
          ({p.1.1, p.1.2, p.2.1, p.2.2} : Finset (Fin n)).card = 4 := by omega
      exact this.imp (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint MP3 MP4 := by
    rw [Finset.disjoint_left]; intro p h3 h4
    have := (mem_filter.mp h3).2; have := (mem_filter.mp h4).2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hsum3 : ∑ p ∈ MP3, (P.filter (fun W => ({p.1.1, p.1.2, p.2.1, p.2.2} : Finset (Fin n)) ⊆ W)).card =
      MP3.card * (n - 3).choose (a' - 3) := by
    calc ∑ p ∈ MP3, (P.filter (fun W => ({p.1.1, p.1.2, p.2.1, p.2.2} : Finset (Fin n)) ⊆ W)).card
        = ∑ _p ∈ MP3, (n - 3).choose (a' - 3) := Finset.sum_congr rfl fun p hp => by
            have hc := (mem_filter.mp hp).2
            have h := card_powersetCard_superset (n := n) (a := a') {p.1.1, p.1.2, p.2.1, p.2.2} (by omega)
            rw [hc] at h; exact h
      _ = MP3.card * (n - 3).choose (a' - 3) := by rw [Finset.sum_const, smul_eq_mul]
  have hsum4 : ∑ p ∈ MP4, (P.filter (fun W => ({p.1.1, p.1.2, p.2.1, p.2.2} : Finset (Fin n)) ⊆ W)).card =
      MP4.card * (n - 4).choose (a' - 4) := by
    calc ∑ p ∈ MP4, (P.filter (fun W => ({p.1.1, p.1.2, p.2.1, p.2.2} : Finset (Fin n)) ⊆ W)).card
        = ∑ _p ∈ MP4, (n - 4).choose (a' - 4) := Finset.sum_congr rfl fun p hp => by
            have hc := (mem_filter.mp hp).2
            have h := card_powersetCard_superset (n := n) (a := a') {p.1.1, p.1.2, p.2.1, p.2.2} (by omega)
            rw [hc] at h; exact h
      _ = MP4.card * (n - 4).choose (a' - 4) := by rw [Finset.sum_const, smul_eq_mul]
  rw [hsum3, hsum4]
  -- Bound `2 * MP3.card ≤ n * m * t^2` (each unordered cherry has a UNIQUE apex `x` and 2 leaves `{y, z}`).
  have hMP3_le : 2 * MP3.card ≤ n * m * t ^ 2 := by
    let cherries := Finset.univ.filter fun q : Fin n × (Fin n × Fin n) =>
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1.val < q.2.2.val ∧ c.color q.1 q.2.1 = c.color q.1 q.2.2
    have hch_le : 2 * cherries.card ≤ n * m * t ^ 2 := by
      have hpair_eq : 2 * cherries.card = (Finset.univ.filter fun q : Fin n × (Fin n × Fin n) =>
          q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2 ∧ c.color q.1 q.2.1 = c.color q.1 q.2.2).card := by
        let big := Finset.univ.filter fun q : Fin n × (Fin n × Fin n) =>
          q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2 ∧ c.color q.1 q.2.1 = c.color q.1 q.2.2
        let sw := cherries.image (fun q => (q.1, (q.2.2, q.2.1)))
        have hsw_c : sw.card = cherries.card := Finset.card_image_of_injective _ fun a b h => by
          rcases Prod.mk.inj h with ⟨h1, h2⟩; rcases Prod.mk.inj h2 with ⟨h3, h4⟩
          exact Prod.ext h1 (Prod.ext h4 h3)
        have hbig_eq : big = cherries ∪ sw := by
          ext ⟨x, y, z⟩; simp only [big, cherries, sw, mem_union, mem_filter, mem_univ, true_and, mem_image]
          constructor
          · rintro ⟨hxy, hxz, hyz, hc⟩
            rcases lt_or_gt_of_ne (fun e => hyz (Fin.ext e)) with h | h
            · exact Or.inl ⟨hxy, hxz, h, hc⟩
            · exact Or.inr ⟨(x, z, y), ⟨hxz, hxy, h, hc.symm⟩, rfl⟩
          · rintro (⟨hxy, hxz, h, hc⟩ | ⟨⟨x', y', z'⟩, ⟨h1, h2, h3, hc⟩, heq⟩)
            · exact ⟨hxy, hxz, fun e => by rw [e] at h; omega, hc⟩
            · rcases Prod.mk.inj heq with ⟨hx_e, hp⟩; rcases Prod.mk.inj hp with ⟨hy_e, hz_e⟩
              dsimp at hx_e hy_e hz_e
              subst hx_e; rw [← hy_e, ← hz_e]
              exact ⟨h2, h1, fun e => by rw [e] at h3; exact lt_irrefl _ h3, hc.symm⟩
        have hdisj_c : Disjoint cherries sw := by
          rw [Finset.disjoint_left]; intro q h1 h2
          rcases mem_image.mp h2 with ⟨q', hq', heq⟩
          have hl1 := (mem_filter.mp h1).2.2.2.1
          have hl2 := (mem_filter.mp hq').2.2.2.1
          rw [← heq] at hl1; dsimp at hl1; exact lt_asymm hl1 hl2
        change 2 * cherries.card = big.card
        rw [hbig_eq, Finset.card_union_of_disjoint hdisj_c, hsw_c]; omega
      rw [hpair_eq]
      have hsub_u : (Finset.univ.filter fun q : Fin n × (Fin n × Fin n) =>
          q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2 ∧ c.color q.1 q.2.1 = c.color q.1 q.2.2) ⊆
          (Finset.univ : Finset (Fin n)).biUnion fun x =>
            (Finset.univ : Finset (Fin m)).biUnion fun α =>
              ((c.colorNeighbors x α) ×ˢ (c.colorNeighbors x α)).image (fun yz => (x, yz)) := by
        intro ⟨x, y, z⟩ hq
        rcases (mem_filter.mp hq).2 with ⟨hxy, hxz, _, hc⟩
        exact mem_biUnion.mpr ⟨x, mem_univ _, mem_biUnion.mpr ⟨c.color x y, mem_univ _,
          mem_image.mpr ⟨(y, z), mem_product.mpr ⟨c.mem_colorNeighbors.mpr ⟨show y ≠ x from hxy.symm, rfl⟩,
            c.mem_colorNeighbors.mpr ⟨show z ≠ x from hxz.symm, hc.symm⟩⟩, rfl⟩⟩⟩
      calc _ ≤ ∑ x : Fin n, ∑ α : Fin m,
              (((c.colorNeighbors x α) ×ˢ (c.colorNeighbors x α)).image (fun yz => (x, yz))).card :=
              (Finset.card_le_card hsub_u).trans (Finset.card_biUnion_le.trans
                (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
        _ ≤ ∑ x : Fin n, ∑ α : Fin m, t * t := Finset.sum_le_sum fun x _ =>
              Finset.sum_le_sum fun α _ => Finset.card_image_le.trans (by
                rw [Finset.card_product, c.card_colorNeighbors])
        _ = n * m * t ^ 2 := by simp; ring
    have hinj : MP3.card ≤ cherries.card := by
      let ordPair (u v : Fin n) : Fin n × Fin n := if u.val ≤ v.val then (u, v) else (v, u)
      have hord_lt : ∀ u v : Fin n, u ≠ v → (ordPair u v).1.val < (ordPair u v).2.val := fun u v hne => by
        dsimp [ordPair]; split_ifs with h
        · exact lt_of_le_of_ne h (fun e => hne (Fin.ext e))
        · exact Nat.lt_of_not_ge h
      have hord_set : ∀ u v : Fin n, ({(ordPair u v).1, (ordPair u v).2} : Finset (Fin n)) = {u, v} := fun u v => by
        dsimp [ordPair]; split_ifs <;> simp [Finset.pair_comm]
      have hord_ne : ∀ x u v : Fin n, x ≠ u → x ≠ v →
          x ≠ (ordPair u v).1 ∧ x ≠ (ordPair u v).2 := fun x u v h1 h2 => by
        dsimp [ordPair]; split_ifs <;> exact ⟨‹_›, ‹_›⟩
      have hord_col : ∀ x u v : Fin n, c.color x u = c.color x v →
          c.color x (ordPair u v).1 = c.color x (ordPair u v).2 := fun x u v hc => by
        dsimp [ordPair]; split_ifs
        · exact hc
        · exact hc.symm
      let toCh : (Fin n × Fin n) × (Fin n × Fin n) → Fin n × (Fin n × Fin n) := fun p =>
        if p.1.1 = p.2.1 then (p.1.1, ordPair p.1.2 p.2.2)
        else if p.1.1 = p.2.2 then (p.1.1, ordPair p.1.2 p.2.1)
        else if p.1.2 = p.2.1 then (p.1.2, ordPair p.1.1 p.2.2)
        else (p.1.2, ordPair p.1.1 p.2.1)
      have hpair_eq_of_set : ∀ a b c d : Fin n, a.val < b.val → c.val < d.val →
          ({a, b} : Finset (Fin n)) = {c, d} → a = c ∧ b = d := fun a b c d hab hcd heq => by
        have ha : a = c ∨ a = d := by simpa using (Finset.ext_iff.mp heq a).mp (by simp)
        have hb : b = c ∨ b = d := by simpa using (Finset.ext_iff.mp heq b).mp (by simp)
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | omega
      have hrecon : ∀ r ∈ MP3, ∀ x y z : Fin n, toCh r = (x, (y, z)) →
          (({r.1.1, r.1.2} : Finset (Fin n)) = {x, y} ∧ ({r.2.1, r.2.2} : Finset (Fin n)) = {x, z}) ∨
          (({r.1.1, r.1.2} : Finset (Fin n)) = {x, z} ∧ ({r.2.1, r.2.2} : Finset (Fin n)) = {x, y}) := by
        intro r hr x y z htr
        have hpair : ∀ a b d : Fin n,
            (({a, b} : Finset (Fin n)) = {a, (ordPair b d).1} ∧ ({a, d} : Finset (Fin n)) = {a, (ordPair b d).2}) ∨
            (({a, b} : Finset (Fin n)) = {a, (ordPair b d).2} ∧ ({a, d} : Finset (Fin n)) = {a, (ordPair b d).1}) :=
          fun a b d => by
            dsimp [ordPair]; by_cases h : b.val ≤ d.val
            · rw [if_pos h]; exact Or.inl ⟨rfl, rfl⟩
            · rw [if_neg h]; exact Or.inr ⟨rfl, rfl⟩
        dsimp [toCh] at htr
        by_cases h1 : r.1.1 = r.2.1
        · rw [if_pos h1] at htr
          rcases Prod.mk.inj htr with ⟨hx, hyz⟩; rcases Prod.mk.inj hyz with ⟨hy, hz⟩
          subst hx; subst hy; subst hz
          rcases hpair r.1.1 r.1.2 r.2.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨ha, by rw [← h1]; exact hb⟩
          · exact Or.inr ⟨ha, by rw [← h1]; exact hb⟩
        · rw [if_neg h1] at htr
          by_cases h2 : r.1.1 = r.2.2
          · rw [if_pos h2] at htr
            rcases Prod.mk.inj htr with ⟨hx, hyz⟩; rcases Prod.mk.inj hyz with ⟨hy, hz⟩
            subst hx; subst hy; subst hz
            rcases hpair r.1.1 r.1.2 r.2.1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Or.inl ⟨ha, by rw [Finset.pair_comm, ← h2]; exact hb⟩
            · exact Or.inr ⟨ha, by rw [Finset.pair_comm, ← h2]; exact hb⟩
          · rw [if_neg h2] at htr
            by_cases h3 : r.1.2 = r.2.1
            · rw [if_pos h3] at htr
              rcases Prod.mk.inj htr with ⟨hx, hyz⟩; rcases Prod.mk.inj hyz with ⟨hy, hz⟩
              subst hx; subst hy; subst hz
              rcases hpair r.1.2 r.1.1 r.2.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact Or.inl ⟨by rw [Finset.pair_comm]; exact ha, by rw [← h3]; exact hb⟩
              · exact Or.inr ⟨by rw [Finset.pair_comm]; exact ha, by rw [← h3]; exact hb⟩
            · rw [if_neg h3] at htr
              have h4 : r.1.2 = r.2.2 := by
                rcases mem_filter.mp hr with ⟨hra, hrc⟩
                rcases (mem_filter.mp hra).2 with ⟨_, _, _, _, hl1, hl2, _, _⟩
                by_contra hno
                have hc4 : ({r.1.1, r.1.2, r.2.1, r.2.2} : Finset (Fin n)).card = 4 := by
                  rw [Finset.card_insert_of_notMem (by simp [show r.1.1 ≠ r.1.2 from fun e => ne_of_lt hl1 (congrArg Fin.val e), h1, h2]),
                    Finset.card_insert_of_notMem (by simp [h3, hno]),
                    Finset.card_pair (fun e => ne_of_lt hl2 (congrArg Fin.val e))]
                omega
              rcases Prod.mk.inj htr with ⟨hx, hyz⟩; rcases Prod.mk.inj hyz with ⟨hy, hz⟩
              subst hx; subst hy; subst hz
              rcases hpair r.1.2 r.1.1 r.2.1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact Or.inl ⟨by rw [Finset.pair_comm]; exact ha, by rw [Finset.pair_comm, ← h4]; exact hb⟩
              · exact Or.inr ⟨by rw [Finset.pair_comm]; exact ha, by rw [Finset.pair_comm, ← h4]; exact hb⟩
      refine Finset.card_le_card_of_injOn toCh ?_ ?_
      · intro p hp
        rcases mem_filter.mp hp with ⟨hpall, hpc3⟩
        rcases (mem_filter.mp hpall).2 with ⟨_, _, _, _, hl1, hl2, ho, hc⟩
        have h12 : p.1.1 ≠ p.1.2 := fun e => ne_of_lt hl1 (congrArg Fin.val e)
        have h34 : p.2.1 ≠ p.2.2 := fun e => ne_of_lt hl2 (congrArg Fin.val e)
        have hshare : p.1.1 = p.2.1 ∨ p.1.1 = p.2.2 ∨ p.1.2 = p.2.1 ∨ p.1.2 = p.2.2 := by
          by_contra hno; push Not at hno
          have hc4 : ({p.1.1, p.1.2, p.2.1, p.2.2} : Finset (Fin n)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [h12, hno.1, hno.2.1]),
              Finset.card_insert_of_notMem (by simp [hno.2.2.1, hno.2.2.2]),
              Finset.card_pair h34]
          omega
        dsimp [toCh]
        by_cases ha : p.1.1 = p.2.1
        · rw [if_pos ha]
          have hne : p.1.2 ≠ p.2.2 := fun e => by
            rcases ho with h | ⟨_, h⟩
            · exact lt_irrefl _ (by rw [ha] at h; exact h)
            · exact lt_irrefl _ (by rw [e] at h; exact h)
          have h12' : p.1.1 ≠ p.2.2 := by rw [ha]; exact h34
          have hce : c.color p.1.1 p.1.2 = c.color p.1.1 p.2.2 := by rw [hc, ha]
          exact mem_filter.mpr ⟨mem_univ _, (hord_ne _ _ _ h12 h12').1, (hord_ne _ _ _ h12 h12').2,
            hord_lt _ _ hne, hord_col _ _ _ hce⟩
        · rw [if_neg ha]
          by_cases hb : p.1.1 = p.2.2
          · rw [if_pos hb]
            have hne : p.1.2 ≠ p.2.1 := fun e => by
              have h1' : p.2.1.val < p.1.1.val := by rwa [hb]
              have h2' : p.1.1.val < p.2.1.val := by rwa [← e]
              exact lt_asymm h1' h2'
            have h12' : p.1.1 ≠ p.2.1 := by rw [hb]; exact h34.symm
            have hce : c.color p.1.1 p.1.2 = c.color p.1.1 p.2.1 := by
              rw [hc, c.symm p.2.1 p.2.2, ← hb]
            exact mem_filter.mpr ⟨mem_univ _, (hord_ne _ _ _ h12 h12').1, (hord_ne _ _ _ h12 h12').2,
              hord_lt _ _ hne, hord_col _ _ _ hce⟩
          · rw [if_neg hb]
            by_cases hd : p.1.2 = p.2.1
            · rw [if_pos hd]
              have hne : p.1.1 ≠ p.2.2 := fun e => by
                have h1' : p.1.1.val < p.2.1.val := by rwa [← hd]
                have h2' : p.2.1.val < p.1.1.val := by rwa [e]
                exact lt_asymm h1' h2'
              have h12' : p.1.2 ≠ p.2.2 := by rw [hd]; exact h34
              have hce : c.color p.1.2 p.1.1 = c.color p.1.2 p.2.2 := by
                rw [c.symm p.1.2 p.1.1, hc, hd]
              exact mem_filter.mpr ⟨mem_univ _, (hord_ne _ _ _ h12.symm h12').1, (hord_ne _ _ _ h12.symm h12').2,
                hord_lt _ _ hne, hord_col _ _ _ hce⟩
            · rw [if_neg hd]
              have he : p.1.2 = p.2.2 := by tauto
              have hne : p.1.1 ≠ p.2.1 := fun e => by
                rcases ho with h | ⟨_, h2⟩
                · exact lt_irrefl _ (by rw [e] at h; exact h)
                · exact lt_irrefl _ (by rw [he] at h2; exact h2)
              have h12' : p.1.2 ≠ p.2.1 := by rw [he]; exact h34.symm
              have hce : c.color p.1.2 p.1.1 = c.color p.1.2 p.2.1 := by
                rw [c.symm p.1.2 p.1.1, hc, he, c.symm p.2.1 p.2.2]
              exact mem_filter.mpr ⟨mem_univ _, (hord_ne _ _ _ h12.symm h12').1, (hord_ne _ _ _ h12.symm h12').2,
                hord_lt _ _ hne, hord_col _ _ _ hce⟩
      · intro p hp q hq heq
        rcases (mem_filter.mp (mem_filter.mp hp).1).2 with ⟨_, _, _, _, pl1, pl2, pho, _⟩
        rcases (mem_filter.mp (mem_filter.mp hq).1).2 with ⟨_, _, _, _, ql1, ql2, qho, _⟩
        rcases hrecon p hp (toCh p).1 (toCh p).2.1 (toCh p).2.2 rfl with hp1 | hp1 <;>
          rcases hrecon q hq (toCh p).1 (toCh p).2.1 (toCh p).2.2 heq.symm with hq1 | hq1
        · rcases hpair_eq_of_set _ _ _ _ pl1 ql1 (hp1.1.trans hq1.1.symm) with ⟨e1, e2⟩
          rcases hpair_eq_of_set _ _ _ _ pl2 ql2 (hp1.2.trans hq1.2.symm) with ⟨e3, e4⟩
          exact Prod.ext (Prod.ext e1 e2) (Prod.ext e3 e4)
        · exfalso
          rcases hpair_eq_of_set _ _ _ _ pl1 ql2 (hp1.1.trans hq1.2.symm) with ⟨e1, e2⟩
          rcases hpair_eq_of_set _ _ _ _ pl2 ql1 (hp1.2.trans hq1.1.symm) with ⟨e3, e4⟩
          rw [e1, e2, e3, e4] at pho; omega
        · exfalso
          rcases hpair_eq_of_set _ _ _ _ pl1 ql2 (hp1.1.trans hq1.2.symm) with ⟨e1, e2⟩
          rcases hpair_eq_of_set _ _ _ _ pl2 ql1 (hp1.2.trans hq1.1.symm) with ⟨e3, e4⟩
          rw [e1, e2, e3, e4] at pho; omega
        · rcases hpair_eq_of_set _ _ _ _ pl1 ql1 (hp1.1.trans hq1.1.symm) with ⟨e1, e2⟩
          rcases hpair_eq_of_set _ _ _ _ pl2 ql2 (hp1.2.trans hq1.2.symm) with ⟨e3, e4⟩
          exact Prod.ext (Prod.ext e1 e2) (Prod.ext e3 e4)
    exact (Nat.mul_le_mul_left 2 hinj).trans hch_le
  -- Bound `8 * MP4.card ≤ m * n^2 * t^2`.
  have hMP4_le : 8 * MP4.card ≤ m * n ^ 2 * t ^ 2 := by
    let ordE (α : Fin m) := Finset.univ.filter (fun e : Fin n × Fin n => e.1.val < e.2.val ∧ c.color e.1 e.2 = α)
    have hordE_le : ∀ α : Fin m, 2 * (ordE α).card ≤ n * t := fun α => by
      let big := Finset.univ.filter (fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ c.color e.1 e.2 = α)
      have hbig_c : big.card = n * t := by
        have : big = Finset.univ.biUnion fun x => (c.colorNeighbors x α).image (fun y => (x, y)) := by
          ext ⟨x, y⟩; simp [big, c.mem_colorNeighbors, eq_comm]
        rw [this, Finset.card_biUnion (fun x _ x' _ hne => by
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro e h1 h2
          rcases mem_image.mp h1 with ⟨_, _, rfl⟩; rcases mem_image.mp h2 with ⟨_, _, he⟩
          exact hne (congrArg Prod.fst he).symm)]
        have hci : ∀ x : Fin n, ((c.colorNeighbors x α).image (fun y => (x, y))).card = t := fun x => by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), c.card_colorNeighbors]
        simp [hci]
      have hbig_eq : 2 * (ordE α).card = big.card := by
        let sw := (ordE α).image (fun e => (e.2, e.1))
        have hsw_c : sw.card = (ordE α).card := Finset.card_image_of_injective _ fun a b h => by
          rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1
        have heq : big = ordE α ∪ sw := by
          ext ⟨x, y⟩; simp only [big, ordE, sw, mem_union, mem_filter, mem_univ, true_and, mem_image]
          constructor
          · rintro ⟨hne, hc⟩
            rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with h | h
            · exact Or.inl ⟨h, hc⟩
            · exact Or.inr ⟨(y, x), ⟨h, by rw [c.symm]; exact hc⟩, rfl⟩
          · rintro (⟨h, hc⟩ | ⟨⟨y', x'⟩, ⟨h, hc⟩, he⟩)
            · exact ⟨fun e => by rw [e] at h; omega, hc⟩
            · rcases Prod.mk.inj he with ⟨hy_e, hx_e⟩; dsimp at hy_e hx_e
              rw [← hy_e, ← hx_e]
              exact ⟨fun e => by rw [e] at h; exact lt_irrefl _ h, by rw [c.symm]; exact hc⟩
        have hdj : Disjoint (ordE α) sw := by
          rw [Finset.disjoint_left]; intro e h1 h2
          rcases mem_image.mp h2 with ⟨e', he', heq⟩
          have hl1 := (mem_filter.mp h1).2.1; have hl2 := (mem_filter.mp he').2.1
          rw [← heq] at hl1; dsimp at hl1; exact lt_asymm hl1 hl2
        rw [heq, Finset.card_union_of_disjoint hdj, hsw_c]; omega
      omega
    have h2MP4 : 2 * MP4.card ≤ ∑ α : Fin m, (ordE α).card ^ 2 := by
      let bigP := (Finset.univ : Finset (Fin m)).biUnion fun α => (ordE α) ×ˢ (ordE α)
      have hbigP_le : bigP.card ≤ ∑ α : Fin m, (ordE α).card ^ 2 :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun α _ => by rw [Finset.card_product]; simp [sq])
      let swMP := MP4.image (fun p => (p.2, p.1))
      have hsw_c : swMP.card = MP4.card := Finset.card_image_of_injective _ fun a b h => by
        rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1
      have hdj : Disjoint MP4 swMP := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rcases mem_image.mp h2 with ⟨p', hp', heq⟩
        have ho1 := (mem_filter.mp (mem_filter.mp h1).1).2.2.2.2.2.2.2.1
        have ho2 := (mem_filter.mp (mem_filter.mp hp').1).2.2.2.2.2.2.2.1
        rw [← heq] at ho1; dsimp at ho1
        rcases ho1 with h | ⟨h1, h2⟩ <;> rcases ho2 with g | ⟨g1, g2⟩
        · exact lt_asymm h g
        · rw [g1] at h; exact lt_irrefl _ h
        · rw [h1] at g; exact lt_irrefl _ g
        · exact lt_asymm h2 g2
      have hsub : MP4 ∪ swMP ⊆ bigP := by
        intro ⟨e1, e2⟩ hp
        rcases mem_union.mp hp with h | h
        · rcases (mem_filter.mp (mem_filter.mp h).1).2 with ⟨_, _, _, _, hl1, hl2, _, hc⟩
          exact mem_biUnion.mpr ⟨c.color e1.1 e1.2, mem_univ _,
            mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hl1, rfl⟩,
              mem_filter.mpr ⟨mem_univ _, hl2, hc.symm⟩⟩⟩
        · rcases mem_image.mp h with ⟨⟨e2', e1'⟩, hp', heq⟩
          rcases Prod.mk.inj heq with ⟨he1, he2⟩; dsimp at he1 he2
          rw [← he1, ← he2]
          rcases (mem_filter.mp (mem_filter.mp hp').1).2 with ⟨_, _, _, _, hl1, hl2, _, hc⟩
          exact mem_biUnion.mpr ⟨c.color e1'.1 e1'.2, mem_univ _,
            mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hl2, rfl⟩,
              mem_filter.mpr ⟨mem_univ _, hl1, hc⟩⟩⟩
      have := (Finset.card_le_card hsub).trans hbigP_le
      rw [Finset.card_union_of_disjoint hdj, hsw_c] at this; omega
    calc 8 * MP4.card = 4 * (2 * MP4.card) := by ring
      _ ≤ 4 * ∑ α : Fin m, (ordE α).card ^ 2 := Nat.mul_le_mul_left 4 h2MP4
      _ = ∑ α : Fin m, (2 * (ordE α).card) ^ 2 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ _α : Fin m, (n * t) ^ 2 := Finset.sum_le_sum fun α _ => Nat.pow_le_pow_left (hordE_le α) 2
      _ = m * n ^ 2 * t ^ 2 := by simp; ring
  have h1_m : 8 * m * (MP3.card * (n - 3).choose (a' - 3)) ≤ 4 * (n.choose a' * a' ^ 3) := by
    have hmt : m ^ 2 * t ^ 2 ≤ n ^ 2 := by
      have h1 : m * t ≤ n := by omega
      calc m ^ 2 * t ^ 2 = (m * t) ^ 2 := by ring
        _ ≤ n ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : 8 * m * MP3.card ≤ 4 * n ^ 3 := by
      calc 8 * m * MP3.card = 4 * (m * (2 * MP3.card)) := by ring
        _ ≤ 4 * (m * (n * m * t ^ 2)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left m hMP3_le)
        _ = 4 * (n * (m ^ 2 * t ^ 2)) := by ring
        _ ≤ 4 * (n * n ^ 2) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left n hmt)
        _ = 4 * n ^ 3 := by ring
    have hch := choose_sub_mul_pow_le (n := n) (a := a') (s := 3) (by omega) han
    calc 8 * m * (MP3.card * (n - 3).choose (a' - 3))
        = (8 * m * MP3.card) * (n - 3).choose (a' - 3) := by ring
      _ ≤ (4 * n ^ 3) * (n - 3).choose (a' - 3) := Nat.mul_le_mul_right _ h3
      _ = 4 * ((n - 3).choose (a' - 3) * n ^ 3) := by ring
      _ ≤ 4 * (n.choose a' * a' ^ 3) := Nat.mul_le_mul_left 4 hch
  have h2_m : 8 * m * (MP4.card * (n - 4).choose (a' - 4)) ≤ n.choose a' * a' ^ 4 := by
    have hmt : m ^ 2 * t ^ 2 ≤ n ^ 2 := by
      have h1 : m * t ≤ n := by omega
      calc m ^ 2 * t ^ 2 = (m * t) ^ 2 := by ring
        _ ≤ n ^ 2 := Nat.pow_le_pow_left h1 2
    have h4 : 8 * m * MP4.card ≤ n ^ 4 := by
      calc 8 * m * MP4.card = m * (8 * MP4.card) := by ring
        _ ≤ m * (m * n ^ 2 * t ^ 2) := Nat.mul_le_mul_left m hMP4_le
        _ = n ^ 2 * (m ^ 2 * t ^ 2) := by ring
        _ ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul_left _ hmt
        _ = n ^ 4 := by ring
    have hch := choose_sub_mul_pow_le (n := n) (a := a') (s := 4) (by omega) han
    calc 8 * m * (MP4.card * (n - 4).choose (a' - 4))
        = (8 * m * MP4.card) * (n - 4).choose (a' - 4) := by ring
      _ ≤ n ^ 4 * (n - 4).choose (a' - 4) := Nat.mul_le_mul_right _ h4
      _ = (n - 4).choose (a' - 4) * n ^ 4 := mul_comm _ _
      _ ≤ n.choose a' * a' ^ 4 := hch
  rw [mul_add]; linarith

/-! ### 7. Elementary Log Bounds & Pure-Real Shearer Target at `A ≥ 10^8` -/

private lemma log_100000002_lt_19 : Real.log ((10 ^ 8 + 2 : ℕ) : ℝ) < 19 := by
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [show Real.exp 19 = (Real.exp 1) ^ 19 by rw [← Real.exp_nat_mul]; norm_num]
  have h1 : (10 ^ 8 + 2 : ℝ) < (2718 / 1000 : ℝ) ^ 19 := by norm_num
  have h2 := pow_le_pow_left₀ (by norm_num) he 19
  push_cast; linarith

private lemma log_100_ge_46_div_10 : (46 / 10 : ℝ) ≤ Real.log (100 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have he : Real.exp 1 ≤ 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp (46 / 10 : ℝ) ^ 5 = (Real.exp 1) ^ 23 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hle : (2719 / 1000 : ℝ) ^ 23 ≤ (100 : ℝ) ^ 5 := by norm_num
  by_contra hgt; push Not at hgt
  have hp := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 100) (by decide : 5 ≠ 0)
  rw [hpow] at hp
  linarith [pow_le_pow_left₀ (Real.exp_pos 1).le he 23]

/-- Pure-real Shearer target lower bound at `A ≥ 10^8` with `D₀ = ⌊A^{1/4}⌋ ≥ 100`. -/
private lemma mp_shearer_target_ge_B {n m t A B : ℕ}
    (hn : n = m * t + 1) (ht : 1 ≤ t) (hA : 10 ^ 8 ≤ A) (hB : 1 ≤ B)
    (hm : 60 * (A : ℝ) ^ 2 * (B : ℝ) ≤ (m : ℝ) * Real.log ((A + 2 : ℕ) : ℝ)) :
    let D₀ : ℝ := (Nat.sqrt (Nat.sqrt A) : ℝ)
    let p : ℝ := (7 / 10 : ℝ) * D₀ / ((A : ℝ) ^ 2 * (t : ℝ))
    let cW : ℝ := shearerF D₀ - D₀ * shearerF' D₀
    (B : ℝ) ≤
      cW * p * ((7 / 10 : ℝ) * (m : ℝ) * (t : ℝ)) +
      shearerF' D₀ * p ^ 2 * ((n : ℝ) * (A : ℝ) ^ 2 * (t : ℝ)) -
      cW * p ^ 3 * (928 * (m : ℝ) * (A : ℝ) ^ 3 * (t : ℝ) ^ 3) := by
  intro D₀ p cW
  have hA_r : (10 ^ 8 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hD_nat : 100 ≤ Nat.sqrt (Nat.sqrt A) :=
    (Nat.le_sqrt).mpr ((Nat.le_sqrt).mpr (by omega))
  have hD_ge : (100 : ℝ) ≤ D₀ := by dsimp [D₀]; exact_mod_cast hD_nat
  have hD_pos : (0 : ℝ) < D₀ := by linarith
  have hD5_pos : (0 : ℝ) < D₀ + 5 := by linarith
  have hD4_le : D₀ ^ 4 ≤ (A : ℝ) := by
    have h1 := Nat.sqrt_le (Nat.sqrt A)
    have h2 := Nat.sqrt_le A
    have hn4 : (Nat.sqrt (Nat.sqrt A)) ^ 4 ≤ A := by
      calc (Nat.sqrt (Nat.sqrt A)) ^ 4
          = (Nat.sqrt (Nat.sqrt A) * Nat.sqrt (Nat.sqrt A)) *
            (Nat.sqrt (Nat.sqrt A) * Nat.sqrt (Nat.sqrt A)) := by ring
        _ ≤ Nat.sqrt A * Nat.sqrt A := Nat.mul_le_mul h1 h1
        _ ≤ A := h2
    dsimp [D₀]; exact_mod_cast hn4
  have hA_lt_D4 : (A : ℝ) ≤ (D₀ + 1) ^ 4 := by
    have h1 : Nat.sqrt A + 1 ≤ (Nat.sqrt (Nat.sqrt A) + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt (Nat.sqrt A); simpa [sq] using this
    have h2 : A ≤ (Nat.sqrt A + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt A; simpa [sq] using this.le
    have hn4 : A ≤ (Nat.sqrt (Nat.sqrt A) + 1) ^ 4 :=
      h2.trans ((Nat.pow_le_pow_left h1 2).trans_eq (by rw [← pow_mul]))
    have hr : (A : ℝ) ≤ ((Nat.sqrt (Nat.sqrt A) + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast hn4
    dsimp [D₀]; push_cast at hr; exact hr
  set L : ℝ := Real.log ((A + 2 : ℕ) : ℝ)
  set l : ℝ := Real.log (D₀ + 5)
  have hlD_ge : (46 / 10 : ℝ) ≤ Real.log D₀ :=
    log_100_ge_46_div_10.trans (Real.log_le_log (by norm_num) hD_ge)
  have hl_ge : (46 / 10 : ℝ) ≤ l :=
    hlD_ge.trans (Real.log_le_log hD_pos (by linarith))
  have hl_pos : 0 < l := by linarith
  have hL_le : L ≤ (42 / 10 : ℝ) * l := by
    have hA2 : ((A + 2 : ℕ) : ℝ) ≤ (102 / 100 : ℝ) ^ 4 * D₀ ^ 4 := by
      have h1 : D₀ + 1 ≤ (101 / 100 : ℝ) * D₀ := by linarith
      have h2 : (D₀ + 1) ^ 4 ≤ (101 / 100 : ℝ) ^ 4 * D₀ ^ 4 :=
        (pow_le_pow_left₀ (by positivity) h1 4).trans_eq (mul_pow _ _ _)
      have h3 : (2 : ℝ) ≤ ((102 / 100 : ℝ) ^ 4 - (101 / 100 : ℝ) ^ 4) * D₀ ^ 4 := by
        have hD4g : (10 ^ 8 : ℝ) ≤ D₀ ^ 4 := by
          calc (10 ^ 8 : ℝ) = (100 : ℝ) ^ 4 := by norm_num
            _ ≤ D₀ ^ 4 := pow_le_pow_left₀ (by norm_num) hD_ge 4
        nlinarith
      push_cast; linarith
    have hl1 : L ≤ 4 * Real.log (102 / 100 : ℝ) + 4 * Real.log D₀ := by
      calc L ≤ Real.log ((102 / 100 : ℝ) ^ 4 * D₀ ^ 4) := Real.log_le_log (by positivity) hA2
        _ = Real.log ((102 / 100 : ℝ) ^ 4) + Real.log (D₀ ^ 4) := Real.log_mul (by positivity) (by positivity)
        _ = 4 * Real.log (102 / 100 : ℝ) + 4 * Real.log D₀ := by rw [Real.log_pow, Real.log_pow]; push_cast; ring
    have hlog102 : Real.log (102 / 100 : ℝ) ≤ 2 / 100 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hmono : Real.log D₀ ≤ l := Real.log_le_log hD_pos (by linarith)
    linarith
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < A + 2))
  have hm_ge_10000 : (10000 : ℝ) ≤ (m : ℝ) := by
    have hB_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hmL : 60 * (A : ℝ) ^ 2 ≤ (m : ℝ) * L := by
      have : 60 * (A : ℝ) ^ 2 ≤ 60 * (A : ℝ) ^ 2 * (B : ℝ) := le_mul_of_one_le_right (by positivity) hB_r
      linarith
    have hL_ub : L ≤ 2 * (A : ℝ) := by
      have h1 : Real.log ((A + 2 : ℕ) : ℝ) ≤ ((A + 2 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      dsimp only [L]
      push_cast at h1 ⊢; linarith
    have hm_ge_30A : 30 * (A : ℝ) ≤ (m : ℝ) := by
      have hpos2A : (0 : ℝ) < 2 * (A : ℝ) := by positivity
      have hmL_ub : (m : ℝ) * L ≤ (m : ℝ) * (2 * (A : ℝ)) :=
        mul_le_mul_of_nonneg_left hL_ub (Nat.cast_nonneg m)
      have h1 : (30 * (A : ℝ)) * (2 * (A : ℝ)) ≤ (m : ℝ) * (2 * (A : ℝ)) := by linarith
      exact le_of_mul_le_mul_right h1 hpos2A
    linarith
  have hn_ub : (n : ℝ) ≤ (10001 / 10000 : ℝ) * (m : ℝ) * (t : ℝ) := by
    have hn_r : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
    have hmt : (10000 : ℝ) ≤ (m : ℝ) * (t : ℝ) := hm_ge_10000.trans (le_mul_of_one_le_right (by linarith) ht_r)
    linarith
  have hcW_eq : cW = ((2 * D₀ + 5) * l - D₀) / (2 * (D₀ + 5) ^ 2) := by
    dsimp [cW]; unfold shearerF shearerF'
    rw [show Real.log (D₀ + 5) = l from rfl]
    field_simp [hD5_pos.ne']; ring
  have hcW_lb : (8 / 10 : ℝ) * l ≤ cW * D₀ := by
    rw [hcW_eq, show ((2 * D₀ + 5) * l - D₀) / (2 * (D₀ + 5) ^ 2) * D₀ =
        (((2 * D₀ + 5) * l - D₀) * D₀) / (2 * (D₀ + 5) ^ 2) by ring,
      le_div_iff₀ (by positivity)]
    have hpoly : (25 / 100 : ℝ) * D₀ ^ 2 ≤ (4 / 10 : ℝ) * D₀ ^ 2 - 11 * D₀ - 40 := by
      have hid : ((4 / 10 : ℝ) * D₀ ^ 2 - 11 * D₀ - 40) - (25 / 100 : ℝ) * D₀ ^ 2 =
          (15 / 100 : ℝ) * (D₀ - 100) * (D₀ + 25) + (1 / 4 : ℝ) * D₀ + 335 := by ring
      have ht1 : 0 ≤ (15 / 100 : ℝ) * (D₀ - 100) * (D₀ + 25) := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
      linarith
    have hmul : (25 / 100 : ℝ) * D₀ ^ 2 * (46 / 10 : ℝ) ≤ ((4 / 10 : ℝ) * D₀ ^ 2 - 11 * D₀ - 40) * l :=
      mul_le_mul hpoly hl_ge (by norm_num) (le_trans (by positivity) hpoly)
    have hdiff : ((2 * D₀ + 5) * l - D₀) * D₀ - (8 / 10 : ℝ) * l * (2 * (D₀ + 5) ^ 2) =
        ((4 / 10 : ℝ) * D₀ ^ 2 - 11 * D₀ - 40) * l - D₀ ^ 2 := by ring
    linarith [sq_nonneg D₀, hdiff, hmul]
  have hcW_ub : cW ≤ l / (D₀ + 5) := by
    rw [hcW_eq, div_le_div_iff₀ (by positivity) hD5_pos]
    have h1 : (2 * D₀ + 5) * l - D₀ ≤ 2 * (D₀ + 5) * l := by linarith
    have h2 : ((2 * D₀ + 5) * l - D₀) * (D₀ + 5) ≤ 2 * (D₀ + 5) * l * (D₀ + 5) :=
      mul_le_mul_of_nonneg_right h1 hD5_pos.le
    linarith
  have hfp_lb : -(1 / 2 : ℝ) * l ≤ shearerF' D₀ * D₀ ^ 2 := by
    unfold shearerF'
    rw [show Real.log (D₀ + 5) = l from rfl,
      show (1 - l) / (2 * (D₀ + 5) ^ 2) * D₀ ^ 2 = ((1 - l) * D₀ ^ 2) / (2 * (D₀ + 5) ^ 2) by ring,
      le_div_iff₀ (by positivity)]
    have hsq : D₀ ^ 2 ≤ (D₀ + 5) ^ 2 := pow_le_pow_left₀ hD_pos.le (by linarith) 2
    have hml : l * D₀ ^ 2 ≤ l * (D₀ + 5) ^ 2 := mul_le_mul_of_nonneg_left hsq hl_pos.le
    linarith [sq_nonneg D₀]
  have ht3_ub : (7 / 10 : ℝ) ^ 3 * 928 * cW * D₀ ^ 3 / (A : ℝ) ≤ (4 / 100 : ℝ) * l := by
    have h1 : cW * D₀ ^ 3 ≤ l * D₀ ^ 2 := by
      have hsub : cW * D₀ ≤ l := by
        have hD_le : D₀ / (D₀ + 5) ≤ 1 := (div_le_one hD5_pos).mpr (by linarith)
        calc cW * D₀ ≤ (l / (D₀ + 5)) * D₀ := mul_le_mul_of_nonneg_right hcW_ub hD_pos.le
          _ = l * (D₀ / (D₀ + 5)) := by ring
          _ ≤ l * 1 := mul_le_mul_of_nonneg_left hD_le hl_pos.le
          _ = l := mul_one l
      calc cW * D₀ ^ 3 = (cW * D₀) * D₀ ^ 2 := by ring
        _ ≤ l * D₀ ^ 2 := mul_le_mul_of_nonneg_right hsub (sq_nonneg D₀)
    have hDA : D₀ ^ 2 / (A : ℝ) ≤ 1 / 10000 := by
      have h1' : D₀ ^ 2 / (A : ℝ) ≤ 1 / D₀ ^ 2 := by
        rw [div_le_div_iff₀ hA_pos (by positivity)]; linarith [hD4_le]
      exact h1'.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by calc (10000 : ℝ) = (100 : ℝ) ^ 2 := by norm_num
              _ ≤ D₀ ^ 2 := pow_le_pow_left₀ (by norm_num) hD_ge 2))
    calc (7 / 10 : ℝ) ^ 3 * 928 * cW * D₀ ^ 3 / (A : ℝ)
        = (7 / 10 : ℝ) ^ 3 * 928 * (cW * D₀ ^ 3) / (A : ℝ) := by ring
      _ ≤ (7 / 10 : ℝ) ^ 3 * 928 * (l * D₀ ^ 2) / (A : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hA_pos.le
      _ = (7 / 10 : ℝ) ^ 3 * 928 * l * (D₀ ^ 2 / (A : ℝ)) := by ring
      _ ≤ (7 / 10 : ℝ) ^ 3 * 928 * l * (1 / 10000) :=
          mul_le_mul_of_nonneg_left hDA (by positivity)
      _ ≤ (4 / 100 : ℝ) * l := by linarith
  have hcomb_sc : L / 60 ≤
      (49 / 100 : ℝ) * cW * D₀ + (49 / 100 : ℝ) * (10001 / 10000 : ℝ) * shearerF' D₀ * D₀ ^ 2 -
        (7 / 10 : ℝ) ^ 3 * 928 * cW * D₀ ^ 3 / (A : ℝ) := by
    have ht1 : (49 / 100 : ℝ) * ((8 / 10 : ℝ) * l) ≤ (49 / 100 : ℝ) * cW * D₀ := by linarith
    have ht2 : (49 / 100 : ℝ) * (10001 / 10000 : ℝ) * (-(1 / 2 : ℝ) * l) ≤
        (49 / 100 : ℝ) * (10001 / 10000 : ℝ) * shearerF' D₀ * D₀ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hfp_lb (by norm_num : (0 : ℝ) ≤ (49 / 100 : ℝ) * (10001 / 10000 : ℝ))
      linarith
    linarith
  have hRHS_rew : ((m : ℝ) / (A : ℝ) ^ 2) *
        ((49 / 100 : ℝ) * cW * D₀ + (49 / 100 : ℝ) * (10001 / 10000 : ℝ) * shearerF' D₀ * D₀ ^ 2 -
          (7 / 10 : ℝ) ^ 3 * 928 * cW * D₀ ^ 3 / (A : ℝ)) ≤
      cW * p * ((7 / 10 : ℝ) * (m : ℝ) * (t : ℝ)) +
      shearerF' D₀ * p ^ 2 * ((n : ℝ) * (A : ℝ) ^ 2 * (t : ℝ)) -
      cW * p ^ 3 * (928 * (m : ℝ) * (A : ℝ) ^ 3 * (t : ℝ) ^ 3) := by
    have h1 : cW * p * ((7 / 10 : ℝ) * (m : ℝ) * (t : ℝ)) =
        ((m : ℝ) / (A : ℝ) ^ 2) * ((49 / 100 : ℝ) * cW * D₀) := by
      dsimp [p]; field_simp [hA_pos.ne', ht_pos.ne']; ring
    have h2 : shearerF' D₀ * p ^ 2 * ((10001 / 10000 : ℝ) * (m : ℝ) * (t : ℝ) * (A : ℝ) ^ 2 * (t : ℝ)) =
        ((m : ℝ) / (A : ℝ) ^ 2) * ((49 / 100 : ℝ) * (10001 / 10000 : ℝ) * shearerF' D₀ * D₀ ^ 2) := by
      dsimp [p]; field_simp [hA_pos.ne', ht_pos.ne']; ring
    have h2le : shearerF' D₀ * p ^ 2 * ((10001 / 10000 : ℝ) * (m : ℝ) * (t : ℝ) * (A : ℝ) ^ 2 * (t : ℝ)) ≤
        shearerF' D₀ * p ^ 2 * ((n : ℝ) * (A : ℝ) ^ 2 * (t : ℝ)) :=
      mul_le_mul_of_nonpos_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn_ub (by positivity)) ht_pos.le)
        (mul_nonpos_of_nonpos_of_nonneg (shearerF'_nonpos hD_pos.le) (sq_nonneg p))
    have h3 : cW * p ^ 3 * (928 * (m : ℝ) * (A : ℝ) ^ 3 * (t : ℝ) ^ 3) =
        ((m : ℝ) / (A : ℝ) ^ 2) * ((7 / 10 : ℝ) ^ 3 * 928 * cW * D₀ ^ 3 / (A : ℝ)) := by
      dsimp [p]; field_simp [hA_pos.ne', ht_pos.ne']
    linarith
  have hB_le : (B : ℝ) ≤ ((m : ℝ) / (A : ℝ) ^ 2) * (L / 60) := by
    rw [show ((m : ℝ) / (A : ℝ) ^ 2) * (L / 60) = (m : ℝ) * L / (60 * (A : ℝ) ^ 2) by ring,
      le_div_iff₀ (by positivity)]
    linarith [hm]
  exact hB_le.trans ((mul_le_mul_of_nonneg_left hcomb_sc (by positivity)).trans hRHS_rew)

/-! ### 8. Headline Theorems M0, M1, M2 & `FormalConjectures` Bridges -/

private lemma exists_good_W_for_join {n m t A : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (hA_big : 10 ^ 8 ≤ A) (hm_cube : 16 * A ^ 3 ≤ m) :
    ∃ W ∈ (Finset.univ : Finset (Fin n)).powersetCard (2 * A),
      (monoPairs c W).card ≤ A ∧
      (8 / 10 : ℝ) * (n : ℝ) ≤ ((Vgood c W).card : ℝ) ∧
      ((triFinset (GA c W) (Vgood c W)).card : ℝ) ≤ 928 * (m : ℝ) * (A : ℝ) ^ 3 * (t : ℝ) ^ 3 := by
  classical
  have hm_pos : 0 < m := by
    have hA3 : 1 ≤ A ^ 3 := Nat.one_le_pow 3 A (by omega)
    omega
  have h2A_le_m : 2 * A ≤ m := by
    have hA_sq : 1 ≤ A ^ 2 := Nat.one_le_pow 2 A (by omega)
    calc 2 * A ≤ 16 * A := by omega
      _ = 16 * A * 1 := by ring
      _ ≤ 16 * A * A ^ 2 := Nat.mul_le_mul_left _ hA_sq
      _ = 16 * A ^ 3 := by ring
      _ ≤ m := hm_cube
  have han : 2 * A ≤ n := by
    have hmt : m ≤ m * t := Nat.le_mul_of_pos_right m ht
    omega
  let a' := 2 * A
  let P := (Finset.univ : Finset (Fin n)).powersetCard a'
  have hP_card : P.card = n.choose a' := by simp [P, Finset.card_powersetCard]
  have hna_pos : 0 < n.choose a' := Nat.choose_pos han
  have hsum1 : ∑ W ∈ P, (monoPairs c W).card * 7 < n.choose a' * A := by
    have hmp := sum_card_monoPairs_le c hn (by omega : 4 ≤ a') han hm_pos
    have hpow : a' ^ 4 + 4 * a' ^ 3 = 16 * A ^ 4 + 32 * A ^ 3 := by dsimp [a']; ring
    rw [hpow] at hmp
    have hcmp : 7 * (16 * A ^ 4 + 32 * A ^ 3) < 8 * m * A := by
      have h3 : 32 * A ^ 3 ≤ A ^ 4 := by
        calc 32 * A ^ 3 ≤ A * A ^ 3 := Nat.mul_le_mul_right _ (by omega : 32 ≤ A)
          _ = A ^ 4 := by ring
      calc 7 * (16 * A ^ 4 + 32 * A ^ 3) ≤ 7 * (17 * A ^ 4) := Nat.mul_le_mul_left 7 (by omega)
        _ = 119 * A ^ 4 := by ring
        _ < 128 * A ^ 4 := by have : 0 < A ^ 4 := Nat.pow_pos (by omega); omega
        _ = 8 * (16 * A ^ 3) * A := by ring
        _ ≤ 8 * m * A := Nat.mul_le_mul_right A (Nat.mul_le_mul_left 8 hm_cube)
    rw [← Finset.sum_mul]
    have h1 := Nat.mul_le_mul_left 7 hmp
    have h2 := Nat.mul_lt_mul_of_pos_left hcmp hna_pos
    exact Nat.lt_of_mul_lt_mul_left (a := 8 * m) (by
      calc 8 * m * ((∑ W ∈ P, (monoPairs c W).card) * 7)
          = 7 * (8 * m * ∑ W ∈ P, (monoPairs c W).card) := by ring
        _ ≤ 7 * (n.choose a' * (16 * A ^ 4 + 32 * A ^ 3)) := h1
        _ = n.choose a' * (7 * (16 * A ^ 4 + 32 * A ^ 3)) := by ring
        _ < n.choose a' * (8 * m * A) := h2
        _ = 8 * m * (n.choose a' * A) := by ring)
  have hsum2 : ∑ W ∈ P, (n - (Vgood c W).card) * 20 < n.choose a' * n := by
    have hvg := sum_card_Vgood_ge c hn (by omega : 2 ≤ a') han
    have hsub_sum : ∑ W ∈ P, (n - (Vgood c W).card) ≤ n.choose a' * (a' + a' ^ 2 * t) := by
      have h1 : ∑ W ∈ P, (n - (Vgood c W).card) + ∑ W ∈ P, (Vgood c W).card = n.choose a' * n := by
        rw [← Finset.sum_add_distrib]
        have : ∑ W ∈ P, (n - (Vgood c W).card + (Vgood c W).card) = ∑ _W ∈ P, n :=
          Finset.sum_congr rfl fun W _ => by
            have : (Vgood c W).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
            omega
        rw [this, Finset.sum_const, smul_eq_mul, hP_card]
      have hvg' : n.choose a' * n ≤ ∑ W ∈ P, (Vgood c W).card + n.choose a' * (a' + a' ^ 2 * t) := hvg
      omega
    have hcmp : 20 * (a' + a' ^ 2 * t) < n := by
      have h1 : a' ≤ a' ^ 2 * t := by
        calc a' = a' * 1 := by ring
          _ ≤ a' * (a' * t) := Nat.mul_le_mul_left a' (Nat.mul_pos (by omega) ht)
          _ = a' ^ 2 * t := by ring
      have h2 : 40 * a' ^ 2 < m := by
        dsimp [a']
        calc 40 * (2 * A) ^ 2 = 160 * A ^ 2 := by ring
          _ < 16 * A * A ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega : 160 < 16 * A) (Nat.pow_pos (by omega))
          _ = 16 * A ^ 3 := by ring
          _ ≤ m := hm_cube
      have h2t : a' + a' ^ 2 * t ≤ 2 * a' ^ 2 * t := by
        calc a' + a' ^ 2 * t ≤ a' ^ 2 * t + a' ^ 2 * t := Nat.add_le_add_right h1 _
          _ = 2 * a' ^ 2 * t := by ring
      calc 20 * (a' + a' ^ 2 * t) ≤ 20 * (2 * a' ^ 2 * t) := Nat.mul_le_mul_left 20 h2t
        _ = (40 * a' ^ 2) * t := by ring
        _ < m * t := Nat.mul_lt_mul_of_pos_right h2 ht
        _ < n := by omega
    rw [← Finset.sum_mul, mul_comm _ 20]
    exact (Nat.mul_le_mul_left 20 hsub_sum).trans_lt (by
      rw [show 20 * (n.choose a' * (a' + a' ^ 2 * t)) = n.choose a' * (20 * (a' + a' ^ 2 * t)) by ring]
      exact Nat.mul_lt_mul_of_pos_left hcmp hna_pos)
  have hsum3 : ∑ W ∈ P, (triFinset (GA c W) (Vgood c W)).card ≤
      n.choose a' * (232 * m * A ^ 3 * t ^ 3) := by
    have hm24 : 24 ≤ m := by
      have : 1 ≤ A ^ 3 := Nat.one_le_pow 3 A (by omega)
      omega
    have htr := sum_card_tri_GA_le c hn (by omega : 100 ≤ a') han hm24 ht
    have hpow : 28 * m * a' ^ 3 * t ^ 3 + 2 * a' ^ 6 * t ^ 3 ≤ 232 * m * A ^ 3 * t ^ 3 := by
      dsimp [a']
      have h1 : 128 * A ^ 6 ≤ 8 * m * A ^ 3 := by
        calc 128 * A ^ 6 = 8 * (16 * A ^ 3) * A ^ 3 := by ring
          _ ≤ 8 * m * A ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hm_cube)
      have h2 := Nat.mul_le_mul_right (t ^ 3) h1
      calc 28 * m * (2 * A) ^ 3 * t ^ 3 + 2 * (2 * A) ^ 6 * t ^ 3
          = 224 * m * A ^ 3 * t ^ 3 + 128 * A ^ 6 * t ^ 3 := by ring
        _ ≤ 224 * m * A ^ 3 * t ^ 3 + 8 * m * A ^ 3 * t ^ 3 := Nat.add_le_add_left h2 _
        _ = 232 * m * A ^ 3 * t ^ 3 := by ring
    exact htr.trans (Nat.mul_le_mul_left _ hpow)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have ht_rpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hden3 : (0 : ℝ) < 928 * (m : ℝ) * (A : ℝ) ^ 3 * (t : ℝ) ^ 3 := by positivity
  by_contra hall; push Not at hall
  let wt (W : Finset (Fin n)) : ℝ :=
    ((monoPairs c W).card : ℝ) / (A : ℝ) +
    ((n - (Vgood c W).card : ℕ) : ℝ) / ((2 / 10 : ℝ) * (n : ℝ)) +
    ((triFinset (GA c W) (Vgood c W)).card : ℝ) / (928 * (m : ℝ) * (A : ℝ) ^ 3 * (t : ℝ) ^ 3)
  have hwt_ge : ∀ W ∈ P, (1 : ℝ) ≤ wt W := fun W hW => by
    by_cases h1 : (monoPairs c W).card ≤ A
    · by_cases h2 : (8 / 10 : ℝ) * (n : ℝ) ≤ ((Vgood c W).card : ℝ)
      · have h3 := hall W hW h1 h2
        have hgt : (1 : ℝ) < ((triFinset (GA c W) (Vgood c W)).card : ℝ) /
            (928 * (m : ℝ) * (A : ℝ) ^ 3 * (t : ℝ) ^ 3) := (lt_div_iff₀ hden3).mpr (by linarith)
        dsimp [wt]; linarith [div_nonneg (Nat.cast_nonneg (monoPairs c W).card) hA_pos.le,
          div_nonneg (Nat.cast_nonneg (n - (Vgood c W).card)) (by positivity : (0 : ℝ) ≤ (2 / 10 : ℝ) * (n : ℝ))]
      · push Not at h2
        have hv_le : (Vgood c W).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        have hsub_r : ((n - (Vgood c W).card : ℕ) : ℝ) = (n : ℝ) - ((Vgood c W).card : ℝ) :=
          Nat.cast_sub hv_le
        have hgt : (1 : ℝ) < ((n - (Vgood c W).card : ℕ) : ℝ) / ((2 / 10 : ℝ) * (n : ℝ)) := by
          rw [lt_div_iff₀ (by positivity), hsub_r]; linarith
        dsimp [wt]; linarith [div_nonneg (Nat.cast_nonneg (monoPairs c W).card) hA_pos.le,
          div_nonneg (Nat.cast_nonneg (triFinset (GA c W) (Vgood c W)).card) hden3.le]
    · push Not at h1
      have hgt : (1 : ℝ) < ((monoPairs c W).card : ℝ) / (A : ℝ) := by
        rw [lt_div_iff₀ hA_pos, one_mul]; exact_mod_cast h1
      dsimp [wt]; linarith [div_nonneg (Nat.cast_nonneg (n - (Vgood c W).card)) (by positivity : (0 : ℝ) ≤ (2 / 10 : ℝ) * (n : ℝ)),
        div_nonneg (Nat.cast_nonneg (triFinset (GA c W) (Vgood c W)).card) hden3.le]
  have htot_ge : (n.choose a' : ℝ) ≤ ∑ W ∈ P, wt W := by
    calc (n.choose a' : ℝ) = ∑ _W ∈ P, (1 : ℝ) := by simp [hP_card]
      _ ≤ ∑ W ∈ P, wt W := Finset.sum_le_sum hwt_ge
  have hsd : ∀ (g : Finset (Fin n) → ℝ) (d : ℝ), ∑ W ∈ P, g W / d = (∑ W ∈ P, g W) / d :=
    fun g d => by simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
  have htot_lt : ∑ W ∈ P, wt W < (n.choose a' : ℝ) := by
    dsimp [wt]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsd, hsd, hsd,
      ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum]
    have hs1 : ((∑ W ∈ P, (monoPairs c W).card : ℕ) : ℝ) / (A : ℝ) < (1 / 7 : ℝ) * (n.choose a' : ℝ) := by
      rw [div_lt_iff₀ hA_pos]
      have hnat : ((∑ W ∈ P, (monoPairs c W).card) * 7 : ℕ) < n.choose a' * A := by
        rwa [Finset.sum_mul]
      have hr : ((∑ W ∈ P, (monoPairs c W).card : ℕ) : ℝ) * 7 < (n.choose a' : ℝ) * (A : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hs2 : ((∑ W ∈ P, (n - (Vgood c W).card) : ℕ) : ℝ) / ((2 / 10 : ℝ) * (n : ℝ)) <
        (1 / 4 : ℝ) * (n.choose a' : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      have hnat : ((∑ W ∈ P, (n - (Vgood c W).card)) * 20 : ℕ) < n.choose a' * n := by
        rwa [Finset.sum_mul]
      have hr : ((∑ W ∈ P, (n - (Vgood c W).card) : ℕ) : ℝ) * 20 < (n.choose a' : ℝ) * (n : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hs3 : ((∑ W ∈ P, (triFinset (GA c W) (Vgood c W)).card : ℕ) : ℝ) /
        (928 * (m : ℝ) * (A : ℝ) ^ 3 * (t : ℝ) ^ 3) ≤ (1 / 4 : ℝ) * (n.choose a' : ℝ) := by
      rw [div_le_iff₀ hden3]
      have hr : ((∑ W ∈ P, (triFinset (GA c W) (Vgood c W)).card : ℕ) : ℝ) ≤
          (n.choose a' : ℝ) * (232 * (m : ℝ) * (A : ℝ) ^ 3 * (t : ℝ) ^ 3) := by exact_mod_cast hsum3
      have heq : (1 / 4 : ℝ) * (n.choose a' : ℝ) * (928 * (m : ℝ) * (A : ℝ) ^ 3 * (t : ℝ) ^ 3) =
          (n.choose a' : ℝ) * (232 * (m : ℝ) * (A : ℝ) ^ 3 * (t : ℝ) ^ 3) := by ring
      linarith
    have hpos_ch : (0 : ℝ) < (n.choose a' : ℝ) := by exact_mod_cast hna_pos
    linarith
  linarith

private lemma assemble_rainbow_join_of_indep {n m t A B : ℕ}
    (c : BalancedColoring n m t) (S Bset : Finset (Fin n))
    (hSc : S.card = A) (hBcard : Bset.card = B) (hdisj_SB : Disjoint S Bset)
    (hS_rain : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x ≠ y → z ≠ w →
      c.color x y = c.color z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z))
    (hB_good : ∀ v ∈ Bset, ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ → c.color v u₁ ≠ c.color v u₂)
    (hB_avU0 : ∀ v ∈ Bset, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, y ≠ z → c.color v x ≠ c.color y z)
    (hB_ind : ∀ x ∈ Bset, ∀ y ∈ Bset, ¬ (GA c S).Adj x y) :
    HasRainbow c (graphJoinCliqueIndep A B) := by
  let eS : Fin A ≃ S := Fintype.equivOfCardEq (by simp [hSc])
  let eB : Fin B ≃ Bset := Fintype.equivOfCardEq (by simp [hBcard])
  let φ : Fin (A + B) → Fin n := fun i =>
    if hi : i.val < A then (eS ⟨i.val, hi⟩).1
    else (eB ⟨i.val - A, by have := i.isLt; omega⟩).1
  have hφ_inj : Function.Injective φ := by
    intro i j heq
    by_cases hi : i.val < A <;> by_cases hj : j.val < A
    · dsimp [φ] at heq; rw [dif_pos hi, dif_pos hj] at heq
      exact Fin.ext (by simpa using congrArg Fin.val (eS.injective (Subtype.ext heq)))
    · exfalso; dsimp [φ] at heq; rw [dif_pos hi, dif_neg hj] at heq
      exact Finset.disjoint_left.mp hdisj_SB (eS ⟨i.val, hi⟩).2 (heq ▸ (eB _).2)
    · exfalso; dsimp [φ] at heq; rw [dif_neg hi, dif_pos hj] at heq
      exact Finset.disjoint_left.mp hdisj_SB (eS ⟨j.val, hj⟩).2 (heq.symm ▸ (eB _).2)
    · dsimp [φ] at heq; rw [dif_neg hi, dif_neg hj] at heq
      have := congrArg Fin.val (eB.injective (Subtype.ext heq)); dsimp at this
      exact Fin.ext (by omega)
  refine ⟨⟨φ, hφ_inj⟩, ?_⟩
  intro u₁ v₁ u₂ v₂ h1 h2 hcol
  change c.color (φ u₁) (φ v₁) = c.color (φ u₂) (φ v₂) at hcol
  have hmemS : ∀ u : Fin (A + B), u.val < A → φ u ∈ S := fun u hu => by
    dsimp [φ]; rw [dif_pos hu]; exact (eS _).2
  have hmemB : ∀ u : Fin (A + B), ¬ u.val < A → φ u ∈ Bset := fun u hu => by
    dsimp [φ]; rw [dif_neg hu]; exact (eB _).2
  by_cases hu1 : u₁.val < A <;> by_cases hv1 : v₁.val < A <;>
    by_cases hu2 : u₂.val < A <;> by_cases hv2 : v₂.val < A
  · rcases hS_rain _ (hmemS u₁ hu1) _ (hmemS v₁ hv1) _ (hmemS u₂ hu2) _ (hmemS v₂ hv2)
      (hφ_inj.ne h1.1) (hφ_inj.ne h2.1) hcol with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨hφ_inj ha, hφ_inj hb⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨hφ_inj ha, hφ_inj hb⟩)
  · exfalso; exact hB_avU0 _ (hmemB v₂ hv2) _ (hmemS u₂ hu2) _ (hmemS u₁ hu1) _ (hmemS v₁ hv1) (hφ_inj.ne h1.1)
      (by rw [c.symm]; exact hcol.symm)
  · exfalso; exact hB_avU0 _ (hmemB u₂ hu2) _ (hmemS v₂ hv2) _ (hmemS u₁ hu1) _ (hmemS v₁ hv1) (hφ_inj.ne h1.1) hcol.symm
  · exact absurd h2.2 (by simp [hu2, hv2])
  · exfalso; exact hB_avU0 _ (hmemB v₁ hv1) _ (hmemS u₁ hu1) _ (hmemS u₂ hu2) _ (hmemS v₂ hv2) (hφ_inj.ne h2.1)
      (by rw [c.symm]; exact hcol)
  · have hx_eq : φ v₁ = φ v₂ := by
      by_contra hne; exact hB_ind _ (hmemB v₁ hv1) _ (hmemB v₂ hv2)
        ⟨hne, _, hmemS u₁ hu1, _, hmemS u₂ hu2, by rw [c.symm (φ v₁), c.symm (φ v₂)]; exact hcol⟩
    have hy_eq : φ u₁ = φ u₂ := by
      by_contra hne; exact hB_good _ (hmemB v₁ hv1) _ (hmemS u₁ hu1) _ (hmemS u₂ hu2) hne (by
        rw [c.symm (φ v₁) (φ u₁), c.symm (φ v₁) (φ u₂), hx_eq]; rw [hx_eq] at hcol; exact hcol)
    exact Sym2.eq_iff.mpr (Or.inl ⟨hφ_inj hy_eq, hφ_inj hx_eq⟩)
  · have hx_eq : φ v₁ = φ u₂ := by
      by_contra hne; exact hB_ind _ (hmemB v₁ hv1) _ (hmemB u₂ hu2)
        ⟨hne, _, hmemS u₁ hu1, _, hmemS v₂ hv2, by rw [c.symm (φ v₁)]; exact hcol⟩
    have hy_eq : φ u₁ = φ v₂ := by
      by_contra hne; exact hB_good _ (hmemB v₁ hv1) _ (hmemS u₁ hu1) _ (hmemS v₂ hv2) hne (by
        rw [c.symm (φ v₁) (φ u₁), c.symm (φ v₁) (φ v₂), hx_eq, c.symm (φ v₂) (φ u₂)]
        rw [hx_eq] at hcol; exact hcol)
    exact Sym2.eq_iff.mpr (Or.inr ⟨hφ_inj hy_eq, hφ_inj hx_eq⟩)
  · exact absurd h2.2 (by simp [hu2, hv2])
  · exfalso; exact hB_avU0 _ (hmemB u₁ hu1) _ (hmemS v₁ hv1) _ (hmemS u₂ hu2) _ (hmemS v₂ hv2) (hφ_inj.ne h2.1) hcol
  · have hx_eq : φ u₁ = φ v₂ := by
      by_contra hne; exact hB_ind _ (hmemB u₁ hu1) _ (hmemB v₂ hv2)
        ⟨hne, _, hmemS v₁ hv1, _, hmemS u₂ hu2, by rw [c.symm (φ v₂)]; exact hcol⟩
    have hy_eq : φ v₁ = φ u₂ := by
      by_contra hne; exact hB_good _ (hmemB u₁ hu1) _ (hmemS v₁ hv1) _ (hmemS u₂ hu2) hne (by
        rw [hx_eq, c.symm (φ v₂) (φ u₂)]; rw [hx_eq] at hcol; exact hcol)
    exact Sym2.eq_iff.mpr (Or.inr ⟨hφ_inj hx_eq, hφ_inj hy_eq⟩)
  · have hx_eq : φ u₁ = φ u₂ := by
      by_contra hne; exact hB_ind _ (hmemB u₁ hu1) _ (hmemB u₂ hu2)
        ⟨hne, _, hmemS v₁ hv1, _, hmemS v₂ hv2, hcol⟩
    have hy_eq : φ v₁ = φ v₂ := by
      by_contra hne; exact hB_good _ (hmemB u₁ hu1) _ (hmemS v₁ hv1) _ (hmemS v₂ hv2) hne (by
        rw [← hx_eq] at hcol; exact hcol)
    exact Sym2.eq_iff.mpr (Or.inl ⟨hφ_inj hx_eq, hφ_inj hy_eq⟩)
  · exact absurd h2.2 (by simp [hu2, hv2])
  · exact absurd h1.2 (by simp [hu1, hv1])
  · exact absurd h1.2 (by simp [hu1, hv1])
  · exact absurd h1.2 (by simp [hu1, hv1])
  · exact absurd h1.2 (by simp [hu1, hv1])

/-- **Theorem M0 — Join `K_A + K̄_B` Upper Bound (`∀ t ≥ 1`, ZERO `VW`, ZERO citations):**
For ALL `A ≥ 2`, `B ≥ 1`, `t ≥ 1`, if `16 * A³ ≤ m` AND `60 * A² * B ≤ m * ln(A + 2)`,
then `HasRainbow c (graphJoinCliqueIndep A B)`! -/
theorem hasRainbow_joinCliqueIndep_of_cube_and_log {n m t A B : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (hA : 2 ≤ A) (hB : 1 ≤ B) (hBA : A ≤ B)
    (hm_cube : 16 * A ^ 3 ≤ m)
    (hm_log : 60 * (A : ℝ) ^ 2 * (B : ℝ) ≤ (m : ℝ) * Real.log ((A + 2 : ℕ) : ℝ)) :
    HasRainbow c (graphJoinCliqueIndep A B) := by
  by_cases hA_big : 10 ^ 8 ≤ A
  · rcases exists_good_W_for_join c hn ht hA_big hm_cube with ⟨W, hWP, hW_mp, hW_vg, hW_tr⟩
    have hWc : W.card = 2 * A := (mem_powersetCard.mp hWP).2
    rcases exists_rainbow_clique_subset c W hWc hW_mp with ⟨S, hSW, hSc, hS_rain⟩
    let V_valid : Finset (Fin n) := (Vgood c W).filter (fun v =>
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, y ≠ z → c.color v x ≠ c.color y z)
    have hVval_ge : (7 / 10 : ℝ) * (m : ℝ) * (t : ℝ) ≤ (V_valid.card : ℝ) := by
      let U0_bad := S.biUnion fun x => S.biUnion fun y => (S.erase y).biUnion fun z =>
        c.colorNeighbors x (c.color y z)
      have hbad_le : U0_bad.card ≤ A ^ 3 * t := by
        calc U0_bad.card
            ≤ ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S.erase y, (c.colorNeighbors x (c.color y z)).card :=
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
                  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
          _ ≤ ∑ _x ∈ S, ∑ _y ∈ S, ∑ _z ∈ S, t := Finset.sum_le_sum fun _ _ =>
                Finset.sum_le_sum fun _ _ =>
                  (Finset.sum_le_sum fun _ _ => by rw [c.card_colorNeighbors]).trans
                    (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
          _ = A ^ 3 * t := by simp [hSc]; ring
      have hsub_vv : Vgood c W \ U0_bad ⊆ V_valid := fun v hv => by
        rcases mem_sdiff.mp hv with ⟨hvg, hno⟩
        refine mem_filter.mpr ⟨hvg, fun x hx y hy z hz hyz hcol => hno ?_⟩
        have hvx : v ≠ x := fun e => (mem_sdiff.mp (mem_filter.mp hvg).1).2 (hSW (e ▸ hx))
        exact mem_biUnion.mpr ⟨x, hx, mem_biUnion.mpr ⟨y, hy,
          mem_biUnion.mpr ⟨z, mem_erase.mpr ⟨hyz.symm, hz⟩,
            c.mem_colorNeighbors.mpr ⟨hvx, by rw [c.symm]; exact hcol⟩⟩⟩⟩
      have hvv_nat : (Vgood c W).card ≤ V_valid.card + A ^ 3 * t := by
        have h1 := Finset.card_sdiff_add_card_inter (Vgood c W) U0_bad
        have h2 : (Vgood c W ∩ U0_bad).card ≤ A ^ 3 * t :=
          (Finset.card_le_card Finset.inter_subset_right).trans hbad_le
        have h3 := Finset.card_le_card hsub_vv
        omega
      have hvv_r : ((Vgood c W).card : ℝ) ≤ (V_valid.card : ℝ) + (A : ℝ) ^ 3 * (t : ℝ) := by
        exact_mod_cast hvv_nat
      have hm_r : (16 : ℝ) * (A : ℝ) ^ 3 ≤ (m : ℝ) := by exact_mod_cast hm_cube
      have hn_r : (m : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
        have : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
        linarith
      have hAt : (A : ℝ) ^ 3 * (t : ℝ) ≤ (1 / 16 : ℝ) * ((m : ℝ) * (t : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hm_r (Nat.cast_nonneg (α := ℝ) t)
        linarith
      linarith
    have hE_le : ((edgePairs (GA c S) V_valid).card : ℝ) ≤ (n : ℝ) * (A : ℝ) ^ 2 * (t : ℝ) := by
      have hdeg_le : ∀ v ∈ V_valid, (nbrIn (GA c S) V_valid v).card ≤ A ^ 2 * t := fun v _ => by
        have hsub : nbrIn (GA c S) V_valid v ⊆ S.biUnion fun x => S.biUnion fun y =>
            c.colorNeighbors y (c.color v x) := fun w hw => by
          rcases (mem_filter.mp hw).2.2 with ⟨x, hx, y, hy, hc⟩
          have hwy : w ≠ y := fun e => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hw).1).1).1).2
            (hSW (e ▸ hy))
          exact mem_biUnion.mpr ⟨x, hx, mem_biUnion.mpr ⟨y, hy,
            c.mem_colorNeighbors.mpr ⟨hwy, by rw [c.symm]; exact hc.symm⟩⟩⟩
        calc (nbrIn (GA c S) V_valid v).card
            ≤ ∑ x ∈ S, ∑ y ∈ S, (c.colorNeighbors y (c.color v x)).card :=
                (Finset.card_le_card hsub).trans
                  (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
          _ = A ^ 2 * t := by simp [c.card_colorNeighbors, hSc]; ring
      have hnat : (edgePairs (GA c S) V_valid).card ≤ n * A ^ 2 * t := by
        rw [card_edgePairs_eq_sum_deg]
        calc ∑ v ∈ V_valid, (nbrIn (GA c S) V_valid v).card
            ≤ ∑ _v ∈ V_valid, A ^ 2 * t := Finset.sum_le_sum hdeg_le
          _ = V_valid.card * (A ^ 2 * t) := by simp
          _ ≤ n * (A ^ 2 * t) := Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
          _ = n * A ^ 2 * t := by ring
      exact_mod_cast hnat
    have hT_le : ((triFinset (GA c S) V_valid).card : ℝ) ≤ 928 * (m : ℝ) * (A : ℝ) ^ 3 * (t : ℝ) ^ 3 := by
      have hsub : triFinset (GA c S) V_valid ⊆ triFinset (GA c W) (Vgood c W) := fun ⟨x, y, z⟩ hq => by
        rcases mem_filter.mp hq with ⟨hprod, h1, h2, h3⟩
        rcases mem_product.mp hprod with ⟨hx, hyz⟩
        rcases mem_product.mp hyz with ⟨hy, hz⟩
        have hlift : ∀ a b, (GA c S).Adj a b → (GA c W).Adj a b := fun a b ⟨hne, u, hu, w, hw, hc⟩ =>
          ⟨hne, u, hSW hu, w, hSW hw, hc⟩
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hx).1,
          mem_product.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hz).1⟩⟩,
          hlift _ _ h1, hlift _ _ h2, hlift _ _ h3⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hW_tr
    let D₀ : ℝ := (Nat.sqrt (Nat.sqrt A) : ℝ)
    let p : ℝ := (7 / 10 : ℝ) * D₀ / ((A : ℝ) ^ 2 * (t : ℝ))
    have hD_nat : 100 ≤ Nat.sqrt (Nat.sqrt A) :=
      (Nat.le_sqrt).mpr ((Nat.le_sqrt).mpr (by omega))
    have hD_ge1 : (1 : ℝ) ≤ D₀ := by dsimp [D₀]; exact_mod_cast (by omega : 1 ≤ Nat.sqrt (Nat.sqrt A))
    have hD_pos : 0 < D₀ := by linarith
    have hD4_le : D₀ ^ 4 ≤ (A : ℝ) := by
      have h1 := Nat.sqrt_le (Nat.sqrt A); have h2 := Nat.sqrt_le A
      have hn4 : (Nat.sqrt (Nat.sqrt A)) ^ 4 ≤ A := by
        calc _ = (Nat.sqrt (Nat.sqrt A) * Nat.sqrt (Nat.sqrt A)) *
              (Nat.sqrt (Nat.sqrt A) * Nat.sqrt (Nat.sqrt A)) := by ring
          _ ≤ Nat.sqrt A * Nat.sqrt A := Nat.mul_le_mul h1 h1
          _ ≤ A := h2
      dsimp [D₀]; exact_mod_cast hn4
    have hD_le_A : D₀ ≤ (A : ℝ) := by
      have h1 : D₀ ≤ D₀ ^ 4 := by
        calc D₀ = D₀ * 1 := by ring
          _ ≤ D₀ * D₀ ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hD_ge1) hD_pos.le
          _ = D₀ ^ 4 := by ring
      exact h1.trans hD4_le
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      dsimp [p]; rw [div_le_one (by positivity)]
      have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := hD_ge1.trans hD_le_A
      calc (7 / 10 : ℝ) * D₀ ≤ D₀ := by linarith
        _ ≤ (A : ℝ) := hD_le_A
        _ ≤ (A : ℝ) ^ 2 := by nlinarith
        _ ≤ (A : ℝ) ^ 2 * (t : ℝ) := le_mul_of_one_le_right (by positivity) ht_r
    rcases shearer_subsample_indepSet_lb (GA c S) V_valid D₀ p hD_pos.le hp0 hp1 with
      ⟨I, hIsub, hIind, hIlb⟩
    let cW : ℝ := shearerF D₀ - D₀ * shearerF' D₀
    have hcW_nn : 0 ≤ cW := by
      have hf := shearerF_nonneg hD_pos.le
      have hfp := shearerF'_nonpos hD_pos.le
      have : 0 ≤ -(D₀ * shearerF' D₀) := by nlinarith
      dsimp [cW]; linarith
    have hscore_lb : (B : ℝ) ≤
        cW * p * ((7 / 10 : ℝ) * (m : ℝ) * (t : ℝ)) +
        shearerF' D₀ * p ^ 2 * ((n : ℝ) * (A : ℝ) ^ 2 * (t : ℝ)) -
        cW * p ^ 3 * (928 * (m : ℝ) * (A : ℝ) ^ 3 * (t : ℝ) ^ 3) :=
      mp_shearer_target_ge_B hn ht hA_big hB hm_log
    have h1 := mul_le_mul_of_nonneg_left hVval_ge (mul_nonneg hcW_nn hp0)
    have h2 := mul_le_mul_of_nonpos_left hE_le (mul_nonpos_of_nonpos_of_nonneg (shearerF'_nonpos hD_pos.le) (sq_nonneg p))
    have h3 := mul_le_mul_of_nonneg_left hT_le (mul_nonneg hcW_nn (pow_nonneg hp0 3))
    have hB_le_Ir : (B : ℝ) ≤ (I.card : ℝ) := by
      have hIlb' : cW * p * (V_valid.card : ℝ) +
          shearerF' D₀ * p ^ 2 * ((edgePairs (GA c S) V_valid).card : ℝ) -
          cW * p ^ 3 * ((triFinset (GA c S) V_valid).card : ℝ) ≤ (I.card : ℝ) := hIlb
      linarith
    have hB_le_I : B ≤ I.card := by exact_mod_cast hB_le_Ir
    rcases Finset.exists_subset_card_eq hB_le_I with ⟨Bset, hBsub, hBcard⟩
    have hdisj_SB : Disjoint S Bset := by
      rw [Finset.disjoint_left]; intro x hxS hxB
      exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp (hIsub (hBsub hxB))).1).1).2 (hSW hxS)
    exact assemble_rainbow_join_of_indep c S Bset hSc hBcard hdisj_SB hS_rain
      (fun v hv u₁ hu1 u₂ hu2 hne => (mem_filter.mp (mem_filter.mp (hIsub (hBsub hv))).1).2 u₁ (hSW hu1) u₂ (hSW hu2) hne)
      (fun v hv => (mem_filter.mp (hIsub (hBsub hv))).2)
      (fun x hx y hy => hIind x (hBsub hx) y (hBsub hy))
  · have hln : Real.log ((A + 2 : ℕ) : ℝ) < 19 :=
      (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : A + 2 ≤ 10 ^ 8 + 2))).trans_lt
        log_100000002_lt_19
    have hm_3 : 3 * A ^ 2 * B ≤ m := by
      have hr : 3 * (A : ℝ) ^ 2 * (B : ℝ) ≤ (m : ℝ) := by
        have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        have : (m : ℝ) * Real.log ((A + 2 : ℕ) : ℝ) ≤ (m : ℝ) * 19 :=
          mul_le_mul_of_nonneg_left hln.le hm_nn
        linarith
      exact_mod_cast hr
    have he_ub : 2 * (graphJoinCliqueIndep A B).edgeFinset.card ≤ 3 * A * B := by
      have h1 := card_edges_graphJoinCliqueIndep_le A B
      have hdiv := Nat.mul_div_cancel' (Nat.even_mul_pred_self A).two_dvd
      have h2 : A * (A - 1) ≤ A * B := Nat.mul_le_mul_left A (by omega)
      calc 2 * (graphJoinCliqueIndep A B).edgeFinset.card
          ≤ 2 * (A * (A - 1) / 2 + A * B) := Nat.mul_le_mul_left 2 h1
        _ = A * (A - 1) + 2 * A * B := by rw [mul_add, hdiv]; ring
        _ ≤ A * B + 2 * A * B := Nat.add_le_add_right h2 _
        _ = 3 * A * B := by ring
    have hke : A + B ≤ (graphJoinCliqueIndep A B).edgeFinset.card := by
      have h2e : 2 * (graphJoinCliqueIndep A B).edgeFinset.card = A * (A - 1) + 2 * A * B := by
        rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin (A + B) => u.val < A)]
        have hdi : ∀ u : Fin (A + B), u.val < A → (graphJoinCliqueIndep A B).degree u = A + B - 1 := fun u hu => by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, show (graphJoinCliqueIndep A B).neighborFinset u = Finset.univ.erase u by
            ext v; rw [SimpleGraph.mem_neighborFinset, mem_erase]; simp only [mem_univ, and_true, graphJoinCliqueIndep]
            exact ⟨fun ⟨hne, _⟩ => hne.symm, fun hne => ⟨hne.symm, Or.inl hu⟩⟩,
            Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]
        have hci : (Finset.univ.filter (fun u : Fin (A + B) => u.val < A)).card = A :=
          (Finset.card_bij (s := Finset.univ.filter (fun u : Fin (A + B) => u.val < A))
            (t := (Finset.univ : Finset (Fin A)))
            (fun v hv => ⟨v.val, (mem_filter.mp hv).2⟩)
            (fun _ _ => mem_univ _)
            (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun y _ => ⟨⟨y.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, y.isLt⟩, rfl⟩)).trans (by simp)
        have hdo : ∀ u : Fin (A + B), ¬ u.val < A → (graphJoinCliqueIndep A B).degree u = A := fun u hu => by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, show (graphJoinCliqueIndep A B).neighborFinset u =
            Finset.univ.filter (fun v : Fin (A + B) => v.val < A) by
              ext v; rw [SimpleGraph.mem_neighborFinset, mem_filter]; simp only [mem_univ, true_and, graphJoinCliqueIndep]
              exact ⟨fun ⟨_, hor⟩ => hor.resolve_left hu, fun hv => ⟨fun e => hu (e ▸ hv), Or.inr hv⟩⟩, hci]
        have hco : (Finset.univ.filter (fun u : Fin (A + B) => ¬ u.val < A)).card = B := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (A + B)))) (p := fun u => u.val < A)
          rw [Finset.card_univ, Fintype.card_fin, hci] at this; omega
        rw [Finset.sum_congr rfl fun u hu => hdi u (mem_filter.mp hu).2,
          Finset.sum_congr rfl fun u hu => hdo u (mem_filter.mp hu).2,
          Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hci, hco]
        cases A with
        | zero => omega
        | succ a =>
          have h1 : a + 1 + B - 1 = a + B := by omega
          have h2 : a + 1 - 1 = a := by omega
          rw [h1, h2]; ring
      have hAB_ge : 2 * (A + B) ≤ 2 * A * B := by
        calc 2 * (A + B) ≤ 2 * (2 * B) := by omega
          _ = 2 * 2 * B := by ring
          _ ≤ 2 * A * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 hA)
      have hnonneg : 0 ≤ A * (A - 1) := Nat.zero_le _
      omega
    have hm178 : 178 * A * (graphJoinCliqueIndep A B).edgeFinset.card ≤ 100 * m := by
      have h1 : 178 * A * (2 * (graphJoinCliqueIndep A B).edgeFinset.card) ≤ 178 * A * (3 * A * B) :=
        Nat.mul_le_mul_left _ he_ub
      have h2 : 178 * A * (3 * A * B) = 534 * A ^ 2 * B := by ring
      have h3 : 600 * A ^ 2 * B ≤ 200 * m := by
        calc 600 * A ^ 2 * B = 200 * (3 * A ^ 2 * B) := by ring
          _ ≤ 200 * m := Nat.mul_le_mul_left 200 hm_3
      have h4 : 2 * (178 * A * (graphJoinCliqueIndep A B).edgeFinset.card) ≤ 2 * (100 * m) := by
        have h534 : 534 * A ^ 2 * B ≤ 600 * A ^ 2 * B :=
          Nat.mul_le_mul_right B (Nat.mul_le_mul_right (A ^ 2) (by decide : 534 ≤ 600))
        calc 2 * (178 * A * (graphJoinCliqueIndep A B).edgeFinset.card)
            = 178 * A * (2 * (graphJoinCliqueIndep A B).edgeFinset.card) := by ring
          _ ≤ 178 * A * (3 * A * B) := h1
          _ = 534 * A ^ 2 * B := h2
          _ ≤ 600 * A ^ 2 * B := h534
          _ ≤ 200 * m := h3
          _ = 2 * (100 * m) := by ring
      exact Nat.le_of_mul_le_mul_left h4 (by decide : 0 < 2)
    exact ConsumptionSubtractedAbel.hasRainbow_consumption_general_178 c hn ht (graphJoinCliqueIndep A B)
      hke hA (fun i => backDeg_graphJoinCliqueIndep_le A B i) hm178

/-- **Theorem M1 — Full `O(d * e / ln(d + 2))` Law for Complete Multipartite Graphs (`∀ t ≥ 1`):**
Holds whenever `B ≤ A` OR `A * ln(A + 2) ≤ 3 * B`! -/
theorem hasRainbow_multipartite_full_log {n m t r : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (a : Fin r → ℕ) (i_max : Fin r) (hmax : ∀ i : Fin r, a i ≤ a i_max)
    (hA : 2 ≤ (∑ i, a i) - a i_max)
    (hregime : a i_max ≤ (∑ i, a i) - a i_max ∨
      (((∑ i, a i) - a i_max : ℕ) : ℝ) * Real.log ((((∑ i, a i) - a i_max) + 2 : ℕ) : ℝ) ≤ 3 * (a i_max : ℝ))
    (hm : 3200000 * (((∑ i, a i) - a i_max : ℕ) : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ) ≤
      (m : ℝ) * Real.log ((((∑ i, a i) - a i_max) + 2 : ℕ) : ℝ)) :
    HasRainbow c (graphMultipartite a) := by
  let B := a i_max
  let A := (∑ i, a i) - B
  have hB_le_sum : B ≤ ∑ i, a i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i_max)
  have hAB : A + B = ∑ i, a i := by omega
  have he_lb := multipartite_edges_lb a i_max hmax
  have he_r : (A : ℝ) * ((A : ℝ) + (B : ℝ)) ≤ 2 * ((graphMultipartite a).edgeFinset.card : ℝ) := by
    exact_mod_cast he_lb
  by_cases hBA : B ≤ A
  · -- Regime 1 (`B ≤ A`): embed `K_{2A}` via `CliqueMatchingLaw.hasRainbow_clique_cube_div_log`!
    have hm_cl : 200000 * ((2 * A : ℕ) : ℝ) ^ 3 ≤ (m : ℝ) * Real.log ((2 * A + 2 : ℕ) : ℝ) := by
      have hlog_mono : Real.log ((A + 2 : ℕ) : ℝ) ≤ Real.log ((2 * A + 2 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : A + 2 ≤ 2 * A + 2))
      have hA3 : (A : ℝ) ^ 3 ≤ 2 * (A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ) := by
        have h1 : (A : ℝ) ^ 2 ≤ (A : ℝ) * ((A : ℝ) + (B : ℝ)) := by nlinarith [Nat.cast_nonneg (α := ℝ) B, Nat.cast_nonneg (α := ℝ) A]
        have h2 : (A : ℝ) ^ 2 ≤ 2 * ((graphMultipartite a).edgeFinset.card : ℝ) := h1.trans he_r
        have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) A)
        linarith
      have hpow_eq : ((2 * A : ℕ) : ℝ) ^ 3 = 8 * (A : ℝ) ^ 3 := by push_cast; ring
      rw [hpow_eq]
      calc 200000 * (8 * (A : ℝ) ^ 3) = 1600000 * (A : ℝ) ^ 3 := by ring
        _ ≤ 1600000 * (2 * (A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hA3 (by norm_num)
        _ = 3200000 * (A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ) := by ring
        _ ≤ (m : ℝ) * Real.log ((A + 2 : ℕ) : ℝ) := hm
        _ ≤ (m : ℝ) * Real.log ((2 * A + 2 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hlog_mono (Nat.cast_nonneg m)
    rcases CliqueMatchingLaw.hasRainbow_clique_cube_div_log c hn ht (by omega : 2 ≤ 2 * A) hm_cl with
      ⟨⟨φ, hφ_inj⟩, hφ_rain⟩
    refine hasRainbow_multipartite_of_join c a i_max ?_
    let incl : Fin (A + B) → Fin (2 * A) := fun u => ⟨u.val, by omega⟩
    have hincl_inj : Function.Injective incl := fun _ _ h => Fin.ext (by simpa [incl] using congrArg Fin.val h)
    refine ⟨⟨fun u => φ (incl u), hφ_inj.comp hincl_inj⟩, ?_⟩
    intro u₁ v₁ u₂ v₂ h1 h2 hcol
    have hs := hφ_rain (hincl_inj.ne h1.1) (hincl_inj.ne h2.1) hcol
    rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨hincl_inj ha, hincl_inj hb⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨hincl_inj ha, hincl_inj hb⟩)
  · -- Regime 2 (`A < B` and `A ln(A+2) ≤ 3 B`): Theorem M0 applies directly!
    push Not at hBA
    have hlog_AB : (A : ℝ) * (B : ℝ) ≤ ((graphMultipartite a).edgeFinset.card : ℝ) := by
      have hdb : ∀ u : Fin (∑ i, a i), partOf a u = i_max →
          A ≤ (graphMultipartite a).degree u := fun u hu => by
        have hnb : (graphMultipartite a).neighborFinset u =
            Finset.univ.filter (fun v => partOf a v ≠ i_max) := by
          ext v; rw [SimpleGraph.mem_neighborFinset, mem_filter]
          simp only [mem_univ, true_and, graphMultipartite, hu, ne_comm]
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb]
        have hsp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (∑ i, a i))))
          (p := fun v => partOf a v = i_max)
        rw [Finset.card_univ, Fintype.card_fin, card_partOf_eq a i_max] at hsp
        have heq : Finset.univ.filter (fun v => ¬ partOf a v = i_max) =
            Finset.univ.filter (fun v => partOf a v ≠ i_max) := by ext v; simp
        rw [heq] at hsp; omega
      have hda : ∀ u : Fin (∑ i, a i), partOf a u ≠ i_max → B ≤ (graphMultipartite a).degree u := fun u hu => by
        have hsub : Finset.univ.filter (fun v => partOf a v = i_max) ⊆ (graphMultipartite a).neighborFinset u := fun v hv => by
          rw [SimpleGraph.mem_neighborFinset]; exact fun h => hu (h.trans (mem_filter.mp hv).2)
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact (card_partOf_eq a i_max).ge.trans (Finset.card_le_card hsub)
      have hsum_deg := SimpleGraph.sum_degrees_eq_twice_card_edges (graphMultipartite a)
      have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => partOf a u = i_max)
        (fun u => (graphMultipartite a).degree u)).symm
      have hcB : (Finset.univ.filter (fun u : Fin (∑ i, a i) => partOf a u = i_max)).card = B := card_partOf_eq a i_max
      have hcA : (Finset.univ.filter (fun u : Fin (∑ i, a i) => ¬ partOf a u = i_max)).card = A := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (∑ i, a i))))
          (p := fun v => partOf a v = i_max)
        rw [Finset.card_univ, Fintype.card_fin, hcB] at this; omega
      have hs1 : B * A ≤ ∑ u ∈ Finset.univ.filter (fun u => partOf a u = i_max), (graphMultipartite a).degree u := by
        rw [← smul_eq_mul, ← hcB, ← Finset.sum_const]
        exact Finset.sum_le_sum fun u hu => hdb u (mem_filter.mp hu).2
      have hs2 : A * B ≤ ∑ u ∈ Finset.univ.filter (fun u => ¬ partOf a u = i_max), (graphMultipartite a).degree u := by
        rw [← smul_eq_mul, ← hcA, ← Finset.sum_const]
        exact Finset.sum_le_sum fun u hu => hda u (mem_filter.mp hu).2
      have hnat : A * B ≤ (graphMultipartite a).edgeFinset.card := by
        have hsum_eq : ∑ u : Fin (∑ i, a i), (graphMultipartite a).degree u = 2 * (graphMultipartite a).edgeFinset.card := hsum_deg
        rw [hsp] at hsum_eq
        linarith
      exact_mod_cast hnat
    have hAB_ln : 60 * (A : ℝ) ^ 2 * (B : ℝ) ≤ (m : ℝ) * Real.log ((A + 2 : ℕ) : ℝ) := by
      have h1 : (A : ℝ) ^ 2 * (B : ℝ) ≤ (A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ) := by
        calc (A : ℝ) ^ 2 * (B : ℝ) = (A : ℝ) * ((A : ℝ) * (B : ℝ)) := by ring
          _ ≤ (A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ) :=
              mul_le_mul_of_nonneg_left hlog_AB (Nat.cast_nonneg A)
      have hm' : 3200000 * (A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ) ≤
          (m : ℝ) * Real.log ((A + 2 : ℕ) : ℝ) := hm
      have hnn : 0 ≤ (A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ) := by positivity
      linarith [h1, hm', hnn]
    have hm_cube : 16 * A ^ 3 ≤ m := by
      have hln_pos : (0 : ℝ) < Real.log ((A + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A + 2))
      have hBbig : (A : ℝ) * Real.log ((A + 2 : ℕ) : ℝ) ≤ 3 * (B : ℝ) :=
        hregime.resolve_left (by omega)
      have hr : 16 * (A : ℝ) ^ 3 ≤ (m : ℝ) := by nlinarith
      exact_mod_cast hr
    exact hasRainbow_multipartite_of_join c a i_max
      (hasRainbow_joinCliqueIndep_of_cube_and_log c hn ht hA (by omega) hBA.le hm_cube hAB_ln)

/-- **Theorem M2 — UNCONDITIONAL All-Complete-Multipartite Law (`∀ r ≥ 2, ∀ a, ∀ t ≥ 1`):**
**Zero middle-band gap, zero exceptions, zero `t₀`, zero external citations!**
`(3,200,000 * d * e)³ ≤ m³ * ln(d + 2) → HasRainbow c (graphMultipartite a)`! -/
theorem hasRainbow_multipartite_all_cubeRootLog {n m t r : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (a : Fin r → ℕ) (i_max : Fin r) (hmax : ∀ i : Fin r, a i ≤ a i_max)
    (hA : 2 ≤ (∑ i, a i) - a i_max)
    (hm : (3200000 * (((∑ i, a i) - a i_max : ℕ) : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ)) ^ 3 ≤
      (m : ℝ) ^ 3 * Real.log ((((∑ i, a i) - a i_max) + 2 : ℕ) : ℝ)) :
    HasRainbow c (graphMultipartite a) := by
  let B := a i_max
  let A := (∑ i, a i) - B
  have hB_le_sum : B ≤ ∑ i, a i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i_max)
  have hAB : A + B = ∑ i, a i := by omega
  have he_lb := multipartite_edges_lb a i_max hmax
  have he_r : (A : ℝ) * ((A : ℝ) + (B : ℝ)) ≤ 2 * ((graphMultipartite a).edgeFinset.card : ℝ) := by
    exact_mod_cast he_lb
  set L : ℝ := Real.log ((A + 2 : ℕ) : ℝ)
  have hL_gt1 : (1 : ℝ) < L := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have : (4 : ℝ) ≤ ((A + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ A + 2)
    linarith
  have hL_pos : 0 < L := by linarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  by_cases hcase : (B : ℝ) ^ 3 ≤ (A : ℝ) ^ 3 * L
  · -- Case 1: embed `K_{A + B}` via `CliqueMatchingLaw.hasRainbow_clique_cube_div_log`!
    have hm_cl : 200000 * ((A + B : ℕ) : ℝ) ^ 3 ≤ (m : ℝ) * Real.log ((A + B + 2 : ℕ) : ℝ) := by
      have hL_mono : L ≤ Real.log ((A + B + 2 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : A + 2 ≤ A + B + 2))
      have hcube : (200000 * ((A + B : ℕ) : ℝ) ^ 3) ^ 3 ≤ ((m : ℝ) * L) ^ 3 := by
        have hAB_cube : ((A : ℝ) + (B : ℝ)) ^ 3 ≤ 8 * (A : ℝ) ^ 3 * L := by
          have h1 : (A : ℝ) ^ 3 ≤ (A : ℝ) ^ 3 * L := by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) A) 3]
          -- `(A + B)^3 ≤ (2 max(A, B))^3 ≤ 8 * A^3 * L`!
          by_cases hBA : (B : ℝ) ≤ (A : ℝ)
          · have : ((A : ℝ) + (B : ℝ)) ^ 3 ≤ (2 * (A : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
            nlinarith
          · push Not at hBA
            have : ((A : ℝ) + (B : ℝ)) ^ 3 ≤ (2 * (B : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
            nlinarith
        have hde_lb : (A : ℝ) ^ 2 * ((A : ℝ) + (B : ℝ)) ≤ 2 * (A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) A]
        -- Raise `((A+B)^2)^3 = (A+B)^6` vs `64 * A^6 * L^2`:
        have hsq6 : ((A : ℝ) + (B : ℝ)) ^ 6 ≤ 64 * (A : ℝ) ^ 6 * L ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hAB_cube 2
          calc ((A : ℝ) + (B : ℝ)) ^ 6 = (((A : ℝ) + (B : ℝ)) ^ 3) ^ 2 := by ring
            _ ≤ (8 * (A : ℝ) ^ 3 * L) ^ 2 := this
            _ = 64 * (A : ℝ) ^ 6 * L ^ 2 := by ring
        have h9 : ((A : ℝ) + (B : ℝ)) ^ 9 ≤ 64 * ((A : ℝ) ^ 2 * ((A : ℝ) + (B : ℝ))) ^ 3 * L ^ 2 := by
          calc ((A : ℝ) + (B : ℝ)) ^ 9 = ((A : ℝ) + (B : ℝ)) ^ 6 * ((A : ℝ) + (B : ℝ)) ^ 3 := by ring
            _ ≤ (64 * (A : ℝ) ^ 6 * L ^ 2) * ((A : ℝ) + (B : ℝ)) ^ 3 :=
                mul_le_mul_of_nonneg_right hsq6 (by positivity)
            _ = 64 * ((A : ℝ) ^ 2 * ((A : ℝ) + (B : ℝ))) ^ 3 * L ^ 2 := by ring
        have hde3 : ((A : ℝ) ^ 2 * ((A : ℝ) + (B : ℝ))) ^ 3 ≤
            8 * ((A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ)) ^ 3 := by
          have := pow_le_pow_left₀ (by positivity) hde_lb 3
          calc _ ≤ (2 * (A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ)) ^ 3 := this
            _ = 8 * ((A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ)) ^ 3 := by ring
        have hmult : (200000 : ℝ) ^ 3 * 64 * 8 ≤ (3200000 : ℝ) ^ 3 := by norm_num
        push_cast
        calc (200000 * ((A : ℝ) + (B : ℝ)) ^ 3) ^ 3
            = (200000 : ℝ) ^ 3 * ((A : ℝ) + (B : ℝ)) ^ 9 := by ring
          _ ≤ (200000 : ℝ) ^ 3 * (64 * ((A : ℝ) ^ 2 * ((A : ℝ) + (B : ℝ))) ^ 3 * L ^ 2) :=
              mul_le_mul_of_nonneg_left h9 (by norm_num)
          _ ≤ (200000 : ℝ) ^ 3 * (64 * (8 * ((A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ)) ^ 3) * L ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hde3 (by norm_num)) (by positivity)) (by norm_num)
          _ = ((200000 : ℝ) ^ 3 * 64 * 8) * ((A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ)) ^ 3 * L ^ 2 := by ring
          _ ≤ (3200000 : ℝ) ^ 3 * ((A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ)) ^ 3 * L ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmult (by positivity)) (by positivity)
          _ = (3200000 * (A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ)) ^ 3 * L ^ 2 := by ring
          _ ≤ ((m : ℝ) ^ 3 * L) * L ^ 2 := mul_le_mul_of_nonneg_right hm (by positivity)
          _ = ((m : ℝ) * L) ^ 3 := by ring
      have hlin : 200000 * ((A + B : ℕ) : ℝ) ^ 3 ≤ (m : ℝ) * L := by
        by_contra hlt; push Not at hlt
        have := pow_lt_pow_left₀ hlt (by positivity) (by decide : 3 ≠ 0)
        linarith
      exact hlin.trans (mul_le_mul_of_nonneg_left hL_mono hm_nn)
    rcases CliqueMatchingLaw.hasRainbow_clique_cube_div_log c hn ht (by omega : 2 ≤ A + B) hm_cl with
      ⟨⟨φ, hφ_inj⟩, hφ_rain⟩
    refine hasRainbow_multipartite_of_join c a i_max ⟨⟨φ, hφ_inj⟩, fun u₁ v₁ u₂ v₂ h1 h2 hc =>
      hφ_rain h1.1 h2.1 hc⟩
  · -- Case 2: `A³ * ln(A + 2) < B³` => `A ≤ B`, `16 * A³ ≤ m`, and `60 * A² * B ≤ m * ln(A + 2)`!
    push Not at hcase
    have hAB_le : A ≤ B := by
      have : (A : ℝ) ^ 3 < (B : ℝ) ^ 3 := by nlinarith [pow_pos (show (0 : ℝ) < (A : ℝ) by exact_mod_cast (by omega : 0 < A)) 3]
      by_contra hgt; push Not at hgt
      have : (B : ℝ) ^ 3 ≤ (A : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hgt.le) 3
      linarith
    have he_ge_AB : A * B ≤ (graphMultipartite a).edgeFinset.card := by
      have hda : ∀ u : Fin (∑ i, a i), partOf a u ≠ i_max → B ≤ (graphMultipartite a).degree u := fun u hu => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact (card_partOf_eq a i_max).ge.trans (Finset.card_le_card fun v hv => by
          rw [SimpleGraph.mem_neighborFinset]; exact fun h => hu (h.trans (mem_filter.mp hv).2))
      have hdb : ∀ u : Fin (∑ i, a i), partOf a u = i_max → A ≤ (graphMultipartite a).degree u := fun u hu => by
        have hsp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (∑ i, a i))))
          (p := fun v => partOf a v = i_max)
        rw [Finset.card_univ, Fintype.card_fin, card_partOf_eq a i_max] at hsp
        have heq : Finset.univ.filter (fun v => ¬ partOf a v = i_max) = (graphMultipartite a).neighborFinset u := by
          ext v; rw [SimpleGraph.mem_neighborFinset, mem_filter]
          simp only [mem_univ, true_and, graphMultipartite, hu, ne_comm]
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← heq]; omega
      have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (graphMultipartite a)
      have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => partOf a u = i_max)
        (fun u => (graphMultipartite a).degree u)).symm
      have hcB : (Finset.univ.filter (fun u : Fin (∑ i, a i) => partOf a u = i_max)).card = B := card_partOf_eq a i_max
      have hcA : (Finset.univ.filter (fun u : Fin (∑ i, a i) => ¬ partOf a u = i_max)).card = A := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (∑ i, a i))))
          (p := fun v => partOf a v = i_max)
        rw [Finset.card_univ, Fintype.card_fin, hcB] at this; omega
      have hs1 : B * A ≤ ∑ u ∈ Finset.univ.filter (fun u => partOf a u = i_max), (graphMultipartite a).degree u := by
        rw [← smul_eq_mul, ← hcB, ← Finset.sum_const]
        exact Finset.sum_le_sum fun u hu => hdb u (mem_filter.mp hu).2
      have hs2 : A * B ≤ ∑ u ∈ Finset.univ.filter (fun u => ¬ partOf a u = i_max), (graphMultipartite a).degree u := by
        rw [← smul_eq_mul, ← hcA, ← Finset.sum_const]
        exact Finset.sum_le_sum fun u hu => hda u (mem_filter.mp hu).2
      have hsum_eq : ∑ u : Fin (∑ i, a i), (graphMultipartite a).degree u = 2 * (graphMultipartite a).edgeFinset.card := hsum
      rw [hsp] at hsum_eq
      linarith
    have hm_cube : 16 * A ^ 3 ≤ m := by
      have hcube : (16 * (A : ℝ) ^ 3) ^ 3 ≤ (m : ℝ) ^ 3 := by
        have he_r' : (A : ℝ) * (B : ℝ) ≤ ((graphMultipartite a).edgeFinset.card : ℝ) := by exact_mod_cast he_ge_AB
        have h1 : (A : ℝ) ^ 9 * L ≤ ((A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ)) ^ 3 := by
          calc (A : ℝ) ^ 9 * L = (A : ℝ) ^ 6 * ((A : ℝ) ^ 3 * L) := by ring
            _ ≤ (A : ℝ) ^ 6 * (B : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hcase.le (by positivity)
            _ = ((A : ℝ) ^ 2 * (B : ℝ)) ^ 3 := by ring
            _ ≤ ((A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ)) ^ 3 :=
                pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) A]) 3
        have h2 : (16 : ℝ) ^ 3 * ((A : ℝ) ^ 9 * L) ≤ (m : ℝ) ^ 3 * L := by
          calc (16 : ℝ) ^ 3 * ((A : ℝ) ^ 9 * L)
              ≤ (3200000 : ℝ) ^ 3 * ((A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ)) ^ 3 :=
                mul_le_mul (by norm_num) h1 (by positivity) (by norm_num)
            _ = (3200000 * (A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ)) ^ 3 := by ring
            _ ≤ (m : ℝ) ^ 3 * L := hm
        have := le_of_mul_le_mul_right (show (16 * (A : ℝ) ^ 3) ^ 3 * L ≤ (m : ℝ) ^ 3 * L by linarith) hL_pos
        exact this
      have hlin : 16 * (A : ℝ) ^ 3 ≤ (m : ℝ) := by
        by_contra hlt; push Not at hlt
        linarith [pow_lt_pow_left₀ hlt hm_nn (by decide : 3 ≠ 0)]
      exact_mod_cast hlin
    have hm_log : 60 * (A : ℝ) ^ 2 * (B : ℝ) ≤ (m : ℝ) * L := by
      have hcube : (60 * (A : ℝ) ^ 2 * (B : ℝ)) ^ 3 ≤ ((m : ℝ) * L) ^ 3 := by
        have he_r' : (A : ℝ) * (B : ℝ) ≤ ((graphMultipartite a).edgeFinset.card : ℝ) := by exact_mod_cast he_ge_AB
        have hL_sq : L ≤ L ^ 3 := by nlinarith [sq_nonneg L]
        calc (60 * (A : ℝ) ^ 2 * (B : ℝ)) ^ 3
            ≤ (3200000 * (A : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ)) ^ 3 :=
                pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) A]) 3
          _ ≤ (m : ℝ) ^ 3 * L := hm
          _ ≤ (m : ℝ) ^ 3 * L ^ 3 := mul_le_mul_of_nonneg_left hL_sq (by positivity)
          _ = ((m : ℝ) * L) ^ 3 := by ring
      by_contra hlt; push Not at hlt
      linarith [pow_lt_pow_left₀ hlt (by positivity) (by decide : 3 ≠ 0)]
    exact hasRainbow_multipartite_of_join c a i_max
      (hasRainbow_joinCliqueIndep_of_cube_and_log c hn ht hA (by omega) hAB_le hm_cube hm_log)

/-- Direct `FormalConjectures` bridge for Theorem M2 (unconditional all complete multipartite graphs). -/
theorem fc_hasRainbow_multipartite_all_cubeRootLog {m t r : ℕ} (ht : 1 ≤ t)
    (a : Fin r → ℕ) (i_max : Fin r) (hmax : ∀ i : Fin r, a i ≤ a i_max)
    (hA : 2 ≤ (∑ i, a i) - a i_max)
    (hm : (3200000 * (((∑ i, a i) - a i_max : ℕ) : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ)) ^ 3 ≤
      (m : ℝ) ^ 3 * Real.log ((((∑ i, a i) - a i_max) + 2 : ℕ) : ℝ))
    (C : SimpleGraph.TopEdgeLabeling (Fin (m * t + 1)) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : (graphMultipartite a).Copy ⊤, FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := by omega
    subst hm0; simp at hm
    have hAp : 0 < (∑ i, a i) - a i_max := by omega
    have hBp : 0 < a i_max := by
      have : 2 ≤ (∑ i, a i) - a i_max := hA
      have : ∃ j : Fin r, j ≠ i_max ∧ 0 < a j := by
        by_contra hall; push Not at hall
        have hzero : ∀ j : Fin r, j ≠ i_max → a j = 0 := fun j hj => Nat.eq_zero_of_le_zero (hall j hj)
        have : ∑ i, a i = a i_max := by
          rw [← Finset.add_sum_erase Finset.univ a (mem_univ i_max),
            Finset.sum_eq_zero fun j hj => hzero j (mem_erase.mp hj).1, add_zero]
        omega
      rcases this with ⟨j, _, hj⟩; exact lt_of_lt_of_le hj (hmax j)
    have hA_r : (0 : ℝ) < (((∑ i, a i) - a i_max : ℕ) : ℝ) := by exact_mod_cast hAp
    have he_pos : 0 < (graphMultipartite a).edgeFinset.card := by
      have hlb := multipartite_edges_lb a i_max hmax
      nlinarith
    have he_r : (0 : ℝ) < ((graphMultipartite a).edgeFinset.card : ℝ) := by exact_mod_cast he_pos
    have : (0 : ℝ) < (3200000 * (((∑ i, a i) - a i_max : ℕ) : ℝ) * ((graphMultipartite a).edgeFinset.card : ℝ)) ^ 3 := by
      positivity
    linarith
  exact (hasRainbow_iff_fc_copy hm_pos rfl C hbal (graphMultipartite a)).mp
    (hasRainbow_multipartite_all_cubeRootLog (balancedColoringOfFC hm_pos rfl C hbal) rfl ht a i_max hmax hA hm)

end Erdos811.MultipartiteMatchingLaw
