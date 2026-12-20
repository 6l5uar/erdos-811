import Erdos811.K23m6SOS3Core

namespace Erdos811

/-! Sparse loader for depth-10 `BitTrie Int` checkpoints (keeps sharded SOS3 files tiny). -/

def ofSparse10 : List (Nat × Int) → BitTrie Int
  | [] => zeroTrie 10
  | (idx, v) :: rest => (ofSparse10 rest).upd 10 idx (· + v)

lemma wf_ofSparse10 (l : List (Nat × Int)) : (ofSparse10 l).WF 10 := by
  induction l with
  | nil => exact zeroTrie_WF 10
  | cons p rest ih => exact BitTrie.wf_upd ih _ _

/-- Check `buildAzTrie` on a small batch of edges transforms `tIn` into `tOut`. -/
def checkAzBatch (kp1 n : Nat) (edges : List (List (Nat × Int) × List (List Int)))
    (tIn tOut : List (Nat × Int)) : Bool :=
  checkTrieEq10 n (buildAzTrie kp1 edges (ofSparse10 tIn)) (ofSparse10 tOut)

lemma evalMonTrie_of_checkAzBatch {kp1 : Nat} (Z : Fin kp1 → Int)
    {mon3 : List (Nat × Nat × Nat)} (hmon : checkMon3Exact kp1 mon3 = true)
    (edges : List (List (Nat × Int) × List (List Int)))
    (hbounds : ∀ e ∈ edges,
      (∀ p ∈ e.1, p.1 < kp1) ∧ e.2.length ≤ kp1 ∧
      (∀ a (ha : a < e.2.length), a + (e.2[a]'ha).length ≤ kp1))
    (tIn tOut : List (Nat × Int))
    (h : checkAzBatch kp1 mon3.length edges tIn tOut = true) :
    evalMonTrie Z (ofSparse10 tOut) 0 mon3 =
      evalMonTrie Z (ofSparse10 tIn) 0 mon3 + evalAzList Z edges := by
  rw [← evalMonTrie_congr_of_checkTrieEq10 Z mon3 _ _ h]
  exact evalMonTrie_buildAzTrie Z hmon edges hbounds (wf_ofSparse10 tIn)

/-- Fold a small batch of `(pi, t1i)` pairs into a depth-10 `BitTrie Int`. -/
def buildFBatchTrie (kp1 : Nat) (pairs : List (List (Nat × Int) × List (Nat × Nat × Int)))
    (t0 : BitTrie Int) : BitTrie Int :=
  pairs.foldl (fun t (pi, t1i) => addT1ToTrie10 kp1 pi t1i t) t0

def evalFList {kp1 : Nat} (Z : Fin kp1 → Int) :
    List (List (Nat × Int) × List (Nat × Nat × Int)) → Int
  | [] => 0
  | (pi, t1i) :: rest => evalSparseDot Z pi * evalT1List Z t1i + evalFList Z rest

def checkFBatch (kp1 n : Nat) (pairs : List (List (Nat × Int) × List (Nat × Nat × Int)))
    (tIn tOut : List (Nat × Int)) : Bool :=
  checkTrieEq10 n (buildFBatchTrie kp1 pairs (ofSparse10 tIn)) (ofSparse10 tOut)

lemma evalMonTrie_buildFBatchTrie {kp1 : Nat} (Z : Fin kp1 → Int)
    {mon3 : List (Nat × Nat × Nat)} (hmon : checkMon3Exact kp1 mon3 = true)
    (pairs : List (List (Nat × Int) × List (Nat × Nat × Int)))
    (hbounds : ∀ pr ∈ pairs,
      (∀ p ∈ pr.1, p.1 < kp1) ∧ (∀ q ∈ pr.2, q.1 < kp1 ∧ q.2.1 < kp1)) :
    ∀ {t : BitTrie Int}, t.WF 10 →
      evalMonTrie Z (buildFBatchTrie kp1 pairs t) 0 mon3 =
        evalMonTrie Z t 0 mon3 + evalFList Z pairs := by
  induction pairs with
  | nil => intro t _; simp [buildFBatchTrie, evalFList]
  | cons pr rest ih =>
      rcases pr with ⟨pi, t1i⟩
      intro t ht
      have hp := hbounds (pi, t1i) List.mem_cons_self
      have hrest : ∀ r ∈ rest, (∀ p ∈ r.1, p.1 < kp1) ∧ (∀ q ∈ r.2, q.1 < kp1 ∧ q.2.1 < kp1) :=
        fun r hr => hbounds r (List.mem_cons_of_mem _ hr)
      rw [buildFBatchTrie, List.foldl_cons, evalFList]
      change evalMonTrie Z (buildFBatchTrie kp1 rest (addT1ToTrie10 kp1 pi t1i t)) 0 mon3 = _
      rw [ih hrest (wf_addT1ToTrie10 kp1 pi t1i ht)]
      rw [evalMonTrie_addT1ToTrie10 Z hmon pi hp.1 t1i hp.2 ht]
      ring

lemma evalMonTrie_of_checkFBatch {kp1 : Nat} (Z : Fin kp1 → Int)
    {mon3 : List (Nat × Nat × Nat)} (hmon : checkMon3Exact kp1 mon3 = true)
    (pairs : List (List (Nat × Int) × List (Nat × Nat × Int)))
    (hbounds : ∀ pr ∈ pairs,
      (∀ p ∈ pr.1, p.1 < kp1) ∧ (∀ q ∈ pr.2, q.1 < kp1 ∧ q.2.1 < kp1))
    (tIn tOut : List (Nat × Int))
    (h : checkFBatch kp1 mon3.length pairs tIn tOut = true) :
    evalMonTrie Z (ofSparse10 tOut) 0 mon3 =
      evalMonTrie Z (ofSparse10 tIn) 0 mon3 + evalFList Z pairs := by
  rw [← evalMonTrie_congr_of_checkTrieEq10 Z mon3 _ _ h]
  exact evalMonTrie_buildFBatchTrie Z hmon pairs hbounds (wf_ofSparse10 tIn)

/-- Clean exact residual bound directly on sparse `azFinal` / `fFinal`. -/
def checkSparseResidualBound (cAzDm2 cf Dm3 rhs : Int) (B : List Nat)
    (mon3 : List (Nat × Nat × Nat)) (azFinal fFinal : List (Nat × Int)) : Bool :=
  decide (residualBoundFromTries cAzDm2 cf Dm3 B (ofSparse10 azFinal) (ofSparse10 fFinal) 0 mon3 ≤ rhs)

/-- Also check a `List (Nat × Int)` via a fast `BitTrie` equality directly from a `zeroTrie`! -/
def checkMon3Bounds (kp1 : Nat) (mon3 : List (Nat × Nat × Nat)) : Bool :=
  mon3.all fun p => decide (p.1 < kp1 ∧ p.2.1 < kp1 ∧ p.2.2 < kp1)

/-- Generic `evalFList` equality to `∑_{i ≤ j ≤ l} mult3 * wOf * P_i * P_j * P_l` via `T2` and `T1`! -/
lemma evalT2Tail_eq_sum {kp1 : Nat} (Z : Fin kp1 → Int) (wOf : Nat → Nat → Nat → Int)
    (_pRows : List (List (Nat × Int))) (i j : Nat) :
    ∀ (l0 : Nat) (pls : List (List (Nat × Int))),
      evalT2Tail Z wOf i j l0 pls =
        ∑ dl ∈ Finset.range pls.length,
          mult3 i j (l0 + dl) * wOf i j (l0 + dl) * evalSparseDot Z pls[dl]! := by
  intro l0 pls
  induction pls generalizing l0 with
  | nil => simp [evalT2Tail]
  | cons pl rest ih =>
      rw [evalT2Tail, ih (l0 + 1), List.length_cons, Finset.sum_range_succ']
      simp only [Nat.add_zero, List.getElem!_cons_zero, List.getElem!_cons_succ]
      have hcongr : ∑ dl ∈ Finset.range rest.length,
            mult3 i j (l0 + 1 + dl) * wOf i j (l0 + 1 + dl) * evalSparseDot Z rest[dl]! =
          ∑ dl ∈ Finset.range rest.length,
            mult3 i j (l0 + (dl + 1)) * wOf i j (l0 + (dl + 1)) * evalSparseDot Z rest[dl]! :=
        Finset.sum_congr rfl fun dl _ => by rw [show l0 + 1 + dl = l0 + (dl + 1) by omega]
      rw [hcongr]; ring

end Erdos811
