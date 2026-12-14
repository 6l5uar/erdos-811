import Erdos811.K5MinusP4OrbitsBridge

namespace Erdos811

/-!
# Fast Pure-Kernel Shard Verifier (`BitTrie` + `CodeTree` + Sequential Column Walk)

Proves `checkShardAcc_of_fast` so `K5MinusP4QShard0..13` can verify via `decide +kernel`
in seconds instead of calling `O(N)` `Array[i]!`, `bsearchIdx`, and `Array.set` per pair.
-/

/-! ### 1. Pure-List Sortedness Check -> `checkSorted` -/

def fastSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => decide (a < b) && fastSorted (b :: xs)

private lemma fastSorted_cons_lt {a b : ℕ} {xs : List ℕ}
    (h : fastSorted (a :: b :: xs) = true) :
    ∀ i, i + 1 < (a :: b :: xs).length → (a :: b :: xs)[i]! < (a :: b :: xs)[i + 1]! := by
  induction xs generalizing a b with
  | nil =>
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [fastSorted, Bool.and_true, decide_eq_true_eq] at h
      simpa using h
  | cons c xs ih =>
      intro i hi
      have h1 : fastSorted (a :: b :: c :: xs) = true := h
      simp only [fastSorted, Bool.and_eq_true, decide_eq_true_eq] at h1
      have hrest : fastSorted (b :: c :: xs) = true := by
        unfold fastSorted at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.2
      cases i with
      | zero => simpa using h1.1
      | succ k =>
          have hk : k + 1 < (b :: c :: xs).length := by simp at hi ⊢; omega
          simpa using ih hrest k hk

private lemma array_getElem!_eq_toList {α : Type} [Inhabited α] (a : Array α) (i : ℕ) (hi : i < a.size) :
    a[i]! = a.toList[i]! := by
  have hi' : i < a.toList.length := by simpa using hi
  rw [getElem!_pos a i hi, getElem!_pos a.toList i hi']
  rfl

lemma checkSorted_of_fastSorted {codes : Array ℕ} (h : fastSorted codes.toList = true) :
    checkSorted codes = true := by
  unfold checkSorted
  by_cases hle : codes.size ≤ 1
  · simp [hle]
  · simp only [hle, ↓reduceIte]
    have hadj : ∀ i, i < codes.size - 1 → codes[i]! < codes[i + 1]! := by
      intro i hi
      have hlen : 2 ≤ codes.toList.length := by simp; omega
      rcases hx : codes.toList with _ | ⟨a, _ | ⟨b, xs⟩⟩
      · simp [hx] at hlen
      · simp [hx] at hlen
      · rw [hx] at h
        have hi' : i + 1 < (a :: b :: xs).length := by
          have : (a :: b :: xs).length = codes.size := by rw [← hx]; simp
          omega
        have hlt := fastSorted_cons_lt h i hi'
        rw [array_getElem!_eq_toList codes i (by omega),
            array_getElem!_eq_toList codes (i + 1) (by omega), hx]
        exact hlt
    have haux : ∀ n, n ≤ codes.size - 1 → checkSortedAux codes n = true := by
      intro n hn
      induction n with
      | zero => rfl
      | succ k ih =>
          simp only [checkSortedAux, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hadj k (by omega), ih (by omega)⟩
    exact haux (codes.size - 1) (le_refl _)

/-! ### 2. `BitTrie` for `O(log N)` Read/Update -/

inductive BitTrie (α : Type) where
  | leaf (v : α)
  | node (l r : BitTrie α)
  deriving Repr, DecidableEq

def BitTrie.get {α : Type} [Inhabited α] : ℕ → BitTrie α → ℕ → α
  | 0, .leaf v, _ => v
  | d + 1, .node l r, i =>
      if i % 2 == 0 then BitTrie.get d l (i / 2) else BitTrie.get d r (i / 2)
  | _, _, _ => default

def BitTrie.upd {α : Type} : ℕ → BitTrie α → ℕ → (α → α) → BitTrie α
  | 0, .leaf v, _, f => .leaf (f v)
  | d + 1, .node l r, i, f =>
      if i % 2 == 0 then .node (BitTrie.upd d l (i / 2) f) r
      else .node l (BitTrie.upd d r (i / 2) f)
  | _, t, _, _ => t

def BitTrie.const {α : Type} : ℕ → α → BitTrie α
  | 0, v => .leaf v
  | d + 1, v =>
      let sub := BitTrie.const d v
      .node sub sub

def BitTrie.WF {α : Type} : ℕ → BitTrie α → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => BitTrie.WF d l ∧ BitTrie.WF d r
  | _, _ => False

lemma BitTrie.wf_const {α : Type} (d : ℕ) (v : α) : (BitTrie.const d v).WF d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

private lemma BitTrie.get_node {α : Type} [Inhabited α] (d : ℕ) (l r : BitTrie α) (i : ℕ) :
    (BitTrie.node l r).get (d + 1) i =
    if i % 2 == 0 then l.get d (i / 2) else r.get d (i / 2) := rfl

private lemma BitTrie.upd_node {α : Type} (d : ℕ) (l r : BitTrie α) (i : ℕ) (f : α → α) :
    (BitTrie.node l r).upd (d + 1) i f =
    if i % 2 == 0 then .node (l.upd d (i / 2) f) r else .node l (r.upd d (i / 2) f) := rfl

lemma BitTrie.get_const {α : Type} [Inhabited α] (d : ℕ) (v : α) (i : ℕ) :
    (BitTrie.const d v).get d i = v := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
      change (BitTrie.node (BitTrie.const d v) (BitTrie.const d v)).get (d + 1) i = v
      rw [BitTrie.get_node]
      split_ifs <;> exact ih (i / 2)

lemma BitTrie.wf_upd {α : Type} {d : ℕ} {t : BitTrie α} (hwf : t.WF d) (i : ℕ) (f : α → α) :
    (t.upd d i f).WF d := by
  induction d generalizing t i with
  | zero =>
      cases t with
      | leaf v => trivial
      | node _ _ => cases hwf
  | succ d ih =>
      cases t with
      | leaf _ => cases hwf
      | node l r =>
          rcases hwf with ⟨hl, hr⟩
          rw [BitTrie.upd_node]
          split_ifs
          · exact ⟨ih hl _, hr⟩
          · exact ⟨hl, ih hr _⟩

lemma BitTrie.get_upd {α : Type} [Inhabited α] {d : ℕ} {t : BitTrie α} (hwf : t.WF d)
    (f : α → α) (i j : ℕ) (hi : i < 2 ^ d) (hj : j < 2 ^ d) :
    (t.upd d i f).get d j = if j = i then f (t.get d i) else t.get d j := by
  induction d generalizing t i j with
  | zero =>
      cases t with
      | leaf v =>
          have hi0 : i = 0 := by simp at hi; omega
          have hj0 : j = 0 := by simp at hj; omega
          subst hi0; subst hj0; rfl
      | node _ _ => cases hwf
  | succ d ih =>
      cases t with
      | leaf _ => cases hwf
      | node l r =>
          rcases hwf with ⟨hl, hr⟩
          have hi2 : i / 2 < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
          have hj2 : j / 2 < 2 ^ d := by rw [Nat.pow_succ] at hj; omega
          rw [BitTrie.upd_node]
          by_cases him : i % 2 = 0 <;> by_cases hjm : j % 2 = 0
          · simp only [him, hjm, beq_self_eq_true, ↓reduceIte, BitTrie.get_node]
            rw [ih hl (i / 2) (j / 2) hi2 hj2]
            by_cases hdiv : j / 2 = i / 2
            · have heq : j = i := by omega
              simp [heq]
            · have hne : j ≠ i := by omega
              simp [hdiv, hne]
          · have hne : j ≠ i := by omega
            have hjf : (j % 2 == 0) = false := beq_false_of_ne hjm
            simp only [him, beq_self_eq_true, ↓reduceIte, BitTrie.get_node, hjf, Bool.false_eq_true, hne]
          · have hne : j ≠ i := by omega
            have hif : (i % 2 == 0) = false := beq_false_of_ne him
            simp only [hif, Bool.false_eq_true, ↓reduceIte, BitTrie.get_node, hjm, beq_self_eq_true, hne]
          · have hif : (i % 2 == 0) = false := beq_false_of_ne him
            have hjf : (j % 2 == 0) = false := beq_false_of_ne hjm
            simp only [hif, hjf, Bool.false_eq_true, ↓reduceIte, BitTrie.get_node]
            rw [ih hr (i / 2) (j / 2) hi2 hj2]
            by_cases hdiv : j / 2 = i / 2
            · have heq : j = i := by omega
              simp [heq]
            · have hne : j ≠ i := by omega
              simp [hdiv, hne]

/-! ### 3. `splitEvenOdd` & `BitTrie.ofList` -/

def splitEvenOdd {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: xs =>
      let p := splitEvenOdd xs
      (x :: p.1, y :: p.2)

private lemma splitEvenOdd_len {α : Type} (l : List α) :
    (splitEvenOdd l).1.length + (splitEvenOdd l).2.length = l.length ∧
    (splitEvenOdd l).2.length ≤ (splitEvenOdd l).1.length ∧
    (splitEvenOdd l).1.length ≤ (splitEvenOdd l).2.length + 1 := by
  match l with
  | [] => simp [splitEvenOdd]
  | [x] => simp [splitEvenOdd]
  | x :: y :: xs =>
      have ih := splitEvenOdd_len xs
      simp only [splitEvenOdd, List.length_cons]
      omega

private lemma splitEvenOdd_getElem? {α : Type} (l : List α) (k : ℕ) :
    (splitEvenOdd l).1[k]? = l[2 * k]? ∧ (splitEvenOdd l).2[k]? = l[2 * k + 1]? := by
  match l with
  | [] => simp [splitEvenOdd]
  | [x] =>
      cases k with
      | zero => simp [splitEvenOdd]
      | succ k' => simp [splitEvenOdd]
  | x :: y :: xs =>
      cases k with
      | zero => simp [splitEvenOdd]
      | succ k' =>
          have ih := splitEvenOdd_getElem? xs k'
          rw [show 2 * (k' + 1) + 1 = (2 * k' + 1).succ.succ by omega,
              show 2 * (k' + 1) = (2 * k').succ.succ by omega]
          exact ih

def BitTrie.ofList {α : Type} [Inhabited α] : ℕ → List α → α → BitTrie α
  | 0, x :: _, _ => .leaf x
  | 0, [], pad => .leaf pad
  | d + 1, l, pad =>
      let p := splitEvenOdd l
      .node (BitTrie.ofList d p.1 pad) (BitTrie.ofList d p.2 pad)

private lemma BitTrie.ofList_succ {α : Type} [Inhabited α] (d : ℕ) (l : List α) (pad : α) :
    BitTrie.ofList (d + 1) l pad =
    .node (BitTrie.ofList d (splitEvenOdd l).1 pad) (BitTrie.ofList d (splitEvenOdd l).2 pad) := rfl

lemma BitTrie.get_ofList {α : Type} [Inhabited α] (d : ℕ) (l : List α) (pad : α)
    (hlen : l.length ≤ 2 ^ d) (i : ℕ) (hi : i < l.length) :
    (BitTrie.ofList d l pad).get d i = l[i]! := by
  induction d generalizing l i with
  | zero =>
      have hi0 : i = 0 := by simp at hlen; omega
      subst hi0
      cases l with
      | nil => simp at hi
      | cons x xs => rfl
  | succ d ih =>
      have hlen_p := splitEvenOdd_len l
      have hp1_le : (splitEvenOdd l).1.length ≤ 2 ^ d := by rw [Nat.pow_succ] at hlen; omega
      have hp2_le : (splitEvenOdd l).2.length ≤ 2 ^ d := by rw [Nat.pow_succ] at hlen; omega
      rw [BitTrie.ofList_succ, BitTrie.get_node]
      have hge := splitEvenOdd_getElem? l (i / 2)
      by_cases him : i % 2 = 0
      · simp only [him, beq_self_eq_true, ↓reduceIte]
        have heq : 2 * (i / 2) = i := by omega
        rw [heq] at hge
        have hlt1 : i / 2 < (splitEvenOdd l).1.length := by
          have hs := hge.1
          rw [List.getElem?_eq_getElem hi] at hs
          by_contra hge1
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge1)] at hs
          cases hs
        have hval : (splitEvenOdd l).1[i / 2]! = l[i]! := by
          have hs := hge.1
          rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hi] at hs
          injection hs with hval'
          simpa [hlt1, hi] using hval'
        rw [ih _ hp1_le (i / 2) hlt1, hval]
      · have hif : (i % 2 == 0) = false := beq_false_of_ne him
        simp only [hif, Bool.false_eq_true, ↓reduceIte]
        have heq : 2 * (i / 2) + 1 = i := by omega
        rw [heq] at hge
        have hlt2 : i / 2 < (splitEvenOdd l).2.length := by
          have hs := hge.2
          rw [List.getElem?_eq_getElem hi] at hs
          by_contra hge2
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge2)] at hs
          cases hs
        have hval : (splitEvenOdd l).2[i / 2]! = l[i]! := by
          have hs := hge.2
          rw [List.getElem?_eq_getElem hlt2, List.getElem?_eq_getElem hi] at hs
          injection hs with hval'
          simpa [hlt2, hi] using hval'
        rw [ih _ hp2_le (i / 2) hlt2, hval]

lemma BitTrie.wf_ofList {α : Type} [Inhabited α] (d : ℕ) (l : List α) (pad : α) :
    (BitTrie.ofList d l pad).WF d := by
  induction d generalizing l with
  | zero => cases l <;> trivial
  | succ d ih => exact ⟨ih _, ih _⟩

def BitTrie.updStrict : ℕ → BitTrie (ℕ × ℤ) → ℕ → ℕ → ℤ → BitTrie (ℕ × ℤ)
  | 0, .leaf (c, q), _, dc, dq =>
      let c' := c + dc
      let q' := q + dq
      if c' == c' && q' == q' then .leaf (c', q') else .leaf (c', q')
  | d + 1, .node l r, i, dc, dq =>
      if i % 2 == 0 then .node (BitTrie.updStrict d l (i / 2) dc dq) r
      else .node l (BitTrie.updStrict d r (i / 2) dc dq)
  | _, t, _, _, _ => t

lemma BitTrie.updStrict_eq_upd : ∀ (d : ℕ) (t : BitTrie (ℕ × ℤ)) (i dc : ℕ) (dq : ℤ),
    t.updStrict d i dc dq = t.upd d i (fun p => (p.1 + dc, p.2 + dq)) := by
  intro d
  induction d with
  | zero =>
      intro t i dc dq
      cases t with
      | leaf p => rcases p with ⟨c, q⟩; simp [BitTrie.updStrict, BitTrie.upd]
      | node _ _ => rfl
  | succ d ih =>
      intro t i dc dq
      cases t with
      | leaf _ => rfl
      | node l r =>
          simp only [BitTrie.updStrict, BitTrie.upd]
          split_ifs <;> simp [ih]

/-! ### 4. `CodeTree` for `O(log M)` Code -> Index Lookup -/

inductive CodeTree where
  | leaf
  | node (key idx : ℕ) (l r : CodeTree)
  deriving Repr, DecidableEq

def CodeTree.lookup? : CodeTree → ℕ → Option ℕ
  | .leaf, _ => none
  | .node k idx l r, x =>
      if x < k then l.lookup? x
      else if x == k then some idx
      else r.lookup? x

def CodeTree.buildAux : ℕ → List (ℕ × ℕ) → CodeTree
  | 0, _ => .leaf
  | _, [] => .leaf
  | fuel + 1, xs =>
      let mid := xs.length / 2
      match xs.drop mid with
      | [] => .leaf
      | (k, idx) :: rest =>
          .node k idx (CodeTree.buildAux fuel (xs.take mid)) (CodeTree.buildAux fuel rest)

def CodeTree.wf (n : ℕ) (bt : BitTrie ℕ) : CodeTree → Bool
  | .leaf => true
  | .node k idx l r => decide (idx < n) && (bt.get 10 idx == k) && l.wf n bt && r.wf n bt

lemma CodeTree.lookup_sound (codes : Array ℕ) (_hlen : codes.size ≤ 2 ^ 10)
    (ct : CodeTree) (hwf : ct.wf codes.size (BitTrie.ofList 10 codes.toList 0) = true)
    (x idx : ℕ) (hlk : ct.lookup? x = some idx) :
    idx < codes.size ∧ codes[idx]! = x := by
  induction ct with
  | leaf => cases hlk
  | node k v l r ihl ihr =>
      simp only [CodeTree.wf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwf
      rcases hwf with ⟨⟨⟨hv_lt, hbt⟩, hwl⟩, hwr⟩
      unfold CodeTree.lookup? at hlk
      split_ifs at hlk with hlt heq
      · exact ihl hwl hlk
      · injection hlk with hvi
        subst hvi
        have hk : k = x := (beq_iff_eq.mp heq).symm
        have hget := BitTrie.get_ofList 10 codes.toList 0 (by simpa using _hlen) v (by simpa using hv_lt)
        rw [hget, ← array_getElem!_eq_toList codes v hv_lt] at hbt
        exact ⟨hv_lt, hbt.trans hk⟩
      · exact ihr hwr hlk

/-! ### 5. `bsearchIdx` Completeness for Sorted `codes` -/

private lemma bsearchFuel_exists (codes : Array ℕ) (hsort : checkSorted codes = true)
    (x idx : ℕ) (hidx : idx < codes.size) (heq : codes[idx]! = x)
    (fuel lo hi : ℕ) (hlo : lo ≤ idx) (hhi_idx : idx < hi) (hhi : hi ≤ codes.size)
    (hfuel : hi - lo ≤ fuel) :
    ∃ o, bsearchFuel codes x fuel lo hi = some o := by
  induction fuel generalizing lo hi with
  | zero => omega
  | succ k ih =>
      unfold bsearchFuel
      have hlohi : lo < hi := by omega
      rw [if_pos hlohi]
      dsimp only
      let mid := (lo + hi) / 2
      have hmid_lo : lo ≤ mid := by omega
      have hmid_hi : mid < hi := by omega
      have hmid_sz : mid < codes.size := by omega
      split_ifs with hlt hgt
      · have hlt' : x < codes[mid]! := hlt
        have hidx_lt_mid : idx < mid := by
          by_contra hge
          have hle : mid ≤ idx := Nat.le_of_not_gt hge
          rcases Nat.eq_or_lt_of_le hle with rfl | hmlt
          · rw [heq] at hlt'; omega
          · have hsm := strictMono_of_checkSorted hsort mid idx hmlt hidx
            rw [heq] at hsm; omega
        exact ih lo mid hlo hidx_lt_mid (by omega) (by omega)
      · have hgt' : codes[mid]! < x := hgt
        have hmid_lt_idx : mid < idx := by
          by_contra hge
          have hle : idx ≤ mid := Nat.le_of_not_gt hge
          rcases Nat.eq_or_lt_of_le hle with rfl | him
          · rw [heq] at hgt'; omega
          · have hsm := strictMono_of_checkSorted hsort idx mid him hmid_sz
            rw [heq] at hsm; omega
        exact ih (mid + 1) hi hmid_lt_idx hhi_idx hhi (by omega)
      · exact ⟨mid, rfl⟩

lemma bsearchIdx_eq_of_mem {codes : Array ℕ} (hsort : checkSorted codes = true)
    {x idx : ℕ} (hidx : idx < codes.size) (heq : codes[idx]! = x) :
    bsearchIdx codes x = some idx := by
  obtain ⟨o, ho⟩ := bsearchFuel_exists codes hsort x idx hidx heq codes.size 0 codes.size
    (Nat.zero_le _) hidx (le_refl _) (by omega)
  have ho_eq := ho
  obtain ⟨ho_lt, ho_val⟩ := bsearchIdx_some_eq ho
  have hoidx : o = idx := inj_of_checkSorted hsort ho_lt hidx (ho_val.trans heq.symm)
  rwa [← hoidx]

/-! ### 6. Row Transposition (`colsOfRows`) & `dotList` -/

def colsOfRows : ℕ → List (List ℤ) → List (List ℤ)
  | 0, _ => []
  | n + 1, rows => (rows.map List.head!) :: colsOfRows n (rows.map List.tail)

private lemma colsOfRows_len (d : ℕ) (rows : List (List ℤ)) :
    (colsOfRows d rows).length = d := by
  induction d generalizing rows with
  | zero => rfl
  | succ d ih => simp [colsOfRows, ih]

private lemma colsOfRows_getElem! (d : ℕ) (rows : List (List ℤ))
    (hd : ∀ r ∈ rows, d ≤ r.length) (j : ℕ) (hj : j < d) :
    (colsOfRows d rows)[j]! = rows.map (fun r => r[j]!) := by
  induction d generalizing rows j with
  | zero => omega
  | succ d ih =>
      cases j with
      | zero =>
          simp only [colsOfRows, List.getElem!_cons_zero]
          refine List.map_congr_left fun r hr => ?_
          have hrlen := hd r hr
          cases r with
          | nil => simp at hrlen
          | cons a as => rfl
      | succ j' =>
          have hj' : j' < d := by omega
          have hdtail : ∀ r ∈ rows.map List.tail, d ≤ r.length := by
            intro r hr
            simp only [List.mem_map] at hr
            rcases hr with ⟨r0, hr0, rfl⟩
            have h0 := hd r0 hr0
            cases r0 with
            | nil => simp at h0
            | cons _ _ => simp at h0 ⊢; omega
          simp only [colsOfRows, List.getElem!_cons_succ]
          rw [ih (rows.map List.tail) hdtail j' hj', List.map_map]
          refine List.map_congr_left fun r hr => ?_
          have hrlen := hd r hr
          cases r with
          | nil => simp at hrlen
          | cons _ _ => rfl

def dotList (acc : ℤ) : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => dotList (acc + a * b) as bs
  | _, _ => acc

private lemma dotList_eq_sum (acc : ℤ) (a b : List ℤ) (hlen : a.length = b.length) :
    dotList acc a b = acc + ∑ k ∈ Finset.range a.length, a[k]! * b[k]! := by
  induction a generalizing acc b with
  | nil =>
      cases b with
      | nil => simp [dotList]
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons] at hlen
          have hxs : xs.length = ys.length := by omega
          rw [dotList, ih (acc + x * y) ys hxs, List.length_cons, Finset.sum_range_succ']
          simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
          ring

private lemma dotList_eq_dotCut (ws : Array ℤ) (vs : Array (Array ℤ))
    (i j : ℕ) (wcol colj : List ℤ)
    (hwl : wcol.length = ws.size) (hcl : colj.length = ws.size)
    (hwk : ∀ k, k < ws.size → wcol[k]! = ws[k]! * (vs[k]!)[i]!)
    (hck : ∀ k, k < ws.size → colj[k]! = (vs[k]!)[j]!) :
    dotList 0 wcol colj = dotCut ws vs i j := by
  rw [dotList_eq_sum 0 wcol colj (by omega), zero_add, dotCut_eq_sum, hwl]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [hwk k hk', hck k hk']

/-! ### 7. Fast Shard Loops & Soundness Bridge -/

def shardLoopJFast {α : Type} (codeFn : α → α → ℕ) (ct : CodeTree)
    (x : α) (wcol : List ℤ) :
    Bool → List α → List (List ℤ) → BitTrie (ℕ × ℤ) → Option (BitTrie (ℕ × ℤ))
  | _, [], _, acc => some acc
  | _, _, [], acc => some acc
  | isFirst, y :: fy, cy :: ry, acc =>
      match ct.lookup? (codeFn x y) with
      | none => none
      | some idx =>
          let mult : ℕ := if isFirst then 1 else 2
          let dot : ℤ := dotList 0 wcol cy
          let acc' := acc.updStrict 10 idx mult ((mult : ℤ) * dot)
          shardLoopJFast codeFn ct x wcol false fy ry acc'

def shardLoopIFast {α : Type} (codeFn : α → α → ℕ) (ct : CodeTree) (wsL : List ℤ) :
    ℕ → List α → List (List ℤ) → BitTrie (ℕ × ℤ) → Option (BitTrie (ℕ × ℤ))
  | 0, _, _, acc => some acc
  | _, [], _, acc => some acc
  | _, _, [], acc => some acc
  | rem + 1, x :: fx, cx :: rx, acc =>
      let wcol := List.zipWith (· * ·) wsL cx
      match shardLoopJFast codeFn ct x wcol true (x :: fx) (cx :: rx) acc with
      | none => none
      | some acc' => shardLoopIFast codeFn ct wsL rem fx rx acc'

def checkTrieMatches (n : ℕ) (t : BitTrie (ℕ × ℤ)) :
    ℕ → List ℕ → List ℤ → Bool
  | _, [], [] => true
  | idx, c :: cs, q :: qs =>
      (idx < n) && (t.get 10 idx == (c, q)) && checkTrieMatches n t (idx + 1) cs qs
  | _, _, _ => false

private lemma checkTrieMatches_sound (n : ℕ) (t : BitTrie (ℕ × ℤ))
    (cs : List ℕ) (qs : List ℤ) (idx : ℕ)
    (h : checkTrieMatches n t idx cs qs = true) :
    cs.length = qs.length ∧
    ∀ k, k < cs.length → t.get 10 (idx + k) = (cs[k]!, qs[k]!) := by
  induction cs generalizing idx qs with
  | nil =>
      cases qs with
      | nil => simp
      | cons _ _ => simp [checkTrieMatches] at h
  | cons c cs ih =>
      cases qs with
      | nil => simp [checkTrieMatches] at h
      | cons q qs =>
          simp only [checkTrieMatches, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
          rcases h with ⟨⟨_, hget⟩, hrest⟩
          obtain ⟨hlen, hk⟩ := ih qs (idx + 1) hrest
          refine ⟨by simp [hlen], fun k hk' => ?_⟩
          cases k with
          | zero => simpa using hget
          | succ k' =>
              have hk'' : k' < cs.length := by simp at hk'; omega
              have hres := hk k' hk''
              have hadd : idx + (k' + 1) = idx + 1 + k' := by omega
              rw [hadd]
              simpa using hres

def checkShardStepFast {α : Type} (codeFn : α → α → ℕ) (flags : Array α)
    (ws : Array ℤ) (vs : Array (Array ℤ)) (codes : Array ℕ)
    (lo hi : ℕ) (inCnt : Array ℕ) (inQsum : Array ℤ)
    (expCnt : Array ℕ) (expQsum : Array ℤ) : Bool :=
  if decide (lo ≤ hi ∧ hi ≤ flags.size ∧ codes.size ≤ 1024 ∧
      vs.size = ws.size ∧ inCnt.size = codes.size ∧ inQsum.size = codes.size ∧
      expCnt.size = codes.size ∧ expQsum.size = codes.size) then
    let vsL := vs.toList.map Array.toList
    if vsL.all (fun r => decide (r.length == flags.size)) then
      if fastSorted codes.toList then
        let btCodes := BitTrie.ofList 10 codes.toList 0
        let pairs := codes.toList.zip (List.range codes.size)
        let ct := CodeTree.buildAux 12 pairs
        if ct.wf codes.size btCodes then
          let cols := colsOfRows flags.size vsL
          let flagsI := flags.toList.drop lo
          let colsI := cols.drop lo
          let acc0 := BitTrie.ofList 10 (inCnt.toList.zip inQsum.toList) ((0 : ℕ), (0 : ℤ))
          match shardLoopIFast codeFn ct ws.toList (hi - lo) flagsI colsI acc0 with
          | none => false
          | some accFin => checkTrieMatches codes.size accFin 0 expCnt.toList expQsum.toList
        else false
      else false
    else false
  else false

private lemma list_getElem!_zipWith_mul (a b : List ℤ) (hlen : a.length = b.length)
    (k : ℕ) (hk : k < a.length) :
    (List.zipWith (· * ·) a b)[k]! = a[k]! * b[k]! := by
  induction a generalizing b k with
  | nil => simp at hk
  | cons x xs ih =>
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          cases k with
          | zero => rfl
          | succ k' =>
              simp only [List.length_cons] at hlen hk
              simpa [List.zipWith] using ih ys (by omega) k' (by omega)

private lemma shardLoopJ_eq_fast {α : Type} [Inhabited α] (codeFn : α → α → ℕ)
    (flags : Array α) (ws : Array ℤ) (vs : Array (Array ℤ)) (codes : Array ℕ)
    (hsort : checkSorted codes = true) (hcs_pow : codes.size ≤ 2 ^ 10)
    (ct : CodeTree) (hwf_ct : ct.wf codes.size (BitTrie.ofList 10 codes.toList 0) = true)
    (cols : List (List ℤ)) (hcols_len : cols.length = flags.size)
    (hcols_row_len : ∀ j, j < flags.size → cols[j]!.length = ws.size)
    (hcols_val : ∀ j k, j < flags.size → k < ws.size → (cols[j]!)[k]! = (vs[k]!)[j]!)
    (i : ℕ) (_hi_lt : i < flags.size) (wcol : List ℤ)
    (hwcol_len : wcol.length = ws.size)
    (hwcol_val : ∀ k, k < ws.size → wcol[k]! = ws[k]! * (vs[k]!)[i]!)
    (fuel j : ℕ) (hij : i ≤ j) (hj_le : j ≤ flags.size)
    (hfuel : flags.size - j < fuel)
    (cnt : Array ℕ) (qsum : Array ℤ)
    (hsz1 : cnt.size = codes.size) (hsz2 : qsum.size = codes.size)
    (acc : BitTrie (ℕ × ℤ)) (hwf_acc : acc.WF 10)
    (hmatch : ∀ o, o < codes.size → (cnt[o]!, qsum[o]!) = acc.get 10 o)
    (finalAcc : BitTrie (ℕ × ℤ))
    (hfast : shardLoopJFast codeFn ct flags[i]! wcol (decide (i = j))
      (flags.toList.drop j) (cols.drop j) acc = some finalAcc) :
    ∃ cnt' qsum',
      shardLoopJ codeFn flags ws vs codes i fuel j cnt qsum = some (cnt', qsum') ∧
      cnt'.size = codes.size ∧ qsum'.size = codes.size ∧
      (∀ o, o < codes.size → (cnt'[o]!, qsum'[o]!) = finalAcc.get 10 o) := by
  induction fuel generalizing j cnt qsum acc with
  | zero => omega
  | succ k ih =>
      unfold shardLoopJ
      by_cases hj_lt : j < flags.size
      · rw [if_pos hj_lt]
        have hf_drop : flags.toList.drop j = flags[j]! :: flags.toList.drop (j + 1) := by
          have hj_l : j < flags.toList.length := by simpa using hj_lt
          rw [List.drop_eq_getElem_cons hj_l]
          simp [hj_lt]
        have hc_drop : cols.drop j = cols[j]! :: cols.drop (j + 1) := by
          have hj_c : j < cols.length := by omega
          rw [List.drop_eq_getElem_cons hj_c]
          simp [hj_c]
        rw [hf_drop, hc_drop] at hfast
        unfold shardLoopJFast at hfast
        cases hct : ct.lookup? (codeFn flags[i]! flags[j]!) with
        | none => rw [hct] at hfast; simp at hfast
        | some idx =>
            rw [hct] at hfast
            dsimp only at hfast
            obtain ⟨hidx_lt, hidx_eq⟩ :=
              CodeTree.lookup_sound codes hcs_pow ct hwf_ct _ idx hct
            have hbs : bsearchIdx codes (codeFn flags[i]! flags[j]!) = some idx :=
              bsearchIdx_eq_of_mem hsort hidx_lt hidx_eq
            rw [hbs]
            change ∃ cnt' qsum',
              (if hidx : idx < cnt.size ∧ idx < qsum.size then
                let mult : ℕ := if i = j then 1 else 2
                let dot : ℤ := dotCut ws vs i j
                let cnt' := cnt.set idx (cnt[idx]! + mult) hidx.1
                let qsum' := qsum.set idx (qsum[idx]! + (mult : ℤ) * dot) hidx.2
                shardLoopJ codeFn flags ws vs codes i k (j + 1) cnt' qsum'
              else none) = some (cnt', qsum') ∧
              cnt'.size = codes.size ∧ qsum'.size = codes.size ∧
              (∀ o, o < codes.size → (cnt'[o]!, qsum'[o]!) = finalAcc.get 10 o)
            have hidx_bounds : idx < cnt.size ∧ idx < qsum.size := ⟨by omega, by omega⟩
            rw [dif_pos hidx_bounds]
            dsimp only
            have hdot : dotList 0 wcol cols[j]! = dotCut ws vs i j :=
              dotList_eq_dotCut ws vs i j wcol cols[j]! hwcol_len
                (hcols_row_len j hj_lt) hwcol_val (fun kk hkk => hcols_val j kk hj_lt hkk)
            let mult : ℕ := if i = j then 1 else 2
            let fupd : ℕ × ℤ → ℕ × ℤ := fun p => (p.1 + mult, p.2 + (mult : ℤ) * dotCut ws vs i j)
            let cnt' := cnt.set idx (cnt[idx]! + mult) hidx_bounds.1
            let qsum' := qsum.set idx (qsum[idx]! + (mult : ℤ) * dotCut ws vs i j) hidx_bounds.2
            let acc' := acc.upd 10 idx fupd
            have hmult_eq : (if decide (i = j) = true then 1 else 2) = mult := by
              by_cases h : i = j <;> simp [mult, h]
            have hacc_eq : acc.updStrict 10 idx (if decide (i = j) = true then 1 else 2)
                (((if decide (i = j) = true then 1 else 2 : ℕ) : ℤ) * dotList 0 wcol cols[j]!) = acc' := by
              rw [BitTrie.updStrict_eq_upd]
              dsimp only [acc', fupd]
              rw [hdot, hmult_eq]
            rw [hacc_eq] at hfast
            have hdec_false : decide (i = j + 1) = false := decide_eq_false (by omega)
            rw [← hdec_false] at hfast
            have hwf_acc' : acc'.WF 10 := BitTrie.wf_upd hwf_acc idx fupd
            have hsz1' : cnt'.size = codes.size := by simp [cnt', hsz1]
            have hsz2' : qsum'.size = codes.size := by simp [qsum', hsz2]
            have hmatch' : ∀ o, o < codes.size → (cnt'[o]!, qsum'[o]!) = acc'.get 10 o := by
              intro o ho
              have ho_pow : o < 2 ^ 10 := lt_of_lt_of_le ho hcs_pow
              have hi_pow : idx < 2 ^ 10 := lt_of_lt_of_le hidx_lt hcs_pow
              rw [BitTrie.get_upd hwf_acc fupd idx o hi_pow ho_pow]
              by_cases hoi : o = idx
              · subst hoi
                rw [if_pos rfl]
                have hci : cnt'[o]! = cnt[o]! + mult := by
                  rw [getElem!_pos cnt' o (by omega)]; simp [cnt']
                have hqi : qsum'[o]! = qsum[o]! + (mult : ℤ) * dotCut ws vs i j := by
                  rw [getElem!_pos qsum' o (by omega)]; simp [qsum']
                rw [hci, hqi, ← hmatch o hidx_lt]
              · rw [if_neg hoi]
                have hci : cnt'[o]! = cnt[o]! := by
                  rw [getElem!_pos cnt' o (by omega), getElem!_pos cnt o (by omega)]
                  dsimp only [cnt']
                  rw [Array.getElem_set_ne _ _ (Ne.symm hoi)]
                have hqi : qsum'[o]! = qsum[o]! := by
                  rw [getElem!_pos qsum' o (by omega), getElem!_pos qsum o (by omega)]
                  dsimp only [qsum']
                  rw [Array.getElem_set_ne _ _ (Ne.symm hoi)]
                rw [hci, hqi, hmatch o ho]
            exact ih (j + 1) (by omega) hj_lt (by omega) cnt' qsum' hsz1' hsz2' acc' hwf_acc' hmatch' hfast
      · rw [if_neg hj_lt]
        have hnil : flags.toList.drop j = [] := by
          apply List.drop_eq_nil_of_le
          simp; omega
        rw [hnil] at hfast
        unfold shardLoopJFast at hfast
        injection hfast with hacc
        subst hacc
        exact ⟨cnt, qsum, rfl, hsz1, hsz2, hmatch⟩

private lemma shardLoopJFast_wf {α : Type} (codeFn : α → α → ℕ) (ct : CodeTree)
    (x : α) (wcol : List ℤ) :
    ∀ (isFirst : Bool) (fy : List α) (ry : List (List ℤ))
      (acc acc' : BitTrie (ℕ × ℤ)),
      acc.WF 10 →
      shardLoopJFast codeFn ct x wcol isFirst fy ry acc = some acc' →
      acc'.WF 10 := by
  intro isFirst fy ry acc acc' hwf h
  induction fy generalizing isFirst ry acc with
  | nil =>
      cases ry <;> unfold shardLoopJFast at h <;> injection h with heq <;> subst heq <;> exact hwf
  | cons y fy ih =>
      cases ry with
      | nil =>
          unfold shardLoopJFast at h; injection h with heq; subst heq; exact hwf
      | cons cy ry =>
          unfold shardLoopJFast at h
          cases hct : ct.lookup? (codeFn x y) with
          | none => rw [hct] at h; simp at h
          | some idx =>
              rw [hct] at h
              dsimp only at h
              rw [BitTrie.updStrict_eq_upd] at h
              exact ih false ry _ (BitTrie.wf_upd hwf idx _) h

private lemma shardLoopI_eq_fast {α : Type} [Inhabited α] (codeFn : α → α → ℕ)
    (flags : Array α) (ws : Array ℤ) (vs : Array (Array ℤ)) (codes : Array ℕ)
    (hsort : checkSorted codes = true) (hcs_pow : codes.size ≤ 2 ^ 10)
    (ct : CodeTree) (hwf_ct : ct.wf codes.size (BitTrie.ofList 10 codes.toList 0) = true)
    (cols : List (List ℤ)) (hcols_len : cols.length = flags.size)
    (hcols_row_len : ∀ j, j < flags.size → cols[j]!.length = ws.size)
    (hcols_val : ∀ j k, j < flags.size → k < ws.size → (cols[j]!)[k]! = (vs[k]!)[j]!)
    (hi : ℕ) (hhi_le : hi ≤ flags.size)
    (fuel i : ℕ) (hi_le : i ≤ hi) (hfuel : hi - i < fuel)
    (cnt : Array ℕ) (qsum : Array ℤ)
    (hsz1 : cnt.size = codes.size) (hsz2 : qsum.size = codes.size)
    (acc : BitTrie (ℕ × ℤ)) (hwf_acc : acc.WF 10)
    (hmatch : ∀ o, o < codes.size → (cnt[o]!, qsum[o]!) = acc.get 10 o)
    (finalAcc : BitTrie (ℕ × ℤ))
    (hfast : shardLoopIFast codeFn ct ws.toList (hi - i)
      (flags.toList.drop i) (cols.drop i) acc = some finalAcc) :
    ∃ cnt' qsum',
      shardLoopI codeFn flags ws vs codes fuel i hi cnt qsum = some (cnt', qsum') ∧
      cnt'.size = codes.size ∧ qsum'.size = codes.size ∧
      (∀ o, o < codes.size → (cnt'[o]!, qsum'[o]!) = finalAcc.get 10 o) := by
  induction fuel generalizing i cnt qsum acc with
  | zero => omega
  | succ k ih =>
      unfold shardLoopI
      by_cases hilt : i < hi
      · rw [if_pos hilt]
        have hi_lt : i < flags.size := by omega
        have hrem : hi - i = (hi - (i + 1)) + 1 := by omega
        have hf_drop : flags.toList.drop i = flags[i]! :: flags.toList.drop (i + 1) := by
          have hi_l : i < flags.toList.length := by simpa using hi_lt
          rw [List.drop_eq_getElem_cons hi_l]
          simp [hi_lt]
        have hc_drop : cols.drop i = cols[i]! :: cols.drop (i + 1) := by
          have hi_c : i < cols.length := by omega
          rw [List.drop_eq_getElem_cons hi_c]
          simp [hi_c]
        rw [hrem, hf_drop, hc_drop] at hfast
        unfold shardLoopIFast at hfast
        dsimp only at hfast
        cases hJ : shardLoopJFast codeFn ct flags[i]! (List.zipWith (· * ·) ws.toList cols[i]!)
            true (flags[i]! :: flags.toList.drop (i + 1)) (cols[i]! :: cols.drop (i + 1)) acc with
        | none => rw [hJ] at hfast; simp at hfast
        | some accJ =>
            rw [hJ] at hfast
            dsimp only at hfast
            have hwf_accJ : accJ.WF 10 := shardLoopJFast_wf codeFn ct _ _ true _ _ acc accJ hwf_acc hJ
            rw [← hf_drop, ← hc_drop] at hJ
            have hdec_true : decide (i = i) = true := decide_eq_true rfl
            rw [← hdec_true] at hJ
            have hwcol_len : (List.zipWith (· * ·) ws.toList cols[i]!).length = ws.size := by
              rw [List.length_zipWith, hcols_row_len i hi_lt]; simp
            have hwcol_val : ∀ kk, kk < ws.size →
                (List.zipWith (· * ·) ws.toList cols[i]!)[kk]! = ws[kk]! * (vs[kk]!)[i]! := by
              intro kk hkk
              have hle_eq : ws.toList.length = cols[i]!.length := by
                rw [hcols_row_len i hi_lt]; simp
              rw [list_getElem!_zipWith_mul ws.toList cols[i]! hle_eq kk (by simpa using hkk)]
              rw [hcols_val i kk hi_lt hkk]
              simp [hkk]
            obtain ⟨cntJ, qsumJ, hJ_orig, hszJ1, hszJ2, hmatchJ⟩ :=
              shardLoopJ_eq_fast codeFn flags ws vs codes hsort hcs_pow ct hwf_ct cols hcols_len
                hcols_row_len hcols_val i hi_lt _ hwcol_len hwcol_val (flags.size - i + 1) i
                (le_refl i) (by omega) (by omega) cnt qsum hsz1 hsz2 acc hwf_acc hmatch accJ hJ
            rw [hJ_orig]
            dsimp only
            exact ih (i + 1) (by omega) (by omega) cntJ qsumJ hszJ1 hszJ2 accJ hwf_accJ hmatchJ hfast
      · rw [if_neg hilt]
        have hzero : hi - i = 0 := by omega
        rw [hzero] at hfast
        unfold shardLoopIFast at hfast
        injection hfast with hacc
        subst hacc
        exact ⟨cnt, qsum, rfl, hsz1, hsz2, hmatch⟩

lemma checkShardStep_of_fast {α : Type} [Inhabited α] (codeFn : α → α → ℕ) (flags : Array α)
    (ws : Array ℤ) (vs : Array (Array ℤ)) (codes : Array ℕ)
    (lo hi : ℕ) (inCnt : Array ℕ) (inQsum : Array ℤ)
    (expCnt : Array ℕ) (expQsum : Array ℤ)
    (h : checkShardStepFast codeFn flags ws vs codes lo hi inCnt inQsum expCnt expQsum = true) :
    shardLoopI codeFn flags ws vs codes (hi - lo + 1) lo hi inCnt inQsum = some (expCnt, expQsum) := by
  unfold checkShardStepFast at h
  dsimp only at h
  by_cases hdims : decide (lo ≤ hi ∧ hi ≤ flags.size ∧ codes.size ≤ 1024 ∧
      vs.size = ws.size ∧ inCnt.size = codes.size ∧ inQsum.size = codes.size ∧
      expCnt.size = codes.size ∧ expQsum.size = codes.size) = true
  · rw [if_pos hdims] at h
    simp only [decide_eq_true_eq] at hdims
    rcases hdims with ⟨hlohi, hhi_le, hcs_le, hvs_sz, hinC, hinQ, hexpC, hexpQ⟩
    by_cases hrows : (vs.toList.map Array.toList).all (fun r => decide (r.length == flags.size)) = true
    · rw [if_pos hrows] at h
      by_cases hfsort : fastSorted codes.toList = true
      · rw [if_pos hfsort] at h
        let btCodes := BitTrie.ofList 10 codes.toList 0
        let pairs := codes.toList.zip (List.range codes.size)
        let ct := CodeTree.buildAux 12 pairs
        by_cases hct : ct.wf codes.size btCodes = true
        · rw [if_pos hct] at h
          have hsort : checkSorted codes = true := checkSorted_of_fastSorted hfsort
          have hcs_pow : codes.size ≤ 2 ^ 10 := by omega
          have hd_rows : ∀ r ∈ vs.toList.map Array.toList, flags.size ≤ r.length := by
            intro r hr
            simp only [List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hrows
            have hr' := hrows r hr
            omega
          let cols := colsOfRows flags.size (vs.toList.map Array.toList)
          have hcols_len : cols.length = flags.size := colsOfRows_len _ _
          have hcols_row_len : ∀ j, j < flags.size → cols[j]!.length = ws.size := by
            intro j hj
            rw [colsOfRows_getElem! flags.size _ hd_rows j hj, List.length_map]
            simp [hvs_sz]
          have hcols_val : ∀ j k, j < flags.size → k < ws.size → (cols[j]!)[k]! = (vs[k]!)[j]! := by
            intro j k hj hk
            rw [colsOfRows_getElem! flags.size _ hd_rows j hj]
            have hvk_sz : flags.size ≤ vs[k].size := by
              have hmem : vs[k].toList ∈ vs.toList.map Array.toList :=
                List.mem_map.mpr ⟨vs[k], Array.getElem_mem_toList (by omega), rfl⟩
              simpa using hd_rows _ hmem
            rw [List.map_map, getElem!_pos _ k (by rw [List.length_map]; simp [hvs_sz, hk]), List.getElem_map]
            dsimp only [Function.comp_apply]
            have hvk_eq : vs.toList[k]'(by simp [hvs_sz, hk]) = vs[k]'(by omega) := rfl
            rw [hvk_eq, getElem!_pos vs k (by omega)]
            exact (array_getElem!_eq_toList vs[k] j (by omega)).symm
          let initPairs := inCnt.toList.zip inQsum.toList
          let acc0 := BitTrie.ofList 10 initPairs ((0 : ℕ), (0 : ℤ))
          cases hloop : shardLoopIFast codeFn ct ws.toList (hi - lo)
              (flags.toList.drop lo) (cols.drop lo) acc0 with
          | none => rw [hloop] at h; simp at h
          | some accFin =>
              rw [hloop] at h
              dsimp only at h
              obtain ⟨_, hmatchFin⟩ := checkTrieMatches_sound codes.size accFin expCnt.toList expQsum.toList 0 h
              have hzip_len : initPairs.length = codes.size := by
                simp [initPairs, hinC, hinQ]
              have hwf0 : acc0.WF 10 := BitTrie.wf_ofList 10 initPairs (0, 0)
              have hmatch0 : ∀ o, o < codes.size → (inCnt[o]!, inQsum[o]!) = acc0.get 10 o := by
                intro o ho
                have hget := BitTrie.get_ofList 10 initPairs (0, 0) (by omega) o (by omega)
                rw [hget]
                have ho_zip : o < initPairs.length := by omega
                rw [getElem!_pos initPairs o ho_zip]
                simp only [initPairs, List.getElem_zip]
                rw [getElem!_pos inCnt o (by omega), getElem!_pos inQsum o (by omega)]
                rfl
              obtain ⟨cnt', qsum', hI_orig, hsz1', hsz2', hmatchI⟩ :=
                shardLoopI_eq_fast codeFn flags ws vs codes hsort hcs_pow ct hct cols hcols_len
                  hcols_row_len hcols_val hi hhi_le (hi - lo + 1) lo hlohi (by omega)
                  inCnt inQsum hinC hinQ acc0 hwf0 hmatch0 accFin hloop
              have hcnt_eq : cnt' = expCnt := by
                apply Array.ext
                · omega
                · intro o h1 h2
                  have hm1 := hmatchI o (by omega)
                  have hm2 := hmatchFin o (by simp; omega)
                  simp only [Nat.zero_add] at hm2
                  rw [hm2] at hm1
                  have h1' : cnt'[o]! = expCnt.toList[o]! := congrArg Prod.fst hm1
                  rw [getElem!_pos cnt' o h1, ← array_getElem!_eq_toList expCnt o h2,
                      getElem!_pos expCnt o h2] at h1'
                  exact h1'
              have hqsum_eq : qsum' = expQsum := by
                apply Array.ext
                · omega
                · intro o h1 h2
                  have hm1 := hmatchI o (by omega)
                  have hm2 := hmatchFin o (by simp; omega)
                  simp only [Nat.zero_add] at hm2
                  rw [hm2] at hm1
                  have h2' : qsum'[o]! = expQsum.toList[o]! := congrArg Prod.snd hm1
                  rw [getElem!_pos qsum' o h1, ← array_getElem!_eq_toList expQsum o h2,
                      getElem!_pos expQsum o h2] at h2'
                  exact h2'
              rw [hI_orig, hcnt_eq, hqsum_eq]
        · rw [if_neg hct] at h; simp at h
      · rw [if_neg hfsort] at h; simp at h
    · rw [if_neg hrows] at h; simp at h
  · rw [if_neg hdims] at h; simp at h

private lemma shardLoopI_fuel_indep {α : Type} [Inhabited α] (codeFn : α → α → ℕ)
    (flags : Array α) (ws : Array ℤ) (vs : Array (Array ℤ)) (codes : Array ℕ) (hi : ℕ) :
    ∀ (f1 f2 i : ℕ) (cnt : Array ℕ) (qsum : Array ℤ),
      hi - i < f1 → hi - i < f2 →
      shardLoopI codeFn flags ws vs codes f1 i hi cnt qsum =
      shardLoopI codeFn flags ws vs codes f2 i hi cnt qsum := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ h1 _; omega
  | succ k1 ih =>
      intro f2 i cnt qsum h1 h2
      cases f2 with
      | zero => omega
      | succ k2 =>
          unfold shardLoopI
          by_cases hilt : i < hi
          · rw [if_pos hilt, if_pos hilt]
            cases hJ : shardLoopJ codeFn flags ws vs codes i (flags.size - i + 1) i cnt qsum with
            | none => rfl
            | some pJ =>
                dsimp only
                exact ih k2 (i + 1) pJ.1 pJ.2 (by omega) (by omega)
          · rw [if_neg hilt, if_neg hilt]

lemma shardLoopI_split {α : Type} [Inhabited α] (codeFn : α → α → ℕ) (flags : Array α)
    (ws : Array ℤ) (vs : Array (Array ℤ)) (codes : Array ℕ)
    (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (c0 c1 c2 : Array ℕ) (q0 q1 q2 : Array ℤ)
    (hf1 : shardLoopI codeFn flags ws vs codes (mid - lo + 1) lo mid c0 q0 = some (c1, q1))
    (hf2 : shardLoopI codeFn flags ws vs codes (hi - mid + 1) mid hi c1 q1 = some (c2, q2)) :
    shardLoopI codeFn flags ws vs codes (hi - lo + 1) lo hi c0 q0 = some (c2, q2) := by
  have hgen : ∀ (fuel1 fuel2 i : ℕ) (ci : Array ℕ) (qi : Array ℤ),
      i ≤ mid → mid - i < fuel1 → hi - i < fuel2 →
      shardLoopI codeFn flags ws vs codes fuel1 i mid ci qi = some (c1, q1) →
      shardLoopI codeFn flags ws vs codes fuel2 i hi ci qi = some (c2, q2) := by
    intro fuel1
    induction fuel1 with
    | zero => intros; omega
    | succ k1 ih =>
        intro fuel2 i ci qi him hk1 hk2 hs1
        cases fuel2 with
        | zero => omega
        | succ k2 =>
            by_cases hilt : i < mid
            · unfold shardLoopI at hs1 ⊢
              rw [if_pos hilt] at hs1
              rw [if_pos (by omega : i < hi)]
              cases hJ : shardLoopJ codeFn flags ws vs codes i (flags.size - i + 1) i ci qi with
              | none => rw [hJ] at hs1; simp at hs1
              | some pJ =>
                  rw [hJ] at hs1
                  dsimp only at hs1 ⊢
                  exact ih k2 (i + 1) pJ.1 pJ.2 (by omega) (by omega) (by omega) hs1
            · have hieq : i = mid := by omega
              subst hieq
              unfold shardLoopI at hs1
              rw [if_neg (Nat.lt_irrefl _)] at hs1
              injection hs1 with hpair
              rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
              rw [shardLoopI_fuel_indep codeFn flags ws vs codes hi (k2 + 1) (hi - i + 1) i ci qi hk2 (by omega)]
              exact hf2
  exact hgen (mid - lo + 1) (hi - lo + 1) lo c0 q0 h1 (by omega) (by omega) hf1

lemma checkShardAcc_of_shardLoopI {α : Type} [Inhabited α] (codeFn : α → α → ℕ)
    (flags : Array α) (ws : Array ℤ) (vs : Array (Array ℤ)) (codes : Array ℕ)
    (lo hi : ℕ) (expCnt : Array ℕ) (expQsum : Array ℤ)
    (h : shardLoopI codeFn flags ws vs codes (hi - lo + 1) lo hi
        (Array.replicate codes.size 0) (Array.replicate codes.size 0) = some (expCnt, expQsum)) :
    checkShardAcc codeFn flags ws vs codes lo hi expCnt expQsum = true := by
  unfold checkShardAcc
  dsimp only
  rw [h]
  simp

lemma checkShardAcc_of_fast {α : Type} [Inhabited α] (codeFn : α → α → ℕ) (flags : Array α)
    (ws : Array ℤ) (vs : Array (Array ℤ)) (codes : Array ℕ)
    (lo hi : ℕ) (expCnt : Array ℕ) (expQsum : Array ℤ)
    (h : checkShardStepFast codeFn flags ws vs codes lo hi
        (Array.replicate codes.size 0) (Array.replicate codes.size 0) expCnt expQsum = true) :
    checkShardAcc codeFn flags ws vs codes lo hi expCnt expQsum = true :=
  checkShardAcc_of_shardLoopI codeFn flags ws vs codes lo hi expCnt expQsum
    (checkShardStep_of_fast codeFn flags ws vs codes lo hi
      (Array.replicate codes.size 0) (Array.replicate codes.size 0) expCnt expQsum h)

end Erdos811
