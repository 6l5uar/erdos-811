import Erdos811.K5MinusP4FastList
import Erdos811.K5MinusP4FlatCanon

namespace Erdos811

/-- Balanced binary search tree mapping canonical orbit codes (`ℕ`) to `qint` (`ℤ`). -/
inductive QTree : Type where
  | leaf : QTree
  | node : ℕ → ℤ → QTree → QTree → QTree

/-- $O(\log N)$ kernel-fast lookup returning `0` when key is absent. -/
def QTree.lookup : QTree → ℕ → ℤ
  | .leaf, _ => 0
  | .node k v l r, x =>
      if x < k then l.lookup x
      else if k < x then r.lookup x
      else v

def QTree.toListAux : QTree → List (ℕ × ℤ) → List (ℕ × ℤ)
  | .leaf, acc => acc
  | .node k v l r, acc => l.toListAux ((k, v) :: r.toListAux acc)

def QTree.toList (t : QTree) : List (ℕ × ℤ) := t.toListAux []

private lemma QTree.toListAux_eq (t : QTree) (acc : List (ℕ × ℤ)) :
    t.toListAux acc = t.toList ++ acc := by
  unfold QTree.toList
  induction t generalizing acc with
  | leaf => rfl
  | node k v l r ihl ihr =>
      simp only [QTree.toListAux]
      rw [ihl ((k, v) :: r.toListAux acc), ihl ((k, v) :: r.toListAux []),
          ihr acc, ihr []]
      simp [List.append_assoc]

private lemma QTree.toList_node (k : ℕ) (v : ℤ) (l r : QTree) :
    (QTree.node k v l r).toList = l.toList ++ (k, v) :: r.toList := by
  unfold QTree.toList
  simp only [QTree.toListAux]
  rw [QTree.toListAux_eq l ((k, v) :: r.toListAux []), QTree.toListAux_eq r []]
  rfl

private def findVal (x : ℕ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (k, v) :: t => if k == x then v else findVal x t

private lemma findVal_append_left_ne {x : ℕ} {a b : List (ℕ × ℤ)}
    (ha : ∀ p ∈ a, p.1 ≠ x) : findVal x (a ++ b) = findVal x b := by
  induction a with
  | nil => rfl
  | cons p t ih =>
      rcases p with ⟨k, v⟩
      have hk : k ≠ x := ha (k, v) (by simp)
      simp only [List.cons_append, findVal, beq_iff_eq, if_neg hk]
      exact ih (fun q hq => ha q (by simp [hq]))

private lemma findVal_append_right_ne {x : ℕ} {a b : List (ℕ × ℤ)}
    (hb : ∀ p ∈ b, p.1 ≠ x) : findVal x (a ++ b) = findVal x a := by
  induction a with
  | nil =>
      induction b with
      | nil => rfl
      | cons p t ih =>
          rcases p with ⟨k, v⟩
          have hk : k ≠ x := hb (k, v) (by simp)
          simp only [List.nil_append, findVal, beq_iff_eq, if_neg hk] at ih ⊢
          exact ih (fun q hq => hb q (by simp [hq]))
  | cons p t ih =>
      rcases p with ⟨k, v⟩
      simp only [List.cons_append, findVal]
      split_ifs <;> simp [ih]

private lemma getElem!_append_left {α : Type} [Inhabited α] (a b : List α) {i : ℕ}
    (hi : i < a.length) : (a ++ b)[i]! = a[i]! := by
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos a i hi, List.getElem_append_left hi]

private lemma getElem!_append_right {α : Type} [Inhabited α] (a b : List α) {i : ℕ}
    (hi1 : a.length ≤ i) (hi2 : i < a.length + b.length) :
    (a ++ b)[i]! = b[i - a.length]! := by
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos b (i - a.length) (by omega),
      List.getElem_append_right hi1]

private lemma QTree.lookup_eq_findVal (t : QTree)
    (hmono : ∀ i j, i < j → j < t.toList.length → t.toList[i]!.1 < t.toList[j]!.1)
    (x : ℕ) : t.lookup x = findVal x t.toList := by
  induction t with
  | leaf => rfl
  | node k v l r ihl ihr =>
      have hnd : (QTree.node k v l r).toList = l.toList ++ (k, v) :: r.toList := QTree.toList_node k v l r
      rw [hnd] at hmono ⊢
      have hnL : l.toList.length < (l.toList ++ (k, v) :: r.toList).length := by simp
      have hL_lt : ∀ p ∈ l.toList, p.1 < k := by
        intro p hp
        obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp
        have hm := hmono i l.toList.length hi hnL
        rw [getElem!_append_left l.toList ((k, v) :: r.toList) hi,
            getElem!_pos l.toList i hi, hpi,
            getElem!_append_right l.toList ((k, v) :: r.toList) (le_refl _) (by simp only [List.length_append] at hnL; exact hnL),
            Nat.sub_self] at hm
        simpa using hm
      have hR_gt : ∀ p ∈ r.toList, k < p.1 := by
        intro p hp
        obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp hp
        have hj' : l.toList.length + 1 + j < (l.toList ++ (k, v) :: r.toList).length := by simp; omega
        have hm := hmono l.toList.length (l.toList.length + 1 + j) (by omega) hj'
        rw [getElem!_append_right l.toList ((k, v) :: r.toList) (le_refl _) (by simp only [List.length_append] at hnL; exact hnL), Nat.sub_self,
            getElem!_append_right l.toList ((k, v) :: r.toList) (by omega) (by simp only [List.length_append] at hj'; exact hj')] at hm
        have hidx : l.toList.length + 1 + j - l.toList.length = j + 1 := by omega
        rw [hidx] at hm
        have hrget : ((k, v) :: r.toList)[j + 1]! = r.toList[j]! := by
          rw [getElem!_pos ((k, v) :: r.toList) (j + 1) (by simp; omega),
              getElem!_pos r.toList j hj]
          rfl
        rw [hrget, getElem!_pos r.toList j hj, hpj] at hm
        simpa using hm
      have hmonoL : ∀ i j, i < j → j < l.toList.length → l.toList[i]!.1 < l.toList[j]!.1 := by
        intro i j hij hj
        have hm := hmono i j hij (by simp; omega)
        rwa [getElem!_append_left l.toList _ (by omega), getElem!_append_left l.toList _ hj] at hm
      have hmonoR : ∀ i j, i < j → j < r.toList.length → r.toList[i]!.1 < r.toList[j]!.1 := by
        intro i j hij hj
        have hj' : l.toList.length + 1 + j < (l.toList ++ (k, v) :: r.toList).length := by simp; omega
        have hm := hmono (l.toList.length + 1 + i) (l.toList.length + 1 + j) (by omega) hj'
        rw [getElem!_append_right l.toList _ (by omega) (by simp; omega),
            getElem!_append_right l.toList _ (by omega) (by simpa [List.length_append] using hj')] at hm
        have hi1 : l.toList.length + 1 + i - l.toList.length = i + 1 := by omega
        have hj1 : l.toList.length + 1 + j - l.toList.length = j + 1 := by omega
        rw [hi1, hj1] at hm
        have hri : ((k, v) :: r.toList)[i + 1]! = r.toList[i]! := by
          rw [getElem!_pos _ (i + 1) (by simp; omega), getElem!_pos _ i (by omega)]; rfl
        have hrj : ((k, v) :: r.toList)[j + 1]! = r.toList[j]! := by
          rw [getElem!_pos _ (j + 1) (by simp; omega), getElem!_pos _ j hj]; rfl
        rwa [hri, hrj] at hm
      simp only [QTree.lookup]
      by_cases hxk : x < k
      · rw [if_pos hxk, ihl hmonoL]
        symm
        apply findVal_append_right_ne
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hpr
        · omega
        · have := hR_gt p hpr; omega
      · rw [if_neg hxk]
        by_cases hkx : k < x
        · rw [if_pos hkx, ihr hmonoR]
          have hneL : ∀ p ∈ l.toList, p.1 ≠ x := fun p hp => by have := hL_lt p hp; omega
          symm
          rw [findVal_append_left_ne hneL]
          simp only [findVal, beq_iff_eq, if_neg (by omega : k ≠ x)]
        · rw [if_neg hkx]
          have heq : x = k := by omega
          subst heq
          have hneL : ∀ p ∈ l.toList, p.1 ≠ x := fun p hp => by have := hL_lt p hp; omega
          symm
          rw [findVal_append_left_ne hneL]
          simp [findVal]

private lemma bsearchFuel_none {codes : Array ℕ} (hsort : checkSorted codes = true) (x : ℕ) :
    ∀ fuel lo hi, lo ≤ hi → hi ≤ codes.size → hi - lo ≤ fuel →
      bsearchFuel codes x fuel lo hi = none →
      ∀ i, lo ≤ i → i < hi → codes[i]! ≠ x := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hlt _ i hi1 hi2; omega
  | succ k ih =>
      intro lo hi hlo hhi hlt hbs i hi1 hi2
      unfold bsearchFuel at hbs
      by_cases hlt_lh : lo < hi
      · rw [if_pos hlt_lh] at hbs
        dsimp only at hbs
        set mid := (lo + hi) / 2
        have hmid_lo : lo ≤ mid := by omega
        have hmid_hi : mid < hi := by omega
        split_ifs at hbs with h1 h2
        · by_cases him : i < mid
          · exact ih lo mid hmid_lo (by omega) (by omega) hbs i hi1 him
          · have hle : codes[mid]! ≤ codes[i]! := by
              rcases Nat.eq_or_lt_of_le (by omega : mid ≤ i) with rfl | hgt
              · exact le_refl _
              · exact le_of_lt (strictMono_of_checkSorted hsort mid i hgt (by omega))
            omega
        · by_cases him : mid < i
          · exact ih (mid + 1) hi (by omega) hhi (by omega) hbs i him hi2
          · have hle : codes[i]! ≤ codes[mid]! := by
              rcases Nat.eq_or_lt_of_le (by omega : i ≤ mid) with rfl | hlti
              · exact le_refl _
              · exact le_of_lt (strictMono_of_checkSorted hsort i mid hlti (by omega))
            omega
      · omega

private lemma findVal_zip_none {x : ℕ} :
    ∀ (l1 : List ℕ) (l2 : List ℤ), l1.length = l2.length →
      (∀ i, i < l1.length → l1[i]! ≠ x) → findVal x (l1.zip l2) = 0
  | [], _, _, _ => rfl
  | _ :: _, [], h, _ => by simp at h
  | a :: t1, _ :: t2, h, hall => by
      have ha : a ≠ x := by simpa using hall 0 (by simp)
      simp only [List.zip_cons_cons, findVal, beq_iff_eq, if_neg ha]
      exact findVal_zip_none t1 t2 (by simpa using h) (fun i hi => by simpa using hall (i + 1) (by simp; omega))

private lemma findVal_zip_some {x : ℕ} :
    ∀ (l1 : List ℕ) (l2 : List ℤ) (i : ℕ), l1.length = l2.length →
      i < l1.length → l1[i]! = x → (∀ j, j < i → l1[j]! ≠ x) →
      findVal x (l1.zip l2) = l2[i]!
  | [], _, _, _, hi, _, _ => by simp at hi
  | _ :: _, [], _, h, _, _, _ => by simp at h
  | a :: t1, b :: t2, 0, _, _, hx, _ => by
      have ha : a = x := by simpa using hx
      simp [findVal, ha]
  | a :: t1, _ :: t2, k + 1, h, hi, hx, hlt => by
      have ha : a ≠ x := by simpa using hlt 0 (by omega)
      simp only [List.zip_cons_cons, findVal, beq_iff_eq, if_neg ha]
      have hres := findVal_zip_some t1 t2 k (by simpa using h) (by simp at hi; omega)
        (by simpa using hx) (fun j hj => by simpa using hlt (j + 1) (by omega))
      simpa using hres

lemma QTree.lookup_eq_lookupQInt (codes : Array ℕ) (qint : Array ℤ) (t : QTree)
    (hsort : checkSorted codes = true) (hsz : codes.size = qint.size)
    (heq : (t.toList == codes.toList.zip qint.toList) = true) :
    ∀ x, t.lookup x = lookupQInt codes qint x := by
  have ht : t.toList = codes.toList.zip qint.toList := beq_iff_eq.mp heq
  have hlen : codes.toList.length = qint.toList.length := by simpa only [Array.length_toList] using hsz
  have hmonoT : ∀ i j, i < j → j < t.toList.length → t.toList[i]!.1 < t.toList[j]!.1 := by
    intro i j hij hj
    rw [ht] at hj ⊢
    have hjc : j < codes.size := by
      rw [List.length_zip, hlen, min_self, Array.length_toList] at hj; exact hsz ▸ hj
    have hic : i < codes.size := by omega
    have hzipi : (codes.toList.zip qint.toList)[i]!.1 = codes[i]! := by
      rw [getElem!_pos _ i (by rw [List.length_zip, Array.length_toList, Array.length_toList, hsz, min_self]; exact hsz ▸ hic),
          List.getElem_zip, getElem!_pos codes i hic, Array.getElem_toList]
    have hzipj : (codes.toList.zip qint.toList)[j]!.1 = codes[j]! := by
      rw [getElem!_pos _ j (by rw [List.length_zip, Array.length_toList, Array.length_toList, hsz, min_self]; exact hsz ▸ hjc),
          List.getElem_zip, getElem!_pos codes j hjc, Array.getElem_toList]
    rw [hzipi, hzipj]
    exact strictMono_of_checkSorted hsort i j hij hjc
  intro x
  rw [QTree.lookup_eq_findVal t hmonoT x, ht]
  unfold lookupQInt
  cases hbs : bsearchIdx codes x with
  | none =>
      have hnone := bsearchFuel_none hsort x codes.size 0 codes.size (Nat.zero_le _) (le_refl _) (le_refl _) hbs
      refine findVal_zip_none codes.toList qint.toList hlen (fun i hi => ?_)
      have hi' : i < codes.size := by simpa only [Array.length_toList] using hi
      rw [getElem!_pos codes.toList i hi, Array.getElem_toList, ← getElem!_pos codes i hi']
      exact hnone i (Nat.zero_le _) hi'
  | some idx =>
      obtain ⟨hidx, heqx⟩ := bsearchIdx_some_eq hbs
      subst heqx
      have hidx_l : idx < codes.toList.length := by rw [Array.length_toList]; exact hidx
      have hidx_q : idx < qint.toList.length := by rw [← hlen]; exact hidx_l
      have hfind := findVal_zip_some codes.toList qint.toList idx hlen hidx_l
        (by rw [getElem!_pos codes.toList idx hidx_l, Array.getElem_toList, ← getElem!_pos codes idx hidx])
        (fun j hj => by
          have hj' : j < codes.size := by omega
          have hj_l : j < codes.toList.length := by rw [Array.length_toList]; exact hj'
          rw [getElem!_pos codes.toList j hj_l, Array.getElem_toList, ← getElem!_pos codes j hj']
          exact ne_of_lt (strictMono_of_checkSorted hsort j idx hj hidx))
      rw [hfind, getElem!_pos qint.toList idx hidx_q, Array.getElem_toList,
          ← getElem!_pos qint idx (hsz ▸ hidx)]

/-- `QTree`-backed `evalV1Pat5`. -/
def evalV1Pat5Tree (m : ℕ) (hm : 0 < m) (t : QTree) (p : Pat5) : ℤ × ℤ × ℤ :=
  let s15 := (v1Splits15.map fun (v, a1, b1, a2, b2) =>
    t.lookup (canonV1Flat (v1FlagOf hm p v a1 b1, v1FlagOf hm p v a2 b2))).sum
  let s60 := (v1Pairs60.map fun (v, x, y, z) =>
    t.lookup (canonV1Flat (v1FlagOf hm p v x y, v1FlagOf hm p v x z))).sum
  let s30 := (v1Tris30.map fun (v, x, y) =>
    t.lookup (canonV1Flat (v1FlagOf hm p v x y, v1FlagOf hm p v x y))).sum
  (s15, s60, s30)

/-- `QTree`-backed `evalV3Pat5`. -/
def evalV3Pat5Tree (m : ℕ) (_hm : 0 < m)
    (tMono tBi tRain : QTree) (p : Pat5) : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  let step := fun (acc : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) =>
    let (u0, u1, u2, v3, v4) := t
    let c01 := p.edge u0 u1 % m
    let c02 := p.edge u0 u2 % m
    let c12 := p.edge u1 u2 % m
    if c01 == c02 && c02 == c12 then
      let mp := mapMonoNat c01
      let a0 := mp (p.edge v3 u0 % m); let a1 := mp (p.edge v3 u1 % m); let a2 := mp (p.edge v3 u2 % m)
      let b0 := mp (p.edge v4 u0 % m); let b1 := mp (p.edge v4 u1 % m); let b2 := mp (p.edge v4 u2 % m)
      let ds5 := tMono.lookup (canonV3FlatN 0 m a0 a1 a2 b0 b1 b2)
      let dd4 := tMono.lookup (canonV3FlatN 0 m a0 a1 a2 a0 a1 a2) +
                 tMono.lookup (canonV3FlatN 0 m b0 b1 b2 b0 b1 b2)
      ((acc.1.1 + ds5, acc.1.2 + dd4), acc.2)
    else if c01 == c02 || c01 == c12 || c02 == c12 then
      let (x0, x1, x2, ceq, cdiff) :=
        if c01 == c02 then (u1, u2, u0, c01, c12)
        else if c01 == c12 then (u0, u2, u1, c01, c02)
        else (u0, u1, u2, c02, c01)
      let mp := mapBiNat ceq cdiff
      let a0 := mp (p.edge v3 x0 % m); let a1 := mp (p.edge v3 x1 % m); let a2 := mp (p.edge v3 x2 % m)
      let b0 := mp (p.edge v4 x0 % m); let b1 := mp (p.edge v4 x1 % m); let b2 := mp (p.edge v4 x2 % m)
      let ds5 := tBi.lookup (canonV3FlatN 1 m a0 a1 a2 b0 b1 b2)
      let dd4 := tBi.lookup (canonV3FlatN 1 m a0 a1 a2 a0 a1 a2) +
                 tBi.lookup (canonV3FlatN 1 m b0 b1 b2 b0 b1 b2)
      (acc.1, (acc.2.1.1 + ds5, acc.2.1.2 + dd4), acc.2.2)
    else
      let mp := mapRainNat c01 c02 c12
      let a0 := mp (p.edge v3 u0 % m); let a1 := mp (p.edge v3 u1 % m); let a2 := mp (p.edge v3 u2 % m)
      let b0 := mp (p.edge v4 u0 % m); let b1 := mp (p.edge v4 u1 % m); let b2 := mp (p.edge v4 u2 % m)
      let ds5 := tRain.lookup (canonV3FlatN 2 m a0 a1 a2 b0 b1 b2)
      let dd4 := tRain.lookup (canonV3FlatN 2 m a0 a1 a2 a0 a1 a2) +
                 tRain.lookup (canonV3FlatN 2 m b0 b1 b2 b0 b1 b2)
      (acc.1, acc.2.1, (acc.2.2.1 + ds5, acc.2.2.2 + dd4))
  triList10.foldl step ((0, 0), (0, 0), (0, 0))

/-- `QTree`-backed `checkOrbitK5P4`. -/
def checkOrbitK5P4Tree (yRow : YRowFn)
    (tV1 tM tB tR : QTree) (p : Pat5) : Bool :=
  if patHasK5MinusP4Bool p then true
  else
    let (s15, s60, s30) := evalV1Pat5Tree 7 (by decide) tV1 p
    let ((s5_m, d4_m), (s5_b, d4_b), (s5_r, d4_r)) :=
      evalV3Pat5Tree 7 (by decide) tM tB tR p
    let (balA20, balB20) := balAB20Fast 7 yRow p
    let s5_tot : ℤ := 2 * s15 + 12 * s5_m + 4 * s5_b + 12 * s5_r
    let d4_tot : ℤ := 2 * s60 + 6 * d4_m + 2 * d4_b + 6 * d4_r
    let c0 : ℤ := 6 * balA20 + s5_tot + 1209600000000000000 * (10 - 2500 * (monoCount10 p : ℤ))
    let e1 : ℤ := -6 * balB20 + d4_tot
    let e2 : ℤ := s30
    decide (c0 ≤ -1830459165418080000 ∧ e1 ≤ 18157650094080000000000 ∧ e2 ≤ 318380037449190624000)

lemma checkOrbitK5P4_eq_tree (yRow : YRowFn)
    (codesV1 : Array ℕ) (qintV1 : Array ℤ) (tV1 : QTree)
    (hV1 : ∀ x, tV1.lookup x = lookupQInt codesV1 qintV1 x)
    (codesM : Array ℕ) (qintM : Array ℤ) (tM : QTree)
    (hM : ∀ x, tM.lookup x = lookupQInt codesM qintM x)
    (codesB : Array ℕ) (qintB : Array ℤ) (tB : QTree)
    (hB : ∀ x, tB.lookup x = lookupQInt codesB qintB x)
    (codesR : Array ℕ) (qintR : Array ℤ) (tR : QTree)
    (hR : ∀ x, tR.lookup x = lookupQInt codesR qintR x)
    (p : Pat5) :
    checkOrbitK5P4 yRow codesV1 qintV1 codesM qintM codesB qintB codesR qintR p =
      checkOrbitK5P4Tree yRow tV1 tM tB tR p := by
  have hv1' : evalV1Pat5 7 (by decide) codesV1 qintV1 p = evalV1Pat5Tree 7 (by decide) tV1 p := by
    unfold evalV1Pat5 evalV1Pat5Tree
    have f1 : ∀ x, lookupQInt codesV1 qintV1 x = tV1.lookup x := fun x => (hV1 x).symm
    simp only [f1, canonV1Flat_eq]
  have hv3' : evalV3Pat5 7 (by decide) codesM qintM codesB qintB codesR qintR p =
      evalV3Pat5Tree 7 (by decide) tM tB tR p := by
    unfold evalV3Pat5 evalV3Pat5Tree
    have fm : ∀ x, lookupQInt codesM qintM x = tM.lookup x := fun x => (hM x).symm
    have fb : ∀ x, lookupQInt codesB qintB x = tB.lookup x := fun x => (hB x).symm
    have fr : ∀ x, lookupQInt codesR qintR x = tR.lookup x := fun x => (hR x).symm
    simp only [fm, fb, fr, canonV3FlatN_eq]
  unfold checkOrbitK5P4 checkOrbitK5P4Tree
  rw [hv1', hv3']

end Erdos811
