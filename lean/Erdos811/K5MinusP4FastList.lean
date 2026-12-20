import Erdos811.K5MinusP4OrbitsBridge

namespace Erdos811

private lemma list_getElem!_eq_arr {α : Type} [Inhabited α] (a : Array α) (i : ℕ)
    (hi : i < a.size) : a.toList[i]! = a[i]! := by
  have hi' : i < a.toList.length := by simpa only [Array.length_toList] using hi
  rw [getElem!_pos a.toList i hi', getElem!_pos a i hi]
  exact (Array.getElem_toList (h := hi')).symm

/-- Fast $O(N)$ list-based strict monotonicity check for kernel `decide +kernel`. -/
def checkListSorted : List ℕ → Bool
  | a :: b :: t => (a < b) && checkListSorted (b :: t)
  | _ => true

private lemma checkListSorted_idx {l : List ℕ} (h : checkListSorted l = true) :
    ∀ i, i + 1 < l.length → l[i]! < l[i + 1]! := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a t ih =>
      cases t with
      | nil => intro i hi; simp at hi
      | cons b t' =>
          simp only [checkListSorted, Bool.and_eq_true, decide_eq_true_eq] at h
          intro i hi
          cases i with
          | zero => simpa using h.1
          | succ k =>
              have hi' : k + 1 < (b :: t').length := by simpa using hi
              simpa using ih h.2 k hi'

private lemma checkSortedAux_of_all {codes : Array ℕ}
    (hall : ∀ i, i < codes.size - 1 → codes[i]! < codes[i + 1]!) :
    ∀ n, n ≤ codes.size - 1 → checkSortedAux codes n = true := by
  intro n hn
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [checkSortedAux, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hall k (by omega), ih (by omega)⟩

/-- Bridges the $O(N)$ list check to `checkSorted` without $O(N^2)$ kernel array indexing. -/
lemma checkSorted_of_toList (codes : Array ℕ)
    (h : checkListSorted codes.toList = true) : checkSorted codes = true := by
  unfold checkSorted
  split_ifs with hle
  · rfl
  · refine checkSortedAux_of_all (fun i hi => ?_) (codes.size - 1) (le_refl _)
    have hlt : i + 1 < codes.toList.length := by rw [Array.length_toList]; omega
    have h1 := checkListSorted_idx h i hlt
    rw [list_getElem!_eq_arr codes i (by omega),
        list_getElem!_eq_arr codes (i + 1) (by omega)] at h1
    exact h1

/-- Fast $O(N)$ list-based `checkQIntScale` check. -/
def checkListQIntScale (L_all : ℕ) : List ℕ → List ℤ → List ℤ → Bool
  | s :: ss, qn :: qns, qi :: qis =>
      (0 < s) && (s ∣ L_all) && (qi == ((L_all / s : ℕ) : ℤ) * qn) &&
      checkListQIntScale L_all ss qns qis
  | [], [], [] => true
  | _, _, _ => false

private lemma checkListQIntScale_spec {L_all : ℕ} :
    ∀ (l1 : List ℕ) (l2 l3 : List ℤ),
      checkListQIntScale L_all l1 l2 l3 = true →
      l1.length = l2.length ∧ l1.length = l3.length ∧
      ∀ o, o < l1.length →
        0 < l1[o]! ∧ l1[o]! ∣ L_all ∧ l3[o]! = ((L_all / l1[o]! : ℕ) : ℤ) * l2[o]!
  | [], [], [], _ => ⟨rfl, rfl, fun _ h => by simp at h⟩
  | _ :: _, [], _, h => by simp [checkListQIntScale] at h
  | _ :: _, _ :: _, [], h => by simp [checkListQIntScale] at h
  | [], _ :: _, _, h => by simp [checkListQIntScale] at h
  | [], _, _ :: _, h => by simp [checkListQIntScale] at h
  | s :: ss, qn :: qns, qi :: qis, h => by
      simp only [checkListQIntScale, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨hl12, hl13, htail⟩ := checkListQIntScale_spec ss qns qis h.2
      refine ⟨by simp [hl12], by simp [hl13], fun o ho => ?_⟩
      cases o with
      | zero => exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
      | succ k =>
          have hk : k < ss.length := by simpa using ho
          exact htail k hk

lemma checkQIntScale_of_toList (L_all : ℕ) (sizes : Array ℕ) (qnum qint : Array ℤ)
    (h : checkListQIntScale L_all sizes.toList qnum.toList qint.toList = true) :
    checkQIntScale L_all sizes qnum qint = true := by
  obtain ⟨h12, h13, hall⟩ := checkListQIntScale_spec sizes.toList qnum.toList qint.toList h
  have hs12 : sizes.size = qnum.size := by simpa only [Array.length_toList] using h12
  have hs13 : sizes.size = qint.size := by simpa only [Array.length_toList] using h13
  unfold checkQIntScale
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq]
  refine ⟨⟨hs12, hs13⟩, fun o ho => ?_⟩
  have hao := hall o (by rw [Array.length_toList]; exact ho)
  rw [list_getElem!_eq_arr sizes o ho,
      list_getElem!_eq_arr qint o (hs13 ▸ ho),
      list_getElem!_eq_arr qnum o (hs12 ▸ ho)] at hao
  exact ⟨⟨hao.1, hao.2.1⟩, hao.2.2⟩

/-- Fast $O(N)$ list-based shard total sum check. -/
def zipAddNat : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => (x + y) :: zipAddNat xs ys
  | xs, [] => xs
  | [], ys => ys

def zipAddInt : List ℤ → List ℤ → List ℤ
  | x :: xs, y :: ys => (x + y) :: zipAddInt xs ys
  | xs, [] => xs
  | [], ys => ys

def checkListShardsTotal (cnts : List (Array ℕ)) (qsums : List (Array ℤ))
    (sizes : Array ℕ) (qnum : Array ℤ) : Bool :=
  let n := sizes.size
  (qnum.size == n) &&
  (cnts.all fun a => a.size == n) &&
  (qsums.all fun a => a.size == n) &&
  (cnts.foldl (fun acc a => zipAddNat acc a.toList) (List.replicate n 0) == sizes.toList) &&
  (qsums.foldl (fun acc a => zipAddInt acc a.toList) (List.replicate n 0) == qnum.toList)

private lemma zipAddNat_len {l1 l2 : List ℕ} (h : l1.length = l2.length) :
    (zipAddNat l1 l2).length = l1.length := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp_all [zipAddNat]
  | cons a t ih =>
      cases l2 with
      | nil => simp at h
      | cons b s => simp [zipAddNat, ih (by simpa using h)]

private lemma zipAddNat_get {l1 l2 : List ℕ} (h : l1.length = l2.length) :
    ∀ o, o < l1.length → (zipAddNat l1 l2)[o]! = l1[o]! + l2[o]! := by
  induction l1 generalizing l2 with
  | nil => intro o ho; simp at ho
  | cons a t ih =>
      cases l2 with
      | nil => simp at h
      | cons b s =>
          intro o ho
          cases o with
          | zero => simp [zipAddNat]
          | succ k => simpa [zipAddNat] using ih (by simpa using h) k (by simpa using ho)

private lemma zipAddInt_len {l1 l2 : List ℤ} (h : l1.length = l2.length) :
    (zipAddInt l1 l2).length = l1.length := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp_all [zipAddInt]
  | cons a t ih =>
      cases l2 with
      | nil => simp at h
      | cons b s => simp [zipAddInt, ih (by simpa using h)]

private lemma zipAddInt_get {l1 l2 : List ℤ} (h : l1.length = l2.length) :
    ∀ o, o < l1.length → (zipAddInt l1 l2)[o]! = l1[o]! + l2[o]! := by
  induction l1 generalizing l2 with
  | nil => intro o ho; simp at ho
  | cons a t ih =>
      cases l2 with
      | nil => simp at h
      | cons b s =>
          intro o ho
          cases o with
          | zero => simp [zipAddInt]
          | succ k => simpa [zipAddInt] using ih (by simpa using h) k (by simpa using ho)

private lemma foldl_zipAddNat_spec (n : ℕ) (l : List (Array ℕ))
    (hl : ∀ a ∈ l, a.size = n) (init : List ℕ) (hi : init.length = n) :
    (l.foldl (fun acc a => zipAddNat acc a.toList) init).length = n ∧
    ∀ o, o < n → (l.foldl (fun acc a => zipAddNat acc a.toList) init)[o]! =
      l.foldl (fun acc a => acc + a[o]!) init[o]! := by
  induction l generalizing init with
  | nil => exact ⟨hi, fun _ _ => rfl⟩
  | cons a t ih =>
      have ha_sz : a.size = n := hl a (by simp)
      have ha : a.toList.length = n := by rw [Array.length_toList]; exact ha_sz
      have hlen : (zipAddNat init a.toList).length = n := by rw [zipAddNat_len (hi.trans ha.symm), hi]
      have hsub := ih (fun x hx => hl x (by simp [hx])) (zipAddNat init a.toList) hlen
      refine ⟨hsub.1, fun o ho => ?_⟩
      simp only [List.foldl_cons]
      rw [hsub.2 o ho, zipAddNat_get (hi.trans ha.symm) o (hi ▸ ho),
          list_getElem!_eq_arr a o (ha_sz.symm ▸ ho)]

private lemma foldl_zipAddInt_spec (n : ℕ) (l : List (Array ℤ))
    (hl : ∀ a ∈ l, a.size = n) (init : List ℤ) (hi : init.length = n) :
    (l.foldl (fun acc a => zipAddInt acc a.toList) init).length = n ∧
    ∀ o, o < n → (l.foldl (fun acc a => zipAddInt acc a.toList) init)[o]! =
      l.foldl (fun acc a => acc + a[o]!) init[o]! := by
  induction l generalizing init with
  | nil => exact ⟨hi, fun _ _ => rfl⟩
  | cons a t ih =>
      have ha_sz : a.size = n := hl a (by simp)
      have ha : a.toList.length = n := by rw [Array.length_toList]; exact ha_sz
      have hlen : (zipAddInt init a.toList).length = n := by rw [zipAddInt_len (hi.trans ha.symm), hi]
      have hsub := ih (fun x hx => hl x (by simp [hx])) (zipAddInt init a.toList) hlen
      refine ⟨hsub.1, fun o ho => ?_⟩
      simp only [List.foldl_cons]
      rw [hsub.2 o ho, zipAddInt_get (hi.trans ha.symm) o (hi ▸ ho),
          list_getElem!_eq_arr a o (ha_sz.symm ▸ ho)]

lemma checkShardsTotal_of_toList (cnts : List (Array ℕ)) (qsums : List (Array ℤ))
    (sizes : Array ℕ) (qnum : Array ℤ)
    (h : checkListShardsTotal cnts qsums sizes qnum = true) :
    checkShardsTotal cnts qsums sizes qnum = true := by
  unfold checkListShardsTotal at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hqsz, hcsz⟩, hqssz⟩, hceqs⟩, hqeqs⟩ := h
  have hcSpec := foldl_zipAddNat_spec sizes.size cnts hcsz (List.replicate sizes.size 0) (by simp)
  have hqSpec := foldl_zipAddInt_spec sizes.size qsums hqssz (List.replicate sizes.size 0) (by simp)
  unfold checkShardsTotal
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · apply Array.ext
    · simp only [List.size_toArray, List.length_map, List.length_range]
    · intro o ho1 ho2
      have hosz : o < sizes.size := ho2
      have hrep : (List.replicate sizes.size (0 : ℕ))[o]! = 0 := by
        rw [getElem!_pos (List.replicate sizes.size (0 : ℕ)) o (by simp [hosz])]
        exact List.getElem_replicate ..
      have hc := hcSpec.2 o hosz
      rw [hceqs, hrep, list_getElem!_eq_arr sizes o hosz] at hc
      rw [List.getElem_toArray, List.getElem_map, List.getElem_range, ← getElem!_pos sizes o ho2, hc]
  · apply Array.ext
    · simp only [List.size_toArray, List.length_map, List.length_range]; exact hqsz.symm
    · intro o ho1 ho2
      have hosz : o < sizes.size := by simpa only [List.size_toArray, List.length_map, List.length_range] using ho1
      have hrep : (List.replicate sizes.size (0 : ℤ))[o]! = 0 := by
        rw [getElem!_pos (List.replicate sizes.size (0 : ℤ)) o (by simp [hosz])]
        exact List.getElem_replicate ..
      have hq := hqSpec.2 o hosz
      rw [hqeqs, hrep, list_getElem!_eq_arr qnum o ho2] at hq
      rw [List.getElem_toArray, List.getElem_map, List.getElem_range, ← getElem!_pos qnum o ho2, hq]

end Erdos811
