import Erdos811.K23m6SOS3Core
import Erdos811.K23m6SOS3Sparse
import Erdos811.K23m6Birkhoff
import Erdos811.K23m6TutteBerge
import Erdos811.K23m6PatK23
import Erdos811.K23m6SOS3Data_0
import Erdos811.K23m6SOS3Snap_0
import Erdos811.K23m6SOS3Check_0
import Erdos811.K23m6SOS3Az_0_0
import Erdos811.K23m6SOS3Az_0_1
import Erdos811.K23m6SOS3Az_0_2
import Erdos811.K23m6SOS3Az_0_3
import Erdos811.K23m6SOS3Az_0_4
import Erdos811.K23m6SOS3Az_0_5
import Erdos811.K23m6SOS3Az_0_6
import Erdos811.K23m6SOS3Az_0_7
import Erdos811.K23m6SOS3Az_0_8
import Erdos811.K23m6SOS3Az_0_9
import Erdos811.K23m6SOS3Az_0_10
import Erdos811.K23m6SOS3Az_0_11
import Erdos811.K23m6SOS3F_0_0
import Erdos811.K23m6SOS3F_0_1
import Erdos811.K23m6SOS3F_0_2
import Erdos811.K23m6SOS3F_0_3
import Erdos811.K23m6SOS3F_0_4
import Erdos811.K23m6SOS3F_0_5
import Erdos811.K23m6SOS3F_0_6
import Erdos811.K23m6SOS3F_0_7
import Erdos811.K23m6SOS3Data_1
import Erdos811.K23m6SOS3Snap_1
import Erdos811.K23m6SOS3Check_1
import Erdos811.K23m6SOS3Az_1_0
import Erdos811.K23m6SOS3Az_1_1
import Erdos811.K23m6SOS3Az_1_2
import Erdos811.K23m6SOS3Az_1_3
import Erdos811.K23m6SOS3Az_1_4
import Erdos811.K23m6SOS3Az_1_5
import Erdos811.K23m6SOS3Az_1_6
import Erdos811.K23m6SOS3Az_1_7
import Erdos811.K23m6SOS3Az_1_8
import Erdos811.K23m6SOS3Az_1_9
import Erdos811.K23m6SOS3Az_1_10
import Erdos811.K23m6SOS3F_1_0
import Erdos811.K23m6SOS3F_1_1
import Erdos811.K23m6SOS3F_1_2
import Erdos811.K23m6SOS3F_1_3
import Erdos811.K23m6SOS3F_1_4
import Erdos811.K23m6SOS3F_1_5
import Erdos811.K23m6SOS3F_1_6
import Erdos811.K23m6SOS3F_1_7
import Erdos811.K23m6SOS3Data_2
import Erdos811.K23m6SOS3Snap_2
import Erdos811.K23m6SOS3Check_2
import Erdos811.K23m6SOS3Az_2_0
import Erdos811.K23m6SOS3Az_2_1
import Erdos811.K23m6SOS3Az_2_2
import Erdos811.K23m6SOS3Az_2_3
import Erdos811.K23m6SOS3Az_2_4
import Erdos811.K23m6SOS3Az_2_5
import Erdos811.K23m6SOS3Az_2_6
import Erdos811.K23m6SOS3Az_2_7
import Erdos811.K23m6SOS3Az_2_8
import Erdos811.K23m6SOS3Az_2_9
import Erdos811.K23m6SOS3Az_2_10
import Erdos811.K23m6SOS3Az_2_11
import Erdos811.K23m6SOS3Az_2_12
import Erdos811.K23m6SOS3F_2_0
import Erdos811.K23m6SOS3F_2_1
import Erdos811.K23m6SOS3F_2_2
import Erdos811.K23m6SOS3F_2_3
import Erdos811.K23m6SOS3F_2_4
import Erdos811.K23m6SOS3F_2_5
import Erdos811.K23m6SOS3F_2_6
import Erdos811.K23m6SOS3F_2_7
import Erdos811.K23m6SOS3F_2_8
import Erdos811.K23m6SOS3Data_3
import Erdos811.K23m6SOS3Snap_3
import Erdos811.K23m6SOS3Check_3
import Erdos811.K23m6SOS3Az_3_0
import Erdos811.K23m6SOS3Az_3_1
import Erdos811.K23m6SOS3Az_3_2
import Erdos811.K23m6SOS3Az_3_3
import Erdos811.K23m6SOS3Az_3_4
import Erdos811.K23m6SOS3Az_3_5
import Erdos811.K23m6SOS3Az_3_6
import Erdos811.K23m6SOS3Az_3_7
import Erdos811.K23m6SOS3Az_3_8
import Erdos811.K23m6SOS3F_3_0
import Erdos811.K23m6SOS3F_3_1
import Erdos811.K23m6SOS3F_3_2
import Erdos811.K23m6SOS3F_3_3
import Erdos811.K23m6SOS3F_3_4
import Erdos811.K23m6SOS3F_3_5

namespace Erdos811

set_option maxRecDepth 20000

/-! # Soundness of Sharded Pure-ℤ Putinar SOS3 Certificates for `m = 6` Tutte–Berge Masks -/

private lemma evalAzList_append {kp1 : Nat} (Z : Fin kp1 → Int)
    (a b : List (List (Nat × Int) × List (List Int))) :
    evalAzList Z (a ++ b) = evalAzList Z a + evalAzList Z b := by
  induction a with
  | nil => simp [evalAzList]
  | cons e rest ih =>
      rcases e with ⟨pe, qe⟩
      simp only [List.cons_append, evalAzList, ih]; ring

private lemma evalFList_append {kp1 : Nat} (Z : Fin kp1 → Int)
    (a b : List (List (Nat × Int) × List (Nat × Nat × Int))) :
    evalFList Z (a ++ b) = evalFList Z a + evalFList Z b := by
  induction a with
  | nil => simp [evalFList]
  | cons p rest ih =>
      rcases p with ⟨pi, t1i⟩
      simp only [List.cons_append, evalFList, ih]; ring

private lemma evalAzList_nonneg {kp1 : Nat} (Z : Fin kp1 → Int)
    (l : List (List (Nat × Int) × List (List Int)))
    (h : ∀ e ∈ l, 0 ≤ evalSparseDot Z e.1 ∧ 0 ≤ evalQRowsUpper Z 0 e.2) :
    0 ≤ evalAzList Z l := by
  induction l with
  | nil => simp [evalAzList]
  | cons e rest ih =>
      rcases e with ⟨pe, qe⟩
      have he := h (pe, qe) List.mem_cons_self
      have hr : ∀ q ∈ rest, 0 ≤ evalSparseDot Z q.1 ∧ 0 ≤ evalQRowsUpper Z 0 q.2 :=
        fun q hq => h q (List.mem_cons_of_mem _ hq)
      simp only [evalAzList]
      exact add_nonneg (mul_nonneg he.1 he.2) (ih hr)

private lemma evalAzList_zip_nonneg {kp1 : Nat} (Z : Fin kp1 → Int)
    (ps : List (List (Nat × Int))) (qs : List (List (List Int)))
    (hlen : ps.length = qs.length)
    (h : ∀ e, e < ps.length → 0 ≤ evalSparseDot Z ps[e]! ∧ 0 ≤ evalQRowsUpper Z 0 qs[e]!) :
    0 ≤ evalAzList Z (ps.zip qs) := by
  apply evalAzList_nonneg
  intro pr hpr
  rw [List.mem_iff_getElem] at hpr
  rcases hpr with ⟨e, he, rfl⟩
  have hep : e < ps.length := by rw [List.length_zip, hlen, min_self] at he; omega
  have heq : e < qs.length := by omega
  rw [List.getElem_zip]
  have h1 := h e hep
  rwa [getElem!_pos ps e hep, getElem!_pos qs e heq] at h1

private lemma list_take_drop_concat {α : Type*} (l : List α) (a b : Nat) :
    l.take a ++ (l.drop a).take b = l.take (a + b) := by
  rw [← List.take_append_drop a (l.take (a + b))]
  congr 1
  · rw [List.take_take, min_eq_left (by omega)]
  · rw [List.drop_take]; congr 1; omega

private lemma evalAzBatch_step {kp1 : Nat} (Z : Fin kp1 → Int)
    {mon3 : List (Nat × Nat × Nat)} (hmon : checkMon3Exact kp1 mon3 = true)
    (edges : List (List (Nat × Int) × List (List Int)))
    (hbounds : ∀ e ∈ edges,
      (∀ p ∈ e.1, p.1 < kp1) ∧ e.2.length ≤ kp1 ∧
      (∀ a (ha : a < e.2.length), a + (e.2[a]'ha).length ≤ kp1))
    (a b : Nat) (tIn tOut : List (Nat × Int))
    (hprev : evalMonTrie Z (ofSparse10 tIn) 0 mon3 = evalAzList Z (edges.take a))
    (hchk : checkAzBatch kp1 mon3.length ((edges.drop a).take b) tIn tOut = true) :
    evalMonTrie Z (ofSparse10 tOut) 0 mon3 = evalAzList Z (edges.take (a + b)) := by
  have hb : ∀ e ∈ (edges.drop a).take b, (∀ p ∈ e.1, p.1 < kp1) ∧ e.2.length ≤ kp1 ∧
      (∀ x (hx : x < e.2.length), x + (e.2[x]'hx).length ≤ kp1) :=
    fun e he => hbounds e (List.mem_of_mem_drop (List.mem_of_mem_take he))
  rw [evalMonTrie_of_checkAzBatch Z hmon _ hb tIn tOut hchk, hprev, ← evalAzList_append,
      list_take_drop_concat]

private lemma evalFBatch_step {kp1 : Nat} (Z : Fin kp1 → Int)
    {mon3 : List (Nat × Nat × Nat)} (hmon : checkMon3Exact kp1 mon3 = true)
    (pairs : List (List (Nat × Int) × List (Nat × Nat × Int)))
    (hbounds : ∀ pr ∈ pairs,
      (∀ p ∈ pr.1, p.1 < kp1) ∧ (∀ q ∈ pr.2, q.1 < kp1 ∧ q.2.1 < kp1))
    (a b : Nat) (tIn tOut : List (Nat × Int))
    (hprev : evalMonTrie Z (ofSparse10 tIn) 0 mon3 = evalFList Z (pairs.take a))
    (hchk : checkFBatch kp1 mon3.length ((pairs.drop a).take b) tIn tOut = true) :
    evalMonTrie Z (ofSparse10 tOut) 0 mon3 = evalFList Z (pairs.take (a + b)) := by
  have hb : ∀ pr ∈ (pairs.drop a).take b, (∀ p ∈ pr.1, p.1 < kp1) ∧ (∀ q ∈ pr.2, q.1 < kp1 ∧ q.2.1 < kp1) :=
    fun pr hpr => hbounds pr (List.mem_of_mem_drop (List.mem_of_mem_take hpr))
  rw [evalMonTrie_of_checkFBatch Z hmon _ hb tIn tOut hchk, hprev, ← evalFList_append,
      list_take_drop_concat]

private lemma evalFList_zip_eq_sum {kp1 : Nat} (Z : Fin kp1 → Int)
    (ps : List (List (Nat × Int))) (t1s : List (List (Nat × Nat × Int)))
    (hlen : ps.length = t1s.length) :
    evalFList Z (ps.zip t1s) =
      ∑ i ∈ Finset.range ps.length, evalSparseDot Z ps[i]! * evalT1List Z t1s[i]! := by
  have hgen : ∀ (a : List (List (Nat × Int))) (b : List (List (Nat × Nat × Int))),
      a.length = b.length →
      evalFList Z (a.zip b) = ∑ i ∈ Finset.range a.length, evalSparseDot Z a[i]! * evalT1List Z b[i]! := by
    intro a
    induction a with
    | nil => intro b hb; simp [evalFList]
    | cons pa ra ih =>
        intro b hb
        cases b with
        | nil => simp at hb
        | cons tb rb =>
            simp only [List.length_cons, Nat.succ.injEq] at hb
            simp only [List.zip_cons_cons, evalFList, List.length_cons, Finset.sum_range_succ']
            simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
            rw [ih rb hb]; ring
  exact hgen ps t1s hlen

private lemma evalQuadTrie_foldl_addProd {kp1 : Nat} (hkp1 : kp1 * kp1 ≤ 512) (Z : Fin kp1 → Int)
    (pRows : List (List (Nat × Int))) (hp : ∀ r ∈ pRows, ∀ p ∈ r, p.1 < kp1)
    (rows : List (Nat × List (Nat × Int)))
    (hrows : ∀ jr ∈ rows, jr.1 < pRows.length ∧ ∀ p ∈ jr.2, p.1 < kp1) :
    ∀ {t : BitTrie Int}, t.WF 9 →
      evalQuadTrie Z (rows.foldl (fun acc (j, row) => addProdToTrie9 kp1 pRows[j]! row acc) t) =
        evalQuadTrie Z t + (rows.map fun (j, row) => evalSparseDot Z pRows[j]! * evalSparseDot Z row).sum := by
  induction rows with
  | nil => intro t _; simp
  | cons jr rest ih =>
      rcases jr with ⟨j, row⟩
      intro t ht
      have hjr := hrows (j, row) List.mem_cons_self
      have hrest : ∀ q ∈ rest, q.1 < pRows.length ∧ ∀ p ∈ q.2, p.1 < kp1 :=
        fun q hq => hrows q (List.mem_cons_of_mem _ hq)
      have hpj : ∀ p ∈ pRows[j]!, p.1 < kp1 := by
        rw [getElem!_pos pRows j hjr.1]; exact hp _ (List.getElem_mem hjr.1)
      rw [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih hrest (wf_addProdToTrie9 kp1 pRows[j]! row ht)]
      rw [evalQuadTrie_addProdToTrie9 hkp1 Z pRows[j]! hpj row hjr.2 ht]
      ring

private lemma evalT1_eq_sum_of_t2 {kp1 d : Nat} (hkp1 : kp1 ≤ 32) (hkp1sq : kp1 * kp1 ≤ 512)
    (Z : Fin kp1 → Int) (wOf : Nat → Nat → Nat → Int)
    (pRows : List (List (Nat × Int))) (hd : pRows.length = d)
    (hp : ∀ r ∈ pRows, ∀ p ∈ r, p.1 < kp1)
    (i : Nat) (hi : i < d)
    (t2i : List (Nat × List (Nat × Int))) (t1i : List (Nat × Nat × Int))
    (hkeys : t2i.map Prod.fst = (List.range (d - i)).map (i + ·))
    (ht2b : ∀ jr ∈ t2i, ∀ p ∈ jr.2, p.1 < kp1)
    (ht1b : ∀ p ∈ t1i, p.1 < kp1 ∧ p.2.1 < kp1)
    (ht2 : t2i.all (fun (j, row) => checkSparse5Eq kp1 (accumT2Row d wOf pRows i j (pRows.drop j) j (zeroTrie 5)) row) = true)
    (ht1 : checkTrieEq9 kp1 (t2i.foldl (fun acc (j, row) => addProdToTrie9 kp1 pRows[j]! row acc) (zeroTrie 9)) (buildT1Trie9 kp1 t1i) = true) :
    evalT1List Z t1i =
      ∑ dj ∈ Finset.range (d - i), ∑ dl ∈ Finset.range (d - (i + dj)),
        mult3 i (i + dj) (i + dj + dl) * wOf i (i + dj) (i + dj + dl) *
          (evalSparseDot Z pRows[i + dj]! * evalSparseDot Z pRows[i + dj + dl]!) := by
  have hrows : ∀ jr ∈ t2i, jr.1 < pRows.length ∧ ∀ p ∈ jr.2, p.1 < kp1 := by
    intro jr hjr
    refine ⟨?_, ht2b jr hjr⟩
    have hmem : jr.1 ∈ t2i.map Prod.fst := List.mem_map_of_mem hjr
    rw [hkeys, List.mem_map] at hmem
    rcases hmem with ⟨dj, hdj, heq⟩
    have hdj' := List.mem_range.mp hdj
    omega
  have ht1_eq := evalQuadTrie_congr Z _ _ ht1
  rw [evalQuadTrie_buildT1Trie9 hkp1sq Z t1i ht1b] at ht1_eq
  rw [evalQuadTrie_foldl_addProd hkp1sq Z pRows hp t2i hrows (zeroTrie_WF 9), evalQuadTrie_zeroTrie, zero_add] at ht1_eq
  rw [← ht1_eq]
  simp only [List.all_eq_true] at ht2
  have ht2_val : ∀ jr ∈ t2i,
      evalSparseDot Z jr.2 = ∑ dl ∈ Finset.range (d - jr.1),
        mult3 i jr.1 (jr.1 + dl) * wOf i jr.1 (jr.1 + dl) * evalSparseDot Z pRows[jr.1 + dl]! := by
    intro ⟨j, row⟩ hjr
    have hchk := ht2 (j, row) hjr
    have hrowb := ht2b (j, row) hjr
    have hjb : j < d := by have := (hrows (j, row) hjr).1; omega
    have hdropb : ∀ pl ∈ pRows.drop j, ∀ p ∈ pl, p.1 < kp1 := fun pl hpl => hp pl (List.mem_of_mem_drop hpl)
    have h1 := eval_of_checkSparse5Eq hkp1 Z _ row hrowb hchk
    rw [evalLinTrieRange_accumT2Row hkp1 Z d wOf pRows i j (pRows.drop j) hdropb j (zeroTrie_WF 5),
        evalLinTrieRange_zeroTrie, zero_add, evalT2Tail_eq_sum Z wOf pRows i j j (pRows.drop j)] at h1
    rw [← h1]
    have hlen : (pRows.drop j).length = d - j := by rw [List.length_drop, hd]
    rw [hlen]
    refine Finset.sum_congr rfl fun dl hdl => ?_
    have hdl' := Finset.mem_range.mp hdl
    congr 1
    rw [getElem!_pos (pRows.drop j) dl (by rw [hlen]; exact hdl'), List.getElem_drop,
        getElem!_pos pRows (j + dl) (by omega)]
  have hsum_eq : (t2i.map fun (j, row) => evalSparseDot Z pRows[j]! * evalSparseDot Z row).sum =
      (t2i.map fun jr => ∑ dl ∈ Finset.range (d - jr.1),
        mult3 i jr.1 (jr.1 + dl) * wOf i jr.1 (jr.1 + dl) * (evalSparseDot Z pRows[jr.1]! * evalSparseDot Z pRows[jr.1 + dl]!)).sum := by
    congr 1
    refine List.map_congr_left fun ⟨j, row⟩ hjr => ?_
    dsimp only
    rw [ht2_val (j, row) hjr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun dl _ => by ring
  rw [hsum_eq]
  have hmap_comp : (t2i.map fun jr => ∑ dl ∈ Finset.range (d - jr.1),
        mult3 i jr.1 (jr.1 + dl) * wOf i jr.1 (jr.1 + dl) * (evalSparseDot Z pRows[jr.1]! * evalSparseDot Z pRows[jr.1 + dl]!)) =
      (t2i.map Prod.fst).map (fun j => ∑ dl ∈ Finset.range (d - j),
        mult3 i j (j + dl) * wOf i j (j + dl) * (evalSparseDot Z pRows[j]! * evalSparseDot Z pRows[j + dl]!)) := by
    rw [List.map_map]; rfl
  rw [hmap_comp, hkeys, List.map_map]
  have hrange_sum : ∀ (m : Nat) (g : Nat → Int), ((List.range m).map g).sum = ∑ k ∈ Finset.range m, g k := by
    intro m g; induction m with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih, Finset.sum_range_succ]
  exact hrange_sum (d - i) _

private lemma sum_allowed_triple_eq {allowed : List Nat} (hnodup : allowed.Nodup)
    (halt : ∀ p ∈ allowed, p < 36) (M : Nat → Int)
    (hsupp : ∀ p < 36, p ∉ allowed → M p = 0) :
    (∑ p1 ∈ Finset.range 36, ∑ p2 ∈ Finset.range 36, ∑ p3 ∈ Finset.range 36,
      dir3Weight p1 p2 p3 * (M p1 * M p2 * M p3)) =
    ∑ i ∈ Finset.range allowed.length, ∑ j ∈ Finset.range allowed.length, ∑ l ∈ Finset.range allowed.length,
      dir3Weight allowed[i]! allowed[j]! allowed[l]! * (M allowed[i]! * M allowed[j]! * M allowed[l]!) := by
  have h1d : ∀ (g : Nat → Int), (∀ p < 36, p ∉ allowed → g p = 0) →
      ∑ p ∈ Finset.range 36, g p = ∑ i ∈ Finset.range allowed.length, g allowed[i]! := by
    intro g hg
    have hsub : allowed.toFinset ⊆ Finset.range 36 := fun p hp => Finset.mem_range.mpr (halt p (List.mem_toFinset.mp hp))
    rw [← Finset.sum_subset hsub (fun p hp hnot => hg p (Finset.mem_range.mp hp) (mt List.mem_toFinset.mpr hnot))]
    refine Finset.sum_bij (fun p _ => allowed.idxOf p) ?_ ?_ ?_ ?_
    · intro p hp; exact Finset.mem_range.mpr (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hp))
    · intro p1 hp1 p2 hp2 heq
      have h1 := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hp1)
      have h2 := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hp2)
      calc p1 = allowed[allowed.idxOf p1]'h1 := (List.getElem_idxOf h1).symm
        _ = allowed[allowed.idxOf p2]'h2 := by congr 1
        _ = p2 := List.getElem_idxOf h2
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      exact ⟨allowed[i]'hi', List.mem_toFinset.mpr (List.getElem_mem hi'), List.Nodup.idxOf_getElem hnodup i hi'⟩
    · intro p hp
      have h := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hp)
      rw [getElem!_pos allowed _ h, List.getElem_idxOf h]
  rw [h1d _ (fun p1 hp1 hn => Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun p3 _ => by rw [hsupp p1 hp1 hn]; ring)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1d _ (fun p2 hp2 hn => Finset.sum_eq_zero fun p3 _ => by rw [hsupp p2 hp2 hn]; ring)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact h1d _ (fun p3 hp3 hn => by rw [hsupp p3 hp3 hn]; ring)

private lemma wOf_symm (allowed : List Nat) (i j l : Nat) :
    dir3Weight allowed[i]! allowed[j]! allowed[l]! =
    dir3Weight allowed[(sos3Sort3 i j l).1]! allowed[(sos3Sort3 i j l).2.1]! allowed[(sos3Sort3 i j l).2.2]! := by
  unfold sos3Sort3
  by_cases h1 : i ≤ j
  · simp only [h1, ↓reduceIte]
    by_cases h2 : j ≤ l
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : i ≤ l
      · simp only [h3, ↓reduceIte]
        exact (dir3Weight_swap23 _ _ _).symm
      · simp only [h3, ↓reduceIte]
        exact (dir3Weight_swap23 _ _ _).symm.trans (dir3Weight_swap12 _ _ _).symm
  · simp only [h1, ↓reduceIte]
    by_cases h3 : i ≤ l
    · simp only [h3, ↓reduceIte]
      exact (dir3Weight_swap12 _ _ _).symm
    · simp only [h3, ↓reduceIte]
      by_cases h2 : j ≤ l
      · simp only [h2, ↓reduceIte]
        exact (dir3Weight_swap12 _ _ _).symm.trans (dir3Weight_swap23 _ _ _).symm
      · simp only [h2, ↓reduceIte]
        exact (dir3Weight_swap13 _ _ _).symm

private lemma prop_of_all_cons {P : Nat → Prop} {k n : Nat} (hk : P k)
    (hrest : ∀ i, k + 1 ≤ i → i < n → P i) :
    ∀ i, k ≤ i → i < n → P i := fun i hlo hhi =>
  if h : i = k then h ▸ hk else hrest i (by omega) hhi

/-! ### Canonical Mask `oid = 0` (`d = 24`, `kp1 = 14`, `D_m = 42`) -/
private lemma m0_allowed_nodup : m0_allowed.Nodup := by decide +kernel
private lemma m0_allowed_lt : ∀ p ∈ m0_allowed, p < 36 := by
  have h : m0_allowed.all (fun p => decide (p < 36)) = true := by decide +kernel
  intro p hp; exact decide_eq_true_iff.mp (List.all_eq_true.mp h p hp)
private lemma m0_allowed_len : m0_allowed.length = m0_d := by decide +kernel
private lemma m0_Psp_len : m0_Psp.length = m0_d := by decide +kernel
private lemma m0_qrows_len : m0_qrows.length = m0_d := by decide +kernel
private lemma m0_t1All_len : m0_t1All.length = m0_d := by decide +kernel
private lemma m0_az_bounds : ∀ e ∈ m0_Psp.zip m0_qrows,
    (∀ p ∈ e.1, p.1 < m0_kp1) ∧ e.2.length ≤ m0_kp1 ∧
    (∀ a (ha : a < e.2.length), a + (e.2[a]'ha).length ≤ m0_kp1) := by
  have h : (m0_Psp.zip m0_qrows).all (fun e =>
      e.1.all (fun p => decide (p.1 < m0_kp1)) && decide (e.2.length ≤ m0_kp1) &&
      (List.range e.2.length).all (fun a => decide (a + e.2[a]!.length ≤ m0_kp1))) = true := by decide +kernel
  intro e he; have h' := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h'
  refine ⟨h'.1.1, h'.1.2, fun a ha => ?_⟩
  have := h'.2 a ha; rwa [getElem!_pos e.2 a ha] at this
private lemma m0_f_bounds : ∀ pr ∈ m0_Psp.zip m0_t1All,
    (∀ p ∈ pr.1, p.1 < m0_kp1) ∧ (∀ q ∈ pr.2, q.1 < m0_kp1 ∧ q.2.1 < m0_kp1) := by
  have h : (m0_Psp.zip m0_t1All).all (fun pr =>
      pr.1.all (fun p => decide (p.1 < m0_kp1)) &&
      pr.2.all (fun q => decide (q.1 < m0_kp1 ∧ q.2.1 < m0_kp1))) = true := by decide +kernel
  intro pr hpr; have h' := List.all_eq_true.mp h pr hpr
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h'
  exact h'
private lemma m0_Psp_bounds : ∀ r ∈ m0_Psp, ∀ p ∈ r, p.1 < m0_kp1 := by
  have h : m0_Psp.all (fun r => r.all (fun p => decide (p.1 < m0_kp1))) = true := by decide +kernel
  intro r hr p hp; exact decide_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp h r hr) p hp)
private lemma m0_t2_keys_ok : ∀ i, i < m0_d →
    m0_t2All[i]!.map Prod.fst = (List.range (m0_d - i)).map (i + ·) := by
  have h : (List.range m0_d).all (fun i => decide (m0_t2All[i]!.map Prod.fst = (List.range (m0_d - i)).map (i + ·))) = true := by decide +kernel
  intro i hi; exact decide_eq_true_iff.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
private lemma m0_t2_bounds_ok : ∀ i, i < m0_d → ∀ jr ∈ m0_t2All[i]!, ∀ p ∈ jr.2, p.1 < m0_kp1 := by
  have h : (List.range m0_d).all (fun i => m0_t2All[i]!.all (fun jr => jr.2.all (fun p => decide (p.1 < m0_kp1)))) = true := by decide +kernel
  intro i hi jr hjr p hp
  exact decide_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) jr hjr) p hp)
private lemma m0_t1_bounds_ok : ∀ i, i < m0_d → ∀ p ∈ m0_t1All[i]!, p.1 < m0_kp1 ∧ p.2.1 < m0_kp1 := by
  have h : (List.range m0_d).all (fun i => m0_t1All[i]!.all (fun p => decide (p.1 < m0_kp1 ∧ p.2.1 < m0_kp1))) = true := by decide +kernel
  intro i hi p hp
  exact decide_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) p hp)

private lemma m0_az_eval_eq (Z : Fin m0_kp1 → Int) :
    evalMonTrie Z (ofSparse10 m0_azFinal) 0 m0_mon3 = evalAzList Z (m0_Psp.zip m0_qrows) := by
  have s0 : evalMonTrie Z (ofSparse10 []) 0 m0_mon3 = evalAzList Z ((m0_Psp.zip m0_qrows).take 0) := by
    simp [ofSparse10, evalMonTrie_zeroTrie, evalAzList]
  have s1 := evalAzBatch_step Z m0_mon3_ok (m0_Psp.zip m0_qrows) m0_az_bounds 0 2 [] m0_az_s1 s0 m0_az_b0_ok
  have s2 := evalAzBatch_step Z m0_mon3_ok (m0_Psp.zip m0_qrows) m0_az_bounds 2 2 m0_az_s1 m0_az_s2 s1 m0_az_b1_ok
  have s3 := evalAzBatch_step Z m0_mon3_ok (m0_Psp.zip m0_qrows) m0_az_bounds 4 2 m0_az_s2 m0_az_s3 s2 m0_az_b2_ok
  have s4 := evalAzBatch_step Z m0_mon3_ok (m0_Psp.zip m0_qrows) m0_az_bounds 6 2 m0_az_s3 m0_az_s4 s3 m0_az_b3_ok
  have s5 := evalAzBatch_step Z m0_mon3_ok (m0_Psp.zip m0_qrows) m0_az_bounds 8 2 m0_az_s4 m0_az_s5 s4 m0_az_b4_ok
  have s6 := evalAzBatch_step Z m0_mon3_ok (m0_Psp.zip m0_qrows) m0_az_bounds 10 2 m0_az_s5 m0_az_s6 s5 m0_az_b5_ok
  have s7 := evalAzBatch_step Z m0_mon3_ok (m0_Psp.zip m0_qrows) m0_az_bounds 12 2 m0_az_s6 m0_az_s7 s6 m0_az_b6_ok
  have s8 := evalAzBatch_step Z m0_mon3_ok (m0_Psp.zip m0_qrows) m0_az_bounds 14 2 m0_az_s7 m0_az_s8 s7 m0_az_b7_ok
  have s9 := evalAzBatch_step Z m0_mon3_ok (m0_Psp.zip m0_qrows) m0_az_bounds 16 2 m0_az_s8 m0_az_s9 s8 m0_az_b8_ok
  have s10 := evalAzBatch_step Z m0_mon3_ok (m0_Psp.zip m0_qrows) m0_az_bounds 18 2 m0_az_s9 m0_az_s10 s9 m0_az_b9_ok
  have s11 := evalAzBatch_step Z m0_mon3_ok (m0_Psp.zip m0_qrows) m0_az_bounds 20 2 m0_az_s10 m0_az_s11 s10 m0_az_b10_ok
  have s12 := evalAzBatch_step Z m0_mon3_ok (m0_Psp.zip m0_qrows) m0_az_bounds 22 2 m0_az_s11 m0_azFinal s11 m0_az_b11_ok
  have hlen : (m0_Psp.zip m0_qrows).length = 24 := by simp [List.length_zip, m0_Psp_len, m0_qrows_len, m0_d]
  have htake : (m0_Psp.zip m0_qrows).take 24 = m0_Psp.zip m0_qrows := List.take_of_length_le (by omega)
  simpa [htake] using s12

private lemma m0_f_eval_eq (Z : Fin m0_kp1 → Int) :
    evalMonTrie Z (ofSparse10 m0_fFinal) 0 m0_mon3 = evalFList Z (m0_Psp.zip m0_t1All) := by
  have s0 : evalMonTrie Z (ofSparse10 []) 0 m0_mon3 = evalFList Z ((m0_Psp.zip m0_t1All).take 0) := by
    simp [ofSparse10, evalMonTrie_zeroTrie, evalFList]
  have s1 := evalFBatch_step Z m0_mon3_ok (m0_Psp.zip m0_t1All) m0_f_bounds 0 3 [] m0_f_s1 s0 m0_f_b0_ok
  have s2 := evalFBatch_step Z m0_mon3_ok (m0_Psp.zip m0_t1All) m0_f_bounds 3 3 m0_f_s1 m0_f_s2 s1 m0_f_b1_ok
  have s3 := evalFBatch_step Z m0_mon3_ok (m0_Psp.zip m0_t1All) m0_f_bounds 6 3 m0_f_s2 m0_f_s3 s2 m0_f_b2_ok
  have s4 := evalFBatch_step Z m0_mon3_ok (m0_Psp.zip m0_t1All) m0_f_bounds 9 3 m0_f_s3 m0_f_s4 s3 m0_f_b3_ok
  have s5 := evalFBatch_step Z m0_mon3_ok (m0_Psp.zip m0_t1All) m0_f_bounds 12 3 m0_f_s4 m0_f_s5 s4 m0_f_b4_ok
  have s6 := evalFBatch_step Z m0_mon3_ok (m0_Psp.zip m0_t1All) m0_f_bounds 15 3 m0_f_s5 m0_f_s6 s5 m0_f_b5_ok
  have s7 := evalFBatch_step Z m0_mon3_ok (m0_Psp.zip m0_t1All) m0_f_bounds 18 3 m0_f_s6 m0_f_s7 s6 m0_f_b6_ok
  have s8 := evalFBatch_step Z m0_mon3_ok (m0_Psp.zip m0_t1All) m0_f_bounds 21 3 m0_f_s7 m0_fFinal s7 m0_f_b7_ok
  have hlen : (m0_Psp.zip m0_t1All).length = 24 := by simp [List.length_zip, m0_Psp_len, m0_t1All_len, m0_d]
  have htake : (m0_Psp.zip m0_t1All).take 24 = m0_Psp.zip m0_t1All := List.take_of_length_le (by omega)
  simpa [htake] using s8

theorem sos3_mask_bound_0 (t : Nat) (M : Nat → Int)
    (hnn : ∀ p < 36, 0 ≤ M p)
    (hsupp : ∀ p < 36, p ∉ m0_allowed → M p = 0)
    (hrow : ∀ a < 6, ∑ b ∈ Finset.range 6, M (a * 6 + b) = (t : Int))
    (hcol : ∀ b < 6, ∑ a ∈ Finset.range 6, M (a * 6 + b) = (t : Int)) :
    5000 * (∑ p1 ∈ Finset.range 36, ∑ p2 ∈ Finset.range 36, ∑ p3 ∈ Finset.range 36,
      dir3Weight p1 p2 p3 * (M p1 * M p2 * M p3)) ≤ 57149 * ((6 * t : Nat) : Int) ^ 3 := by
  have hMbox : ∀ p < 36, 0 ≤ M p ∧ M p ≤ (t : Int) := by
    intro p hp; refine ⟨hnn p hp, ?_⟩
    have hsr := hrow (p / 6) (by omega)
    have hle : M ((p / 6) * 6 + p % 6) ≤ ∑ b ∈ Finset.range 6, M ((p / 6) * 6 + b) :=
      Finset.single_le_sum (fun b hb => hnn _ (by have := Finset.mem_range.mp hb; omega)) (Finset.mem_range.mpr (by omega))
    rw [show (p / 6) * 6 + p % 6 = p by omega] at hle; omega
  set Z := mkBirkhoffZ m0_kp1 m0_Dm m0_allowed m0_freeCols m0_m0 M t
  have hZbox := mkBirkhoffZ_box m0_box_ok M t hMbox
  have hZ0 : Z ⟨0, by decide⟩ = (m0_Dm : Int) * (t : Int) := by simp [Z, mkBirkhoffZ]
  have hres := residual_le_bound (by decide : 0 < m0_kp1) Z t m0_Dm hZ0 m0_B (by decide +kernel) hZbox
    m0_cAzDm2 m0_cf (ofSparse10 m0_azFinal) (ofSparse10 m0_fFinal) m0_mon3
    (fun _ => (by decide : m0_mon3[0]'(Nat.zero_lt_succ _) = (0, 0, 0))) (fun p hp => decide_eq_true_iff.mp (List.all_eq_true.mp m0_mon3_bounds p hp))
  have hbound : residualBoundFromTries m0_cAzDm2 m0_cf ((m0_Dm : Int) ^ 3) m0_B
      (ofSparse10 m0_azFinal) (ofSparse10 m0_fFinal) 0 m0_mon3 ≤ m0_rhs :=
    decide_eq_true_iff.mp m0_bound_ok
  have ht3_nn : (0 : Int) ≤ (t : Int) ^ 3 := pow_nonneg (Int.natCast_nonneg t) 3
  have hres_le : m0_cAzDm2 * evalMonTrie Z (ofSparse10 m0_azFinal) 0 m0_mon3 +
      m0_cf * evalMonTrie Z (ofSparse10 m0_fFinal) 0 m0_mon3 ≤ m0_rhs * (t : Int) ^ 3 :=
    le_trans hres (mul_le_mul_of_nonneg_right hbound ht3_nn)
  have hPeq : ∀ e, e < m0_d → evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]! :=
    fun e he => (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 0) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_0_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 1) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_1_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 2) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_2_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 3) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_3_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 4) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_4_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 5) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_5_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 6) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_6_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 7) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_7_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 8) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_8_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 9) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_9_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 10) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_10_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 11) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_11_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 12) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_12_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 13) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_13_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 14) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_14_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 15) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_15_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 16) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_16_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 17) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_17_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 18) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_18_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 19) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_19_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 20) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_20_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 21) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_21_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 22) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_22_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m0_Psp[e]! = ((m0_Dm : Int) * (m0_Dm : Int)) * M m0_allowed[e]!) (k := 23) (evalSparseDot_eq_of_checkEdgeAffine m0_allowed_nodup m0_allowed_lt m0_aff_23_ok M t hsupp hrow hcol) ((fun _ h1 h2 => (by dsimp only [m0_d] at h2; omega : False).elim)))))))))))))))))))))))))) e (Nat.zero_le e) he
  have haz_nn : 0 ≤ evalMonTrie Z (ofSparse10 m0_azFinal) 0 m0_mon3 := by
    rw [m0_az_eval_eq]
    apply evalAzList_zip_nonneg Z m0_Psp m0_qrows (by rw [m0_Psp_len, m0_qrows_len])
    intro e he; rw [m0_Psp_len] at he
    refine ⟨?_, ?_⟩
    · rw [hPeq e he]
      exact mul_nonneg (mul_self_nonneg (m0_Dm : Int)) (hnn _ (m0_allowed_lt _ (by rw [getElem!_pos m0_allowed e (by rw [m0_allowed_len]; exact he)]; exact List.getElem_mem _)))
    · exact (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 0) ((evalQRowsUpper_eq_LDLT Z m0_ld_0 m0_qr_0 m0_ld_0_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 1) ((evalQRowsUpper_eq_LDLT Z m0_ld_1 m0_qr_1 m0_ld_1_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 2) ((evalQRowsUpper_eq_LDLT Z m0_ld_2 m0_qr_2 m0_ld_2_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 3) ((evalQRowsUpper_eq_LDLT Z m0_ld_3 m0_qr_3 m0_ld_3_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 4) ((evalQRowsUpper_eq_LDLT Z m0_ld_4 m0_qr_4 m0_ld_4_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 5) ((evalQRowsUpper_eq_LDLT Z m0_ld_5 m0_qr_5 m0_ld_5_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 6) ((evalQRowsUpper_eq_LDLT Z m0_ld_6 m0_qr_6 m0_ld_6_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 7) ((evalQRowsUpper_eq_LDLT Z m0_ld_7 m0_qr_7 m0_ld_7_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 8) ((evalQRowsUpper_eq_LDLT Z m0_ld_8 m0_qr_8 m0_ld_8_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 9) ((evalQRowsUpper_eq_LDLT Z m0_ld_9 m0_qr_9 m0_ld_9_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 10) ((evalQRowsUpper_eq_LDLT Z m0_ld_10 m0_qr_10 m0_ld_10_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 11) ((evalQRowsUpper_eq_LDLT Z m0_ld_11 m0_qr_11 m0_ld_11_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 12) ((evalQRowsUpper_eq_LDLT Z m0_ld_12 m0_qr_12 m0_ld_12_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 13) ((evalQRowsUpper_eq_LDLT Z m0_ld_13 m0_qr_13 m0_ld_13_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 14) ((evalQRowsUpper_eq_LDLT Z m0_ld_14 m0_qr_14 m0_ld_14_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 15) ((evalQRowsUpper_eq_LDLT Z m0_ld_15 m0_qr_15 m0_ld_15_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 16) ((evalQRowsUpper_eq_LDLT Z m0_ld_16 m0_qr_16 m0_ld_16_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 17) ((evalQRowsUpper_eq_LDLT Z m0_ld_17 m0_qr_17 m0_ld_17_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 18) ((evalQRowsUpper_eq_LDLT Z m0_ld_18 m0_qr_18 m0_ld_18_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 19) ((evalQRowsUpper_eq_LDLT Z m0_ld_19 m0_qr_19 m0_ld_19_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 20) ((evalQRowsUpper_eq_LDLT Z m0_ld_20 m0_qr_20 m0_ld_20_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 21) ((evalQRowsUpper_eq_LDLT Z m0_ld_21 m0_qr_21 m0_ld_21_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 22) ((evalQRowsUpper_eq_LDLT Z m0_ld_22 m0_qr_22 m0_ld_22_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m0_qrows[e]!) (k := 23) ((evalQRowsUpper_eq_LDLT Z m0_ld_23 m0_qr_23 m0_ld_23_ok).2) ((fun _ h1 h2 => (by dsimp only [m0_d] at h2; omega : False).elim)))))))))))))))))))))))))) e (Nat.zero_le e) he
  have hf_eq : evalMonTrie Z (ofSparse10 m0_fFinal) 0 m0_mon3 =
      ((m0_Dm : Int) ^ 6) * (∑ p1 ∈ Finset.range 36, ∑ p2 ∈ Finset.range 36, ∑ p3 ∈ Finset.range 36,
        dir3Weight p1 p2 p3 * (M p1 * M p2 * M p3)) := by
    rw [m0_f_eval_eq, evalFList_zip_eq_sum Z m0_Psp m0_t1All (by rw [m0_Psp_len, m0_t1All_len]), m0_Psp_len]
    have ht1_sum : ∀ i ∈ Finset.range m0_d, evalT1List Z m0_t1All[i]! =
        ∑ dj ∈ Finset.range (m0_d - i), ∑ dl ∈ Finset.range (m0_d - (i + dj)),
          mult3 i (i + dj) (i + dj + dl) * m0_wOf i (i + dj) (i + dj + dl) *
            (evalSparseDot Z m0_Psp[i + dj]! * evalSparseDot Z m0_Psp[i + dj + dl]!) := by
      intro i hi; have hi' := Finset.mem_range.mp hi
      have hchk2 : m0_checkT2_i i = true := (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 0) (m0_t2_0_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 1) (m0_t2_1_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 2) (m0_t2_2_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 3) (m0_t2_3_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 4) (m0_t2_4_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 5) (m0_t2_5_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 6) (m0_t2_6_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 7) (m0_t2_7_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 8) (m0_t2_8_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 9) (m0_t2_9_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 10) (m0_t2_10_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 11) (m0_t2_11_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 12) (m0_t2_12_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 13) (m0_t2_13_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 14) (m0_t2_14_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 15) (m0_t2_15_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 16) (m0_t2_16_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 17) (m0_t2_17_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 18) (m0_t2_18_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 19) (m0_t2_19_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 20) (m0_t2_20_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 21) (m0_t2_21_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 22) (m0_t2_22_ok) (prop_of_all_cons (P := fun i => m0_checkT2_i i = true) (k := 23) (m0_t2_23_ok) ((fun _ h1 h2 => (by dsimp only [m0_d] at h2; omega : False).elim)))))))))))))))))))))))))) i (Nat.zero_le i) hi'
      have hchk1 : m0_checkT1_i i = true := (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 0) (m0_t1_0_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 1) (m0_t1_1_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 2) (m0_t1_2_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 3) (m0_t1_3_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 4) (m0_t1_4_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 5) (m0_t1_5_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 6) (m0_t1_6_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 7) (m0_t1_7_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 8) (m0_t1_8_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 9) (m0_t1_9_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 10) (m0_t1_10_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 11) (m0_t1_11_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 12) (m0_t1_12_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 13) (m0_t1_13_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 14) (m0_t1_14_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 15) (m0_t1_15_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 16) (m0_t1_16_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 17) (m0_t1_17_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 18) (m0_t1_18_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 19) (m0_t1_19_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 20) (m0_t1_20_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 21) (m0_t1_21_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 22) (m0_t1_22_ok) (prop_of_all_cons (P := fun i => m0_checkT1_i i = true) (k := 23) (m0_t1_23_ok) ((fun _ h1 h2 => (by dsimp only [m0_d] at h2; omega : False).elim)))))))))))))))))))))))))) i (Nat.zero_le i) hi'
      exact evalT1_eq_sum_of_t2 (by decide) (by decide) Z m0_wOf m0_Psp m0_Psp_len m0_Psp_bounds i hi'
        m0_t2All[i]! m0_t1All[i]! (m0_t2_keys_ok i hi') (m0_t2_bounds_ok i hi') (m0_t1_bounds_ok i hi') hchk2 hchk1
    have htrip : (∑ i ∈ Finset.range m0_d, evalSparseDot Z m0_Psp[i]! * evalT1List Z m0_t1All[i]!) =
        ∑ i ∈ Finset.range m0_d, ∑ j ∈ Finset.range m0_d, ∑ l ∈ Finset.range m0_d,
          m0_wOf i j l * (evalSparseDot Z m0_Psp[i]! * evalSparseDot Z m0_Psp[j]! * evalSparseDot Z m0_Psp[l]!) := by
      rw [sum_triple_symm_eq m0_wOf (wOf_symm m0_allowed)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ht1_sum i hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun dj _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun dl _ => by ring
    rw [htrip, sum_allowed_triple_eq m0_allowed_nodup m0_allowed_lt M hsupp, m0_allowed_len, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl => ?_
    rw [hPeq i (Finset.mem_range.mp hi), hPeq j (Finset.mem_range.mp hj), hPeq l (Finset.mem_range.mp hl)]
    dsimp only [m0_wOf]; ring
  have hcf_le : m0_cf * evalMonTrie Z (ofSparse10 m0_fFinal) 0 m0_mon3 ≤ m0_rhs * (t : Int) ^ 3 := by
    have hcAz_nn : 0 ≤ m0_cAzDm2 := by decide +kernel
    linarith [mul_nonneg hcAz_nn haz_nn]
  rw [hf_eq] at hcf_le
  dsimp only [m0_cf, m0_rhs, m0_Dm] at hcf_le
  norm_num at hcf_le
  push_cast
  ring_nf at hcf_le ⊢
  linarith

/-! ### Canonical Mask `oid = 1` (`d = 22`, `kp1 = 12`, `D_m = 18`) -/
private lemma m1_allowed_nodup : m1_allowed.Nodup := by decide +kernel
private lemma m1_allowed_lt : ∀ p ∈ m1_allowed, p < 36 := by
  have h : m1_allowed.all (fun p => decide (p < 36)) = true := by decide +kernel
  intro p hp; exact decide_eq_true_iff.mp (List.all_eq_true.mp h p hp)
private lemma m1_allowed_len : m1_allowed.length = m1_d := by decide +kernel
private lemma m1_Psp_len : m1_Psp.length = m1_d := by decide +kernel
private lemma m1_qrows_len : m1_qrows.length = m1_d := by decide +kernel
private lemma m1_t1All_len : m1_t1All.length = m1_d := by decide +kernel
private lemma m1_az_bounds : ∀ e ∈ m1_Psp.zip m1_qrows,
    (∀ p ∈ e.1, p.1 < m1_kp1) ∧ e.2.length ≤ m1_kp1 ∧
    (∀ a (ha : a < e.2.length), a + (e.2[a]'ha).length ≤ m1_kp1) := by
  have h : (m1_Psp.zip m1_qrows).all (fun e =>
      e.1.all (fun p => decide (p.1 < m1_kp1)) && decide (e.2.length ≤ m1_kp1) &&
      (List.range e.2.length).all (fun a => decide (a + e.2[a]!.length ≤ m1_kp1))) = true := by decide +kernel
  intro e he; have h' := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h'
  refine ⟨h'.1.1, h'.1.2, fun a ha => ?_⟩
  have := h'.2 a ha; rwa [getElem!_pos e.2 a ha] at this
private lemma m1_f_bounds : ∀ pr ∈ m1_Psp.zip m1_t1All,
    (∀ p ∈ pr.1, p.1 < m1_kp1) ∧ (∀ q ∈ pr.2, q.1 < m1_kp1 ∧ q.2.1 < m1_kp1) := by
  have h : (m1_Psp.zip m1_t1All).all (fun pr =>
      pr.1.all (fun p => decide (p.1 < m1_kp1)) &&
      pr.2.all (fun q => decide (q.1 < m1_kp1 ∧ q.2.1 < m1_kp1))) = true := by decide +kernel
  intro pr hpr; have h' := List.all_eq_true.mp h pr hpr
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h'
  exact h'
private lemma m1_Psp_bounds : ∀ r ∈ m1_Psp, ∀ p ∈ r, p.1 < m1_kp1 := by
  have h : m1_Psp.all (fun r => r.all (fun p => decide (p.1 < m1_kp1))) = true := by decide +kernel
  intro r hr p hp; exact decide_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp h r hr) p hp)
private lemma m1_t2_keys_ok : ∀ i, i < m1_d →
    m1_t2All[i]!.map Prod.fst = (List.range (m1_d - i)).map (i + ·) := by
  have h : (List.range m1_d).all (fun i => decide (m1_t2All[i]!.map Prod.fst = (List.range (m1_d - i)).map (i + ·))) = true := by decide +kernel
  intro i hi; exact decide_eq_true_iff.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
private lemma m1_t2_bounds_ok : ∀ i, i < m1_d → ∀ jr ∈ m1_t2All[i]!, ∀ p ∈ jr.2, p.1 < m1_kp1 := by
  have h : (List.range m1_d).all (fun i => m1_t2All[i]!.all (fun jr => jr.2.all (fun p => decide (p.1 < m1_kp1)))) = true := by decide +kernel
  intro i hi jr hjr p hp
  exact decide_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) jr hjr) p hp)
private lemma m1_t1_bounds_ok : ∀ i, i < m1_d → ∀ p ∈ m1_t1All[i]!, p.1 < m1_kp1 ∧ p.2.1 < m1_kp1 := by
  have h : (List.range m1_d).all (fun i => m1_t1All[i]!.all (fun p => decide (p.1 < m1_kp1 ∧ p.2.1 < m1_kp1))) = true := by decide +kernel
  intro i hi p hp
  exact decide_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) p hp)

private lemma m1_az_eval_eq (Z : Fin m1_kp1 → Int) :
    evalMonTrie Z (ofSparse10 m1_azFinal) 0 m1_mon3 = evalAzList Z (m1_Psp.zip m1_qrows) := by
  have s0 : evalMonTrie Z (ofSparse10 []) 0 m1_mon3 = evalAzList Z ((m1_Psp.zip m1_qrows).take 0) := by
    simp [ofSparse10, evalMonTrie_zeroTrie, evalAzList]
  have s1 := evalAzBatch_step Z m1_mon3_ok (m1_Psp.zip m1_qrows) m1_az_bounds 0 2 [] m1_az_s1 s0 m1_az_b0_ok
  have s2 := evalAzBatch_step Z m1_mon3_ok (m1_Psp.zip m1_qrows) m1_az_bounds 2 2 m1_az_s1 m1_az_s2 s1 m1_az_b1_ok
  have s3 := evalAzBatch_step Z m1_mon3_ok (m1_Psp.zip m1_qrows) m1_az_bounds 4 2 m1_az_s2 m1_az_s3 s2 m1_az_b2_ok
  have s4 := evalAzBatch_step Z m1_mon3_ok (m1_Psp.zip m1_qrows) m1_az_bounds 6 2 m1_az_s3 m1_az_s4 s3 m1_az_b3_ok
  have s5 := evalAzBatch_step Z m1_mon3_ok (m1_Psp.zip m1_qrows) m1_az_bounds 8 2 m1_az_s4 m1_az_s5 s4 m1_az_b4_ok
  have s6 := evalAzBatch_step Z m1_mon3_ok (m1_Psp.zip m1_qrows) m1_az_bounds 10 2 m1_az_s5 m1_az_s6 s5 m1_az_b5_ok
  have s7 := evalAzBatch_step Z m1_mon3_ok (m1_Psp.zip m1_qrows) m1_az_bounds 12 2 m1_az_s6 m1_az_s7 s6 m1_az_b6_ok
  have s8 := evalAzBatch_step Z m1_mon3_ok (m1_Psp.zip m1_qrows) m1_az_bounds 14 2 m1_az_s7 m1_az_s8 s7 m1_az_b7_ok
  have s9 := evalAzBatch_step Z m1_mon3_ok (m1_Psp.zip m1_qrows) m1_az_bounds 16 2 m1_az_s8 m1_az_s9 s8 m1_az_b8_ok
  have s10 := evalAzBatch_step Z m1_mon3_ok (m1_Psp.zip m1_qrows) m1_az_bounds 18 2 m1_az_s9 m1_az_s10 s9 m1_az_b9_ok
  have s11 := evalAzBatch_step Z m1_mon3_ok (m1_Psp.zip m1_qrows) m1_az_bounds 20 2 m1_az_s10 m1_azFinal s10 m1_az_b10_ok
  have hlen : (m1_Psp.zip m1_qrows).length = 22 := by simp [List.length_zip, m1_Psp_len, m1_qrows_len, m1_d]
  have htake : (m1_Psp.zip m1_qrows).take 22 = m1_Psp.zip m1_qrows := List.take_of_length_le (by omega)
  simpa [htake] using s11

private lemma m1_f_eval_eq (Z : Fin m1_kp1 → Int) :
    evalMonTrie Z (ofSparse10 m1_fFinal) 0 m1_mon3 = evalFList Z (m1_Psp.zip m1_t1All) := by
  have s0 : evalMonTrie Z (ofSparse10 []) 0 m1_mon3 = evalFList Z ((m1_Psp.zip m1_t1All).take 0) := by
    simp [ofSparse10, evalMonTrie_zeroTrie, evalFList]
  have s1 := evalFBatch_step Z m1_mon3_ok (m1_Psp.zip m1_t1All) m1_f_bounds 0 3 [] m1_f_s1 s0 m1_f_b0_ok
  have s2 := evalFBatch_step Z m1_mon3_ok (m1_Psp.zip m1_t1All) m1_f_bounds 3 3 m1_f_s1 m1_f_s2 s1 m1_f_b1_ok
  have s3 := evalFBatch_step Z m1_mon3_ok (m1_Psp.zip m1_t1All) m1_f_bounds 6 3 m1_f_s2 m1_f_s3 s2 m1_f_b2_ok
  have s4 := evalFBatch_step Z m1_mon3_ok (m1_Psp.zip m1_t1All) m1_f_bounds 9 3 m1_f_s3 m1_f_s4 s3 m1_f_b3_ok
  have s5 := evalFBatch_step Z m1_mon3_ok (m1_Psp.zip m1_t1All) m1_f_bounds 12 3 m1_f_s4 m1_f_s5 s4 m1_f_b4_ok
  have s6 := evalFBatch_step Z m1_mon3_ok (m1_Psp.zip m1_t1All) m1_f_bounds 15 3 m1_f_s5 m1_f_s6 s5 m1_f_b5_ok
  have s7 := evalFBatch_step Z m1_mon3_ok (m1_Psp.zip m1_t1All) m1_f_bounds 18 3 m1_f_s6 m1_f_s7 s6 m1_f_b6_ok
  have s8 := evalFBatch_step Z m1_mon3_ok (m1_Psp.zip m1_t1All) m1_f_bounds 21 1 m1_f_s7 m1_fFinal s7 m1_f_b7_ok
  have hlen : (m1_Psp.zip m1_t1All).length = 22 := by simp [List.length_zip, m1_Psp_len, m1_t1All_len, m1_d]
  have htake : (m1_Psp.zip m1_t1All).take 22 = m1_Psp.zip m1_t1All := List.take_of_length_le (by omega)
  simpa [htake] using s8

theorem sos3_mask_bound_1 (t : Nat) (M : Nat → Int)
    (hnn : ∀ p < 36, 0 ≤ M p)
    (hsupp : ∀ p < 36, p ∉ m1_allowed → M p = 0)
    (hrow : ∀ a < 6, ∑ b ∈ Finset.range 6, M (a * 6 + b) = (t : Int))
    (hcol : ∀ b < 6, ∑ a ∈ Finset.range 6, M (a * 6 + b) = (t : Int)) :
    5000 * (∑ p1 ∈ Finset.range 36, ∑ p2 ∈ Finset.range 36, ∑ p3 ∈ Finset.range 36,
      dir3Weight p1 p2 p3 * (M p1 * M p2 * M p3)) ≤ 57149 * ((6 * t : Nat) : Int) ^ 3 := by
  have hMbox : ∀ p < 36, 0 ≤ M p ∧ M p ≤ (t : Int) := by
    intro p hp; refine ⟨hnn p hp, ?_⟩
    have hsr := hrow (p / 6) (by omega)
    have hle : M ((p / 6) * 6 + p % 6) ≤ ∑ b ∈ Finset.range 6, M ((p / 6) * 6 + b) :=
      Finset.single_le_sum (fun b hb => hnn _ (by have := Finset.mem_range.mp hb; omega)) (Finset.mem_range.mpr (by omega))
    rw [show (p / 6) * 6 + p % 6 = p by omega] at hle; omega
  set Z := mkBirkhoffZ m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 M t
  have hZbox := mkBirkhoffZ_box m1_box_ok M t hMbox
  have hZ0 : Z ⟨0, by decide⟩ = (m1_Dm : Int) * (t : Int) := by simp [Z, mkBirkhoffZ]
  have hres := residual_le_bound (by decide : 0 < m1_kp1) Z t m1_Dm hZ0 m1_B (by decide +kernel) hZbox
    m1_cAzDm2 m1_cf (ofSparse10 m1_azFinal) (ofSparse10 m1_fFinal) m1_mon3
    (fun _ => (by decide : m1_mon3[0]'(Nat.zero_lt_succ _) = (0, 0, 0))) (fun p hp => decide_eq_true_iff.mp (List.all_eq_true.mp m1_mon3_bounds p hp))
  have hbound : residualBoundFromTries m1_cAzDm2 m1_cf ((m1_Dm : Int) ^ 3) m1_B
      (ofSparse10 m1_azFinal) (ofSparse10 m1_fFinal) 0 m1_mon3 ≤ m1_rhs :=
    decide_eq_true_iff.mp m1_bound_ok
  have ht3_nn : (0 : Int) ≤ (t : Int) ^ 3 := pow_nonneg (Int.natCast_nonneg t) 3
  have hres_le : m1_cAzDm2 * evalMonTrie Z (ofSparse10 m1_azFinal) 0 m1_mon3 +
      m1_cf * evalMonTrie Z (ofSparse10 m1_fFinal) 0 m1_mon3 ≤ m1_rhs * (t : Int) ^ 3 :=
    le_trans hres (mul_le_mul_of_nonneg_right hbound ht3_nn)
  have hPeq : ∀ e, e < m1_d → evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]! :=
    fun e he => (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 0) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_0_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 1) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_1_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 2) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_2_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 3) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_3_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 4) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_4_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 5) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_5_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 6) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_6_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 7) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_7_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 8) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_8_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 9) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_9_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 10) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_10_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 11) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_11_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 12) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_12_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 13) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_13_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 14) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_14_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 15) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_15_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 16) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_16_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 17) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_17_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 18) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_18_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 19) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_19_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 20) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_20_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m1_Psp[e]! = ((m1_Dm : Int) * (m1_Dm : Int)) * M m1_allowed[e]!) (k := 21) (evalSparseDot_eq_of_checkEdgeAffine m1_allowed_nodup m1_allowed_lt m1_aff_21_ok M t hsupp hrow hcol) ((fun _ h1 h2 => (by dsimp only [m1_d] at h2; omega : False).elim)))))))))))))))))))))))) e (Nat.zero_le e) he
  have haz_nn : 0 ≤ evalMonTrie Z (ofSparse10 m1_azFinal) 0 m1_mon3 := by
    rw [m1_az_eval_eq]
    apply evalAzList_zip_nonneg Z m1_Psp m1_qrows (by rw [m1_Psp_len, m1_qrows_len])
    intro e he; rw [m1_Psp_len] at he
    refine ⟨?_, ?_⟩
    · rw [hPeq e he]
      exact mul_nonneg (mul_self_nonneg (m1_Dm : Int)) (hnn _ (m1_allowed_lt _ (by rw [getElem!_pos m1_allowed e (by rw [m1_allowed_len]; exact he)]; exact List.getElem_mem _)))
    · exact (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 0) ((evalQRowsUpper_eq_LDLT Z m1_ld_0 m1_qr_0 m1_ld_0_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 1) ((evalQRowsUpper_eq_LDLT Z m1_ld_1 m1_qr_1 m1_ld_1_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 2) ((evalQRowsUpper_eq_LDLT Z m1_ld_2 m1_qr_2 m1_ld_2_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 3) ((evalQRowsUpper_eq_LDLT Z m1_ld_3 m1_qr_3 m1_ld_3_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 4) ((evalQRowsUpper_eq_LDLT Z m1_ld_4 m1_qr_4 m1_ld_4_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 5) ((evalQRowsUpper_eq_LDLT Z m1_ld_5 m1_qr_5 m1_ld_5_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 6) ((evalQRowsUpper_eq_LDLT Z m1_ld_6 m1_qr_6 m1_ld_6_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 7) ((evalQRowsUpper_eq_LDLT Z m1_ld_7 m1_qr_7 m1_ld_7_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 8) ((evalQRowsUpper_eq_LDLT Z m1_ld_8 m1_qr_8 m1_ld_8_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 9) ((evalQRowsUpper_eq_LDLT Z m1_ld_9 m1_qr_9 m1_ld_9_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 10) ((evalQRowsUpper_eq_LDLT Z m1_ld_10 m1_qr_10 m1_ld_10_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 11) ((evalQRowsUpper_eq_LDLT Z m1_ld_11 m1_qr_11 m1_ld_11_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 12) ((evalQRowsUpper_eq_LDLT Z m1_ld_12 m1_qr_12 m1_ld_12_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 13) ((evalQRowsUpper_eq_LDLT Z m1_ld_13 m1_qr_13 m1_ld_13_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 14) ((evalQRowsUpper_eq_LDLT Z m1_ld_14 m1_qr_14 m1_ld_14_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 15) ((evalQRowsUpper_eq_LDLT Z m1_ld_15 m1_qr_15 m1_ld_15_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 16) ((evalQRowsUpper_eq_LDLT Z m1_ld_16 m1_qr_16 m1_ld_16_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 17) ((evalQRowsUpper_eq_LDLT Z m1_ld_17 m1_qr_17 m1_ld_17_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 18) ((evalQRowsUpper_eq_LDLT Z m1_ld_18 m1_qr_18 m1_ld_18_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 19) ((evalQRowsUpper_eq_LDLT Z m1_ld_19 m1_qr_19 m1_ld_19_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 20) ((evalQRowsUpper_eq_LDLT Z m1_ld_20 m1_qr_20 m1_ld_20_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m1_qrows[e]!) (k := 21) ((evalQRowsUpper_eq_LDLT Z m1_ld_21 m1_qr_21 m1_ld_21_ok).2) ((fun _ h1 h2 => (by dsimp only [m1_d] at h2; omega : False).elim)))))))))))))))))))))))) e (Nat.zero_le e) he
  have hf_eq : evalMonTrie Z (ofSparse10 m1_fFinal) 0 m1_mon3 =
      ((m1_Dm : Int) ^ 6) * (∑ p1 ∈ Finset.range 36, ∑ p2 ∈ Finset.range 36, ∑ p3 ∈ Finset.range 36,
        dir3Weight p1 p2 p3 * (M p1 * M p2 * M p3)) := by
    rw [m1_f_eval_eq, evalFList_zip_eq_sum Z m1_Psp m1_t1All (by rw [m1_Psp_len, m1_t1All_len]), m1_Psp_len]
    have ht1_sum : ∀ i ∈ Finset.range m1_d, evalT1List Z m1_t1All[i]! =
        ∑ dj ∈ Finset.range (m1_d - i), ∑ dl ∈ Finset.range (m1_d - (i + dj)),
          mult3 i (i + dj) (i + dj + dl) * m1_wOf i (i + dj) (i + dj + dl) *
            (evalSparseDot Z m1_Psp[i + dj]! * evalSparseDot Z m1_Psp[i + dj + dl]!) := by
      intro i hi; have hi' := Finset.mem_range.mp hi
      have hchk2 : m1_checkT2_i i = true := (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 0) (m1_t2_0_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 1) (m1_t2_1_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 2) (m1_t2_2_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 3) (m1_t2_3_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 4) (m1_t2_4_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 5) (m1_t2_5_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 6) (m1_t2_6_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 7) (m1_t2_7_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 8) (m1_t2_8_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 9) (m1_t2_9_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 10) (m1_t2_10_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 11) (m1_t2_11_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 12) (m1_t2_12_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 13) (m1_t2_13_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 14) (m1_t2_14_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 15) (m1_t2_15_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 16) (m1_t2_16_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 17) (m1_t2_17_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 18) (m1_t2_18_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 19) (m1_t2_19_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 20) (m1_t2_20_ok) (prop_of_all_cons (P := fun i => m1_checkT2_i i = true) (k := 21) (m1_t2_21_ok) ((fun _ h1 h2 => (by dsimp only [m1_d] at h2; omega : False).elim)))))))))))))))))))))))) i (Nat.zero_le i) hi'
      have hchk1 : m1_checkT1_i i = true := (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 0) (m1_t1_0_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 1) (m1_t1_1_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 2) (m1_t1_2_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 3) (m1_t1_3_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 4) (m1_t1_4_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 5) (m1_t1_5_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 6) (m1_t1_6_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 7) (m1_t1_7_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 8) (m1_t1_8_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 9) (m1_t1_9_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 10) (m1_t1_10_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 11) (m1_t1_11_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 12) (m1_t1_12_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 13) (m1_t1_13_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 14) (m1_t1_14_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 15) (m1_t1_15_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 16) (m1_t1_16_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 17) (m1_t1_17_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 18) (m1_t1_18_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 19) (m1_t1_19_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 20) (m1_t1_20_ok) (prop_of_all_cons (P := fun i => m1_checkT1_i i = true) (k := 21) (m1_t1_21_ok) ((fun _ h1 h2 => (by dsimp only [m1_d] at h2; omega : False).elim)))))))))))))))))))))))) i (Nat.zero_le i) hi'
      exact evalT1_eq_sum_of_t2 (by decide) (by decide) Z m1_wOf m1_Psp m1_Psp_len m1_Psp_bounds i hi'
        m1_t2All[i]! m1_t1All[i]! (m1_t2_keys_ok i hi') (m1_t2_bounds_ok i hi') (m1_t1_bounds_ok i hi') hchk2 hchk1
    have htrip : (∑ i ∈ Finset.range m1_d, evalSparseDot Z m1_Psp[i]! * evalT1List Z m1_t1All[i]!) =
        ∑ i ∈ Finset.range m1_d, ∑ j ∈ Finset.range m1_d, ∑ l ∈ Finset.range m1_d,
          m1_wOf i j l * (evalSparseDot Z m1_Psp[i]! * evalSparseDot Z m1_Psp[j]! * evalSparseDot Z m1_Psp[l]!) := by
      rw [sum_triple_symm_eq m1_wOf (wOf_symm m1_allowed)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ht1_sum i hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun dj _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun dl _ => by ring
    rw [htrip, sum_allowed_triple_eq m1_allowed_nodup m1_allowed_lt M hsupp, m1_allowed_len, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl => ?_
    rw [hPeq i (Finset.mem_range.mp hi), hPeq j (Finset.mem_range.mp hj), hPeq l (Finset.mem_range.mp hl)]
    dsimp only [m1_wOf]; ring
  have hcf_le : m1_cf * evalMonTrie Z (ofSparse10 m1_fFinal) 0 m1_mon3 ≤ m1_rhs * (t : Int) ^ 3 := by
    have hcAz_nn : 0 ≤ m1_cAzDm2 := by decide +kernel
    linarith [mul_nonneg hcAz_nn haz_nn]
  rw [hf_eq] at hcf_le
  dsimp only [m1_cf, m1_rhs, m1_Dm] at hcf_le
  norm_num at hcf_le
  push_cast
  ring_nf at hcf_le ⊢
  linarith

/-! ### Canonical Mask `oid = 2` (`d = 26`, `kp1 = 17`, `D_m = 5`) -/
private lemma m2_allowed_nodup : m2_allowed.Nodup := by decide +kernel
private lemma m2_allowed_lt : ∀ p ∈ m2_allowed, p < 36 := by
  have h : m2_allowed.all (fun p => decide (p < 36)) = true := by decide +kernel
  intro p hp; exact decide_eq_true_iff.mp (List.all_eq_true.mp h p hp)
private lemma m2_allowed_len : m2_allowed.length = m2_d := by decide +kernel
private lemma m2_Psp_len : m2_Psp.length = m2_d := by decide +kernel
private lemma m2_qrows_len : m2_qrows.length = m2_d := by decide +kernel
private lemma m2_t1All_len : m2_t1All.length = m2_d := by decide +kernel
private lemma m2_az_bounds : ∀ e ∈ m2_Psp.zip m2_qrows,
    (∀ p ∈ e.1, p.1 < m2_kp1) ∧ e.2.length ≤ m2_kp1 ∧
    (∀ a (ha : a < e.2.length), a + (e.2[a]'ha).length ≤ m2_kp1) := by
  have h : (m2_Psp.zip m2_qrows).all (fun e =>
      e.1.all (fun p => decide (p.1 < m2_kp1)) && decide (e.2.length ≤ m2_kp1) &&
      (List.range e.2.length).all (fun a => decide (a + e.2[a]!.length ≤ m2_kp1))) = true := by decide +kernel
  intro e he; have h' := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h'
  refine ⟨h'.1.1, h'.1.2, fun a ha => ?_⟩
  have := h'.2 a ha; rwa [getElem!_pos e.2 a ha] at this
private lemma m2_f_bounds : ∀ pr ∈ m2_Psp.zip m2_t1All,
    (∀ p ∈ pr.1, p.1 < m2_kp1) ∧ (∀ q ∈ pr.2, q.1 < m2_kp1 ∧ q.2.1 < m2_kp1) := by
  have h : (m2_Psp.zip m2_t1All).all (fun pr =>
      pr.1.all (fun p => decide (p.1 < m2_kp1)) &&
      pr.2.all (fun q => decide (q.1 < m2_kp1 ∧ q.2.1 < m2_kp1))) = true := by decide +kernel
  intro pr hpr; have h' := List.all_eq_true.mp h pr hpr
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h'
  exact h'
private lemma m2_Psp_bounds : ∀ r ∈ m2_Psp, ∀ p ∈ r, p.1 < m2_kp1 := by
  have h : m2_Psp.all (fun r => r.all (fun p => decide (p.1 < m2_kp1))) = true := by decide +kernel
  intro r hr p hp; exact decide_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp h r hr) p hp)
private lemma m2_t2_keys_ok : ∀ i, i < m2_d →
    m2_t2All[i]!.map Prod.fst = (List.range (m2_d - i)).map (i + ·) := by
  have h : (List.range m2_d).all (fun i => decide (m2_t2All[i]!.map Prod.fst = (List.range (m2_d - i)).map (i + ·))) = true := by decide +kernel
  intro i hi; exact decide_eq_true_iff.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
private lemma m2_t2_bounds_ok : ∀ i, i < m2_d → ∀ jr ∈ m2_t2All[i]!, ∀ p ∈ jr.2, p.1 < m2_kp1 := by
  have h : (List.range m2_d).all (fun i => m2_t2All[i]!.all (fun jr => jr.2.all (fun p => decide (p.1 < m2_kp1)))) = true := by decide +kernel
  intro i hi jr hjr p hp
  exact decide_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) jr hjr) p hp)
private lemma m2_t1_bounds_ok : ∀ i, i < m2_d → ∀ p ∈ m2_t1All[i]!, p.1 < m2_kp1 ∧ p.2.1 < m2_kp1 := by
  have h : (List.range m2_d).all (fun i => m2_t1All[i]!.all (fun p => decide (p.1 < m2_kp1 ∧ p.2.1 < m2_kp1))) = true := by decide +kernel
  intro i hi p hp
  exact decide_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) p hp)

private lemma m2_az_eval_eq (Z : Fin m2_kp1 → Int) :
    evalMonTrie Z (ofSparse10 m2_azFinal) 0 m2_mon3 = evalAzList Z (m2_Psp.zip m2_qrows) := by
  have s0 : evalMonTrie Z (ofSparse10 []) 0 m2_mon3 = evalAzList Z ((m2_Psp.zip m2_qrows).take 0) := by
    simp [ofSparse10, evalMonTrie_zeroTrie, evalAzList]
  have s1 := evalAzBatch_step Z m2_mon3_ok (m2_Psp.zip m2_qrows) m2_az_bounds 0 2 [] m2_az_s1 s0 m2_az_b0_ok
  have s2 := evalAzBatch_step Z m2_mon3_ok (m2_Psp.zip m2_qrows) m2_az_bounds 2 2 m2_az_s1 m2_az_s2 s1 m2_az_b1_ok
  have s3 := evalAzBatch_step Z m2_mon3_ok (m2_Psp.zip m2_qrows) m2_az_bounds 4 2 m2_az_s2 m2_az_s3 s2 m2_az_b2_ok
  have s4 := evalAzBatch_step Z m2_mon3_ok (m2_Psp.zip m2_qrows) m2_az_bounds 6 2 m2_az_s3 m2_az_s4 s3 m2_az_b3_ok
  have s5 := evalAzBatch_step Z m2_mon3_ok (m2_Psp.zip m2_qrows) m2_az_bounds 8 2 m2_az_s4 m2_az_s5 s4 m2_az_b4_ok
  have s6 := evalAzBatch_step Z m2_mon3_ok (m2_Psp.zip m2_qrows) m2_az_bounds 10 2 m2_az_s5 m2_az_s6 s5 m2_az_b5_ok
  have s7 := evalAzBatch_step Z m2_mon3_ok (m2_Psp.zip m2_qrows) m2_az_bounds 12 2 m2_az_s6 m2_az_s7 s6 m2_az_b6_ok
  have s8 := evalAzBatch_step Z m2_mon3_ok (m2_Psp.zip m2_qrows) m2_az_bounds 14 2 m2_az_s7 m2_az_s8 s7 m2_az_b7_ok
  have s9 := evalAzBatch_step Z m2_mon3_ok (m2_Psp.zip m2_qrows) m2_az_bounds 16 2 m2_az_s8 m2_az_s9 s8 m2_az_b8_ok
  have s10 := evalAzBatch_step Z m2_mon3_ok (m2_Psp.zip m2_qrows) m2_az_bounds 18 2 m2_az_s9 m2_az_s10 s9 m2_az_b9_ok
  have s11 := evalAzBatch_step Z m2_mon3_ok (m2_Psp.zip m2_qrows) m2_az_bounds 20 2 m2_az_s10 m2_az_s11 s10 m2_az_b10_ok
  have s12 := evalAzBatch_step Z m2_mon3_ok (m2_Psp.zip m2_qrows) m2_az_bounds 22 2 m2_az_s11 m2_az_s12 s11 m2_az_b11_ok
  have s13 := evalAzBatch_step Z m2_mon3_ok (m2_Psp.zip m2_qrows) m2_az_bounds 24 2 m2_az_s12 m2_azFinal s12 m2_az_b12_ok
  have hlen : (m2_Psp.zip m2_qrows).length = 26 := by simp [List.length_zip, m2_Psp_len, m2_qrows_len, m2_d]
  have htake : (m2_Psp.zip m2_qrows).take 26 = m2_Psp.zip m2_qrows := List.take_of_length_le (by omega)
  simpa [htake] using s13

private lemma m2_f_eval_eq (Z : Fin m2_kp1 → Int) :
    evalMonTrie Z (ofSparse10 m2_fFinal) 0 m2_mon3 = evalFList Z (m2_Psp.zip m2_t1All) := by
  have s0 : evalMonTrie Z (ofSparse10 []) 0 m2_mon3 = evalFList Z ((m2_Psp.zip m2_t1All).take 0) := by
    simp [ofSparse10, evalMonTrie_zeroTrie, evalFList]
  have s1 := evalFBatch_step Z m2_mon3_ok (m2_Psp.zip m2_t1All) m2_f_bounds 0 3 [] m2_f_s1 s0 m2_f_b0_ok
  have s2 := evalFBatch_step Z m2_mon3_ok (m2_Psp.zip m2_t1All) m2_f_bounds 3 3 m2_f_s1 m2_f_s2 s1 m2_f_b1_ok
  have s3 := evalFBatch_step Z m2_mon3_ok (m2_Psp.zip m2_t1All) m2_f_bounds 6 3 m2_f_s2 m2_f_s3 s2 m2_f_b2_ok
  have s4 := evalFBatch_step Z m2_mon3_ok (m2_Psp.zip m2_t1All) m2_f_bounds 9 3 m2_f_s3 m2_f_s4 s3 m2_f_b3_ok
  have s5 := evalFBatch_step Z m2_mon3_ok (m2_Psp.zip m2_t1All) m2_f_bounds 12 3 m2_f_s4 m2_f_s5 s4 m2_f_b4_ok
  have s6 := evalFBatch_step Z m2_mon3_ok (m2_Psp.zip m2_t1All) m2_f_bounds 15 3 m2_f_s5 m2_f_s6 s5 m2_f_b5_ok
  have s7 := evalFBatch_step Z m2_mon3_ok (m2_Psp.zip m2_t1All) m2_f_bounds 18 3 m2_f_s6 m2_f_s7 s6 m2_f_b6_ok
  have s8 := evalFBatch_step Z m2_mon3_ok (m2_Psp.zip m2_t1All) m2_f_bounds 21 3 m2_f_s7 m2_f_s8 s7 m2_f_b7_ok
  have s9 := evalFBatch_step Z m2_mon3_ok (m2_Psp.zip m2_t1All) m2_f_bounds 24 2 m2_f_s8 m2_fFinal s8 m2_f_b8_ok
  have hlen : (m2_Psp.zip m2_t1All).length = 26 := by simp [List.length_zip, m2_Psp_len, m2_t1All_len, m2_d]
  have htake : (m2_Psp.zip m2_t1All).take 26 = m2_Psp.zip m2_t1All := List.take_of_length_le (by omega)
  simpa [htake] using s9

theorem sos3_mask_bound_2 (t : Nat) (M : Nat → Int)
    (hnn : ∀ p < 36, 0 ≤ M p)
    (hsupp : ∀ p < 36, p ∉ m2_allowed → M p = 0)
    (hrow : ∀ a < 6, ∑ b ∈ Finset.range 6, M (a * 6 + b) = (t : Int))
    (hcol : ∀ b < 6, ∑ a ∈ Finset.range 6, M (a * 6 + b) = (t : Int)) :
    5000 * (∑ p1 ∈ Finset.range 36, ∑ p2 ∈ Finset.range 36, ∑ p3 ∈ Finset.range 36,
      dir3Weight p1 p2 p3 * (M p1 * M p2 * M p3)) ≤ 57149 * ((6 * t : Nat) : Int) ^ 3 := by
  have hMbox : ∀ p < 36, 0 ≤ M p ∧ M p ≤ (t : Int) := by
    intro p hp; refine ⟨hnn p hp, ?_⟩
    have hsr := hrow (p / 6) (by omega)
    have hle : M ((p / 6) * 6 + p % 6) ≤ ∑ b ∈ Finset.range 6, M ((p / 6) * 6 + b) :=
      Finset.single_le_sum (fun b hb => hnn _ (by have := Finset.mem_range.mp hb; omega)) (Finset.mem_range.mpr (by omega))
    rw [show (p / 6) * 6 + p % 6 = p by omega] at hle; omega
  set Z := mkBirkhoffZ m2_kp1 m2_Dm m2_allowed m2_freeCols m2_m0 M t
  have hZbox := mkBirkhoffZ_box m2_box_ok M t hMbox
  have hZ0 : Z ⟨0, by decide⟩ = (m2_Dm : Int) * (t : Int) := by simp [Z, mkBirkhoffZ]
  have hres := residual_le_bound (by decide : 0 < m2_kp1) Z t m2_Dm hZ0 m2_B (by decide +kernel) hZbox
    m2_cAzDm2 m2_cf (ofSparse10 m2_azFinal) (ofSparse10 m2_fFinal) m2_mon3
    (fun _ => (by decide : m2_mon3[0]'(Nat.zero_lt_succ _) = (0, 0, 0))) (fun p hp => decide_eq_true_iff.mp (List.all_eq_true.mp m2_mon3_bounds p hp))
  have hbound : residualBoundFromTries m2_cAzDm2 m2_cf ((m2_Dm : Int) ^ 3) m2_B
      (ofSparse10 m2_azFinal) (ofSparse10 m2_fFinal) 0 m2_mon3 ≤ m2_rhs :=
    decide_eq_true_iff.mp m2_bound_ok
  have ht3_nn : (0 : Int) ≤ (t : Int) ^ 3 := pow_nonneg (Int.natCast_nonneg t) 3
  have hres_le : m2_cAzDm2 * evalMonTrie Z (ofSparse10 m2_azFinal) 0 m2_mon3 +
      m2_cf * evalMonTrie Z (ofSparse10 m2_fFinal) 0 m2_mon3 ≤ m2_rhs * (t : Int) ^ 3 :=
    le_trans hres (mul_le_mul_of_nonneg_right hbound ht3_nn)
  have hPeq : ∀ e, e < m2_d → evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]! :=
    fun e he => (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 0) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_0_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 1) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_1_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 2) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_2_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 3) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_3_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 4) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_4_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 5) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_5_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 6) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_6_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 7) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_7_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 8) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_8_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 9) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_9_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 10) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_10_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 11) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_11_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 12) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_12_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 13) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_13_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 14) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_14_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 15) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_15_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 16) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_16_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 17) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_17_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 18) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_18_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 19) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_19_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 20) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_20_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 21) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_21_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 22) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_22_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 23) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_23_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 24) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_24_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m2_Psp[e]! = ((m2_Dm : Int) * (m2_Dm : Int)) * M m2_allowed[e]!) (k := 25) (evalSparseDot_eq_of_checkEdgeAffine m2_allowed_nodup m2_allowed_lt m2_aff_25_ok M t hsupp hrow hcol) ((fun _ h1 h2 => (by dsimp only [m2_d] at h2; omega : False).elim)))))))))))))))))))))))))))) e (Nat.zero_le e) he
  have haz_nn : 0 ≤ evalMonTrie Z (ofSparse10 m2_azFinal) 0 m2_mon3 := by
    rw [m2_az_eval_eq]
    apply evalAzList_zip_nonneg Z m2_Psp m2_qrows (by rw [m2_Psp_len, m2_qrows_len])
    intro e he; rw [m2_Psp_len] at he
    refine ⟨?_, ?_⟩
    · rw [hPeq e he]
      exact mul_nonneg (mul_self_nonneg (m2_Dm : Int)) (hnn _ (m2_allowed_lt _ (by rw [getElem!_pos m2_allowed e (by rw [m2_allowed_len]; exact he)]; exact List.getElem_mem _)))
    · exact (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 0) ((evalQRowsUpper_eq_LDLT Z m2_ld_0 m2_qr_0 m2_ld_0_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 1) ((evalQRowsUpper_eq_LDLT Z m2_ld_1 m2_qr_1 m2_ld_1_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 2) ((evalQRowsUpper_eq_LDLT Z m2_ld_2 m2_qr_2 m2_ld_2_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 3) ((evalQRowsUpper_eq_LDLT Z m2_ld_3 m2_qr_3 m2_ld_3_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 4) ((evalQRowsUpper_eq_LDLT Z m2_ld_4 m2_qr_4 m2_ld_4_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 5) ((evalQRowsUpper_eq_LDLT Z m2_ld_5 m2_qr_5 m2_ld_5_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 6) ((evalQRowsUpper_eq_LDLT Z m2_ld_6 m2_qr_6 m2_ld_6_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 7) ((evalQRowsUpper_eq_LDLT Z m2_ld_7 m2_qr_7 m2_ld_7_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 8) ((evalQRowsUpper_eq_LDLT Z m2_ld_8 m2_qr_8 m2_ld_8_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 9) ((evalQRowsUpper_eq_LDLT Z m2_ld_9 m2_qr_9 m2_ld_9_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 10) ((evalQRowsUpper_eq_LDLT Z m2_ld_10 m2_qr_10 m2_ld_10_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 11) ((evalQRowsUpper_eq_LDLT Z m2_ld_11 m2_qr_11 m2_ld_11_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 12) ((evalQRowsUpper_eq_LDLT Z m2_ld_12 m2_qr_12 m2_ld_12_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 13) ((evalQRowsUpper_eq_LDLT Z m2_ld_13 m2_qr_13 m2_ld_13_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 14) ((evalQRowsUpper_eq_LDLT Z m2_ld_14 m2_qr_14 m2_ld_14_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 15) ((evalQRowsUpper_eq_LDLT Z m2_ld_15 m2_qr_15 m2_ld_15_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 16) ((evalQRowsUpper_eq_LDLT Z m2_ld_16 m2_qr_16 m2_ld_16_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 17) ((evalQRowsUpper_eq_LDLT Z m2_ld_17 m2_qr_17 m2_ld_17_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 18) ((evalQRowsUpper_eq_LDLT Z m2_ld_18 m2_qr_18 m2_ld_18_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 19) ((evalQRowsUpper_eq_LDLT Z m2_ld_19 m2_qr_19 m2_ld_19_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 20) ((evalQRowsUpper_eq_LDLT Z m2_ld_20 m2_qr_20 m2_ld_20_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 21) ((evalQRowsUpper_eq_LDLT Z m2_ld_21 m2_qr_21 m2_ld_21_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 22) ((evalQRowsUpper_eq_LDLT Z m2_ld_22 m2_qr_22 m2_ld_22_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 23) ((evalQRowsUpper_eq_LDLT Z m2_ld_23 m2_qr_23 m2_ld_23_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 24) ((evalQRowsUpper_eq_LDLT Z m2_ld_24 m2_qr_24 m2_ld_24_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m2_qrows[e]!) (k := 25) ((evalQRowsUpper_eq_LDLT Z m2_ld_25 m2_qr_25 m2_ld_25_ok).2) ((fun _ h1 h2 => (by dsimp only [m2_d] at h2; omega : False).elim)))))))))))))))))))))))))))) e (Nat.zero_le e) he
  have hf_eq : evalMonTrie Z (ofSparse10 m2_fFinal) 0 m2_mon3 =
      ((m2_Dm : Int) ^ 6) * (∑ p1 ∈ Finset.range 36, ∑ p2 ∈ Finset.range 36, ∑ p3 ∈ Finset.range 36,
        dir3Weight p1 p2 p3 * (M p1 * M p2 * M p3)) := by
    rw [m2_f_eval_eq, evalFList_zip_eq_sum Z m2_Psp m2_t1All (by rw [m2_Psp_len, m2_t1All_len]), m2_Psp_len]
    have ht1_sum : ∀ i ∈ Finset.range m2_d, evalT1List Z m2_t1All[i]! =
        ∑ dj ∈ Finset.range (m2_d - i), ∑ dl ∈ Finset.range (m2_d - (i + dj)),
          mult3 i (i + dj) (i + dj + dl) * m2_wOf i (i + dj) (i + dj + dl) *
            (evalSparseDot Z m2_Psp[i + dj]! * evalSparseDot Z m2_Psp[i + dj + dl]!) := by
      intro i hi; have hi' := Finset.mem_range.mp hi
      have hchk2 : m2_checkT2_i i = true := (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 0) (m2_t2_0_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 1) (m2_t2_1_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 2) (m2_t2_2_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 3) (m2_t2_3_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 4) (m2_t2_4_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 5) (m2_t2_5_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 6) (m2_t2_6_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 7) (m2_t2_7_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 8) (m2_t2_8_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 9) (m2_t2_9_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 10) (m2_t2_10_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 11) (m2_t2_11_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 12) (m2_t2_12_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 13) (m2_t2_13_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 14) (m2_t2_14_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 15) (m2_t2_15_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 16) (m2_t2_16_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 17) (m2_t2_17_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 18) (m2_t2_18_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 19) (m2_t2_19_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 20) (m2_t2_20_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 21) (m2_t2_21_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 22) (m2_t2_22_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 23) (m2_t2_23_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 24) (m2_t2_24_ok) (prop_of_all_cons (P := fun i => m2_checkT2_i i = true) (k := 25) (m2_t2_25_ok) ((fun _ h1 h2 => (by dsimp only [m2_d] at h2; omega : False).elim)))))))))))))))))))))))))))) i (Nat.zero_le i) hi'
      have hchk1 : m2_checkT1_i i = true := (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 0) (m2_t1_0_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 1) (m2_t1_1_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 2) (m2_t1_2_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 3) (m2_t1_3_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 4) (m2_t1_4_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 5) (m2_t1_5_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 6) (m2_t1_6_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 7) (m2_t1_7_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 8) (m2_t1_8_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 9) (m2_t1_9_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 10) (m2_t1_10_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 11) (m2_t1_11_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 12) (m2_t1_12_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 13) (m2_t1_13_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 14) (m2_t1_14_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 15) (m2_t1_15_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 16) (m2_t1_16_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 17) (m2_t1_17_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 18) (m2_t1_18_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 19) (m2_t1_19_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 20) (m2_t1_20_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 21) (m2_t1_21_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 22) (m2_t1_22_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 23) (m2_t1_23_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 24) (m2_t1_24_ok) (prop_of_all_cons (P := fun i => m2_checkT1_i i = true) (k := 25) (m2_t1_25_ok) ((fun _ h1 h2 => (by dsimp only [m2_d] at h2; omega : False).elim)))))))))))))))))))))))))))) i (Nat.zero_le i) hi'
      exact evalT1_eq_sum_of_t2 (by decide) (by decide) Z m2_wOf m2_Psp m2_Psp_len m2_Psp_bounds i hi'
        m2_t2All[i]! m2_t1All[i]! (m2_t2_keys_ok i hi') (m2_t2_bounds_ok i hi') (m2_t1_bounds_ok i hi') hchk2 hchk1
    have htrip : (∑ i ∈ Finset.range m2_d, evalSparseDot Z m2_Psp[i]! * evalT1List Z m2_t1All[i]!) =
        ∑ i ∈ Finset.range m2_d, ∑ j ∈ Finset.range m2_d, ∑ l ∈ Finset.range m2_d,
          m2_wOf i j l * (evalSparseDot Z m2_Psp[i]! * evalSparseDot Z m2_Psp[j]! * evalSparseDot Z m2_Psp[l]!) := by
      rw [sum_triple_symm_eq m2_wOf (wOf_symm m2_allowed)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ht1_sum i hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun dj _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun dl _ => by ring
    rw [htrip, sum_allowed_triple_eq m2_allowed_nodup m2_allowed_lt M hsupp, m2_allowed_len, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl => ?_
    rw [hPeq i (Finset.mem_range.mp hi), hPeq j (Finset.mem_range.mp hj), hPeq l (Finset.mem_range.mp hl)]
    dsimp only [m2_wOf]; ring
  have hcf_le : m2_cf * evalMonTrie Z (ofSparse10 m2_fFinal) 0 m2_mon3 ≤ m2_rhs * (t : Int) ^ 3 := by
    have hcAz_nn : 0 ≤ m2_cAzDm2 := by decide +kernel
    linarith [mul_nonneg hcAz_nn haz_nn]
  rw [hf_eq] at hcf_le
  dsimp only [m2_cf, m2_rhs, m2_Dm] at hcf_le
  norm_num at hcf_le
  push_cast
  ring_nf at hcf_le ⊢
  linarith

/-! ### Canonical Mask `oid = 3` (`d = 18`, `kp1 = 9`, `D_m = 3`) -/
private lemma m3_allowed_nodup : m3_allowed.Nodup := by decide +kernel
private lemma m3_allowed_lt : ∀ p ∈ m3_allowed, p < 36 := by
  have h : m3_allowed.all (fun p => decide (p < 36)) = true := by decide +kernel
  intro p hp; exact decide_eq_true_iff.mp (List.all_eq_true.mp h p hp)
private lemma m3_allowed_len : m3_allowed.length = m3_d := by decide +kernel
private lemma m3_Psp_len : m3_Psp.length = m3_d := by decide +kernel
private lemma m3_qrows_len : m3_qrows.length = m3_d := by decide +kernel
private lemma m3_t1All_len : m3_t1All.length = m3_d := by decide +kernel
private lemma m3_az_bounds : ∀ e ∈ m3_Psp.zip m3_qrows,
    (∀ p ∈ e.1, p.1 < m3_kp1) ∧ e.2.length ≤ m3_kp1 ∧
    (∀ a (ha : a < e.2.length), a + (e.2[a]'ha).length ≤ m3_kp1) := by
  have h : (m3_Psp.zip m3_qrows).all (fun e =>
      e.1.all (fun p => decide (p.1 < m3_kp1)) && decide (e.2.length ≤ m3_kp1) &&
      (List.range e.2.length).all (fun a => decide (a + e.2[a]!.length ≤ m3_kp1))) = true := by decide +kernel
  intro e he; have h' := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h'
  refine ⟨h'.1.1, h'.1.2, fun a ha => ?_⟩
  have := h'.2 a ha; rwa [getElem!_pos e.2 a ha] at this
private lemma m3_f_bounds : ∀ pr ∈ m3_Psp.zip m3_t1All,
    (∀ p ∈ pr.1, p.1 < m3_kp1) ∧ (∀ q ∈ pr.2, q.1 < m3_kp1 ∧ q.2.1 < m3_kp1) := by
  have h : (m3_Psp.zip m3_t1All).all (fun pr =>
      pr.1.all (fun p => decide (p.1 < m3_kp1)) &&
      pr.2.all (fun q => decide (q.1 < m3_kp1 ∧ q.2.1 < m3_kp1))) = true := by decide +kernel
  intro pr hpr; have h' := List.all_eq_true.mp h pr hpr
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h'
  exact h'
private lemma m3_Psp_bounds : ∀ r ∈ m3_Psp, ∀ p ∈ r, p.1 < m3_kp1 := by
  have h : m3_Psp.all (fun r => r.all (fun p => decide (p.1 < m3_kp1))) = true := by decide +kernel
  intro r hr p hp; exact decide_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp h r hr) p hp)
private lemma m3_t2_keys_ok : ∀ i, i < m3_d →
    m3_t2All[i]!.map Prod.fst = (List.range (m3_d - i)).map (i + ·) := by
  have h : (List.range m3_d).all (fun i => decide (m3_t2All[i]!.map Prod.fst = (List.range (m3_d - i)).map (i + ·))) = true := by decide +kernel
  intro i hi; exact decide_eq_true_iff.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
private lemma m3_t2_bounds_ok : ∀ i, i < m3_d → ∀ jr ∈ m3_t2All[i]!, ∀ p ∈ jr.2, p.1 < m3_kp1 := by
  have h : (List.range m3_d).all (fun i => m3_t2All[i]!.all (fun jr => jr.2.all (fun p => decide (p.1 < m3_kp1)))) = true := by decide +kernel
  intro i hi jr hjr p hp
  exact decide_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) jr hjr) p hp)
private lemma m3_t1_bounds_ok : ∀ i, i < m3_d → ∀ p ∈ m3_t1All[i]!, p.1 < m3_kp1 ∧ p.2.1 < m3_kp1 := by
  have h : (List.range m3_d).all (fun i => m3_t1All[i]!.all (fun p => decide (p.1 < m3_kp1 ∧ p.2.1 < m3_kp1))) = true := by decide +kernel
  intro i hi p hp
  exact decide_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) p hp)

private lemma m3_az_eval_eq (Z : Fin m3_kp1 → Int) :
    evalMonTrie Z (ofSparse10 m3_azFinal) 0 m3_mon3 = evalAzList Z (m3_Psp.zip m3_qrows) := by
  have s0 : evalMonTrie Z (ofSparse10 []) 0 m3_mon3 = evalAzList Z ((m3_Psp.zip m3_qrows).take 0) := by
    simp [ofSparse10, evalMonTrie_zeroTrie, evalAzList]
  have s1 := evalAzBatch_step Z m3_mon3_ok (m3_Psp.zip m3_qrows) m3_az_bounds 0 2 [] m3_az_s1 s0 m3_az_b0_ok
  have s2 := evalAzBatch_step Z m3_mon3_ok (m3_Psp.zip m3_qrows) m3_az_bounds 2 2 m3_az_s1 m3_az_s2 s1 m3_az_b1_ok
  have s3 := evalAzBatch_step Z m3_mon3_ok (m3_Psp.zip m3_qrows) m3_az_bounds 4 2 m3_az_s2 m3_az_s3 s2 m3_az_b2_ok
  have s4 := evalAzBatch_step Z m3_mon3_ok (m3_Psp.zip m3_qrows) m3_az_bounds 6 2 m3_az_s3 m3_az_s4 s3 m3_az_b3_ok
  have s5 := evalAzBatch_step Z m3_mon3_ok (m3_Psp.zip m3_qrows) m3_az_bounds 8 2 m3_az_s4 m3_az_s5 s4 m3_az_b4_ok
  have s6 := evalAzBatch_step Z m3_mon3_ok (m3_Psp.zip m3_qrows) m3_az_bounds 10 2 m3_az_s5 m3_az_s6 s5 m3_az_b5_ok
  have s7 := evalAzBatch_step Z m3_mon3_ok (m3_Psp.zip m3_qrows) m3_az_bounds 12 2 m3_az_s6 m3_az_s7 s6 m3_az_b6_ok
  have s8 := evalAzBatch_step Z m3_mon3_ok (m3_Psp.zip m3_qrows) m3_az_bounds 14 2 m3_az_s7 m3_az_s8 s7 m3_az_b7_ok
  have s9 := evalAzBatch_step Z m3_mon3_ok (m3_Psp.zip m3_qrows) m3_az_bounds 16 2 m3_az_s8 m3_azFinal s8 m3_az_b8_ok
  have hlen : (m3_Psp.zip m3_qrows).length = 18 := by simp [List.length_zip, m3_Psp_len, m3_qrows_len, m3_d]
  have htake : (m3_Psp.zip m3_qrows).take 18 = m3_Psp.zip m3_qrows := List.take_of_length_le (by omega)
  simpa [htake] using s9

private lemma m3_f_eval_eq (Z : Fin m3_kp1 → Int) :
    evalMonTrie Z (ofSparse10 m3_fFinal) 0 m3_mon3 = evalFList Z (m3_Psp.zip m3_t1All) := by
  have s0 : evalMonTrie Z (ofSparse10 []) 0 m3_mon3 = evalFList Z ((m3_Psp.zip m3_t1All).take 0) := by
    simp [ofSparse10, evalMonTrie_zeroTrie, evalFList]
  have s1 := evalFBatch_step Z m3_mon3_ok (m3_Psp.zip m3_t1All) m3_f_bounds 0 3 [] m3_f_s1 s0 m3_f_b0_ok
  have s2 := evalFBatch_step Z m3_mon3_ok (m3_Psp.zip m3_t1All) m3_f_bounds 3 3 m3_f_s1 m3_f_s2 s1 m3_f_b1_ok
  have s3 := evalFBatch_step Z m3_mon3_ok (m3_Psp.zip m3_t1All) m3_f_bounds 6 3 m3_f_s2 m3_f_s3 s2 m3_f_b2_ok
  have s4 := evalFBatch_step Z m3_mon3_ok (m3_Psp.zip m3_t1All) m3_f_bounds 9 3 m3_f_s3 m3_f_s4 s3 m3_f_b3_ok
  have s5 := evalFBatch_step Z m3_mon3_ok (m3_Psp.zip m3_t1All) m3_f_bounds 12 3 m3_f_s4 m3_f_s5 s4 m3_f_b4_ok
  have s6 := evalFBatch_step Z m3_mon3_ok (m3_Psp.zip m3_t1All) m3_f_bounds 15 3 m3_f_s5 m3_fFinal s5 m3_f_b5_ok
  have hlen : (m3_Psp.zip m3_t1All).length = 18 := by simp [List.length_zip, m3_Psp_len, m3_t1All_len, m3_d]
  have htake : (m3_Psp.zip m3_t1All).take 18 = m3_Psp.zip m3_t1All := List.take_of_length_le (by omega)
  simpa [htake] using s6

theorem sos3_mask_bound_3 (t : Nat) (M : Nat → Int)
    (hnn : ∀ p < 36, 0 ≤ M p)
    (hsupp : ∀ p < 36, p ∉ m3_allowed → M p = 0)
    (hrow : ∀ a < 6, ∑ b ∈ Finset.range 6, M (a * 6 + b) = (t : Int))
    (hcol : ∀ b < 6, ∑ a ∈ Finset.range 6, M (a * 6 + b) = (t : Int)) :
    5000 * (∑ p1 ∈ Finset.range 36, ∑ p2 ∈ Finset.range 36, ∑ p3 ∈ Finset.range 36,
      dir3Weight p1 p2 p3 * (M p1 * M p2 * M p3)) ≤ 57149 * ((6 * t : Nat) : Int) ^ 3 := by
  have hMbox : ∀ p < 36, 0 ≤ M p ∧ M p ≤ (t : Int) := by
    intro p hp; refine ⟨hnn p hp, ?_⟩
    have hsr := hrow (p / 6) (by omega)
    have hle : M ((p / 6) * 6 + p % 6) ≤ ∑ b ∈ Finset.range 6, M ((p / 6) * 6 + b) :=
      Finset.single_le_sum (fun b hb => hnn _ (by have := Finset.mem_range.mp hb; omega)) (Finset.mem_range.mpr (by omega))
    rw [show (p / 6) * 6 + p % 6 = p by omega] at hle; omega
  set Z := mkBirkhoffZ m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 M t
  have hZbox := mkBirkhoffZ_box m3_box_ok M t hMbox
  have hZ0 : Z ⟨0, by decide⟩ = (m3_Dm : Int) * (t : Int) := by simp [Z, mkBirkhoffZ]
  have hres := residual_le_bound (by decide : 0 < m3_kp1) Z t m3_Dm hZ0 m3_B (by decide +kernel) hZbox
    m3_cAzDm2 m3_cf (ofSparse10 m3_azFinal) (ofSparse10 m3_fFinal) m3_mon3
    (fun _ => (by decide : m3_mon3[0]'(Nat.zero_lt_succ _) = (0, 0, 0))) (fun p hp => decide_eq_true_iff.mp (List.all_eq_true.mp m3_mon3_bounds p hp))
  have hbound : residualBoundFromTries m3_cAzDm2 m3_cf ((m3_Dm : Int) ^ 3) m3_B
      (ofSparse10 m3_azFinal) (ofSparse10 m3_fFinal) 0 m3_mon3 ≤ m3_rhs :=
    decide_eq_true_iff.mp m3_bound_ok
  have ht3_nn : (0 : Int) ≤ (t : Int) ^ 3 := pow_nonneg (Int.natCast_nonneg t) 3
  have hres_le : m3_cAzDm2 * evalMonTrie Z (ofSparse10 m3_azFinal) 0 m3_mon3 +
      m3_cf * evalMonTrie Z (ofSparse10 m3_fFinal) 0 m3_mon3 ≤ m3_rhs * (t : Int) ^ 3 :=
    le_trans hres (mul_le_mul_of_nonneg_right hbound ht3_nn)
  have hPeq : ∀ e, e < m3_d → evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]! :=
    fun e he => (prop_of_all_cons (P := fun e => evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]!) (k := 0) (evalSparseDot_eq_of_checkEdgeAffine m3_allowed_nodup m3_allowed_lt m3_aff_0_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]!) (k := 1) (evalSparseDot_eq_of_checkEdgeAffine m3_allowed_nodup m3_allowed_lt m3_aff_1_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]!) (k := 2) (evalSparseDot_eq_of_checkEdgeAffine m3_allowed_nodup m3_allowed_lt m3_aff_2_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]!) (k := 3) (evalSparseDot_eq_of_checkEdgeAffine m3_allowed_nodup m3_allowed_lt m3_aff_3_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]!) (k := 4) (evalSparseDot_eq_of_checkEdgeAffine m3_allowed_nodup m3_allowed_lt m3_aff_4_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]!) (k := 5) (evalSparseDot_eq_of_checkEdgeAffine m3_allowed_nodup m3_allowed_lt m3_aff_5_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]!) (k := 6) (evalSparseDot_eq_of_checkEdgeAffine m3_allowed_nodup m3_allowed_lt m3_aff_6_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]!) (k := 7) (evalSparseDot_eq_of_checkEdgeAffine m3_allowed_nodup m3_allowed_lt m3_aff_7_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]!) (k := 8) (evalSparseDot_eq_of_checkEdgeAffine m3_allowed_nodup m3_allowed_lt m3_aff_8_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]!) (k := 9) (evalSparseDot_eq_of_checkEdgeAffine m3_allowed_nodup m3_allowed_lt m3_aff_9_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]!) (k := 10) (evalSparseDot_eq_of_checkEdgeAffine m3_allowed_nodup m3_allowed_lt m3_aff_10_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]!) (k := 11) (evalSparseDot_eq_of_checkEdgeAffine m3_allowed_nodup m3_allowed_lt m3_aff_11_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]!) (k := 12) (evalSparseDot_eq_of_checkEdgeAffine m3_allowed_nodup m3_allowed_lt m3_aff_12_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]!) (k := 13) (evalSparseDot_eq_of_checkEdgeAffine m3_allowed_nodup m3_allowed_lt m3_aff_13_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]!) (k := 14) (evalSparseDot_eq_of_checkEdgeAffine m3_allowed_nodup m3_allowed_lt m3_aff_14_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]!) (k := 15) (evalSparseDot_eq_of_checkEdgeAffine m3_allowed_nodup m3_allowed_lt m3_aff_15_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]!) (k := 16) (evalSparseDot_eq_of_checkEdgeAffine m3_allowed_nodup m3_allowed_lt m3_aff_16_ok M t hsupp hrow hcol) (prop_of_all_cons (P := fun e => evalSparseDot Z m3_Psp[e]! = ((m3_Dm : Int) * (m3_Dm : Int)) * M m3_allowed[e]!) (k := 17) (evalSparseDot_eq_of_checkEdgeAffine m3_allowed_nodup m3_allowed_lt m3_aff_17_ok M t hsupp hrow hcol) ((fun _ h1 h2 => (by dsimp only [m3_d] at h2; omega : False).elim)))))))))))))))))))) e (Nat.zero_le e) he
  have haz_nn : 0 ≤ evalMonTrie Z (ofSparse10 m3_azFinal) 0 m3_mon3 := by
    rw [m3_az_eval_eq]
    apply evalAzList_zip_nonneg Z m3_Psp m3_qrows (by rw [m3_Psp_len, m3_qrows_len])
    intro e he; rw [m3_Psp_len] at he
    refine ⟨?_, ?_⟩
    · rw [hPeq e he]
      exact mul_nonneg (mul_self_nonneg (m3_Dm : Int)) (hnn _ (m3_allowed_lt _ (by rw [getElem!_pos m3_allowed e (by rw [m3_allowed_len]; exact he)]; exact List.getElem_mem _)))
    · exact (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m3_qrows[e]!) (k := 0) ((evalQRowsUpper_eq_LDLT Z m3_ld_0 m3_qr_0 m3_ld_0_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m3_qrows[e]!) (k := 1) ((evalQRowsUpper_eq_LDLT Z m3_ld_1 m3_qr_1 m3_ld_1_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m3_qrows[e]!) (k := 2) ((evalQRowsUpper_eq_LDLT Z m3_ld_2 m3_qr_2 m3_ld_2_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m3_qrows[e]!) (k := 3) ((evalQRowsUpper_eq_LDLT Z m3_ld_3 m3_qr_3 m3_ld_3_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m3_qrows[e]!) (k := 4) ((evalQRowsUpper_eq_LDLT Z m3_ld_4 m3_qr_4 m3_ld_4_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m3_qrows[e]!) (k := 5) ((evalQRowsUpper_eq_LDLT Z m3_ld_5 m3_qr_5 m3_ld_5_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m3_qrows[e]!) (k := 6) ((evalQRowsUpper_eq_LDLT Z m3_ld_6 m3_qr_6 m3_ld_6_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m3_qrows[e]!) (k := 7) ((evalQRowsUpper_eq_LDLT Z m3_ld_7 m3_qr_7 m3_ld_7_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m3_qrows[e]!) (k := 8) ((evalQRowsUpper_eq_LDLT Z m3_ld_8 m3_qr_8 m3_ld_8_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m3_qrows[e]!) (k := 9) ((evalQRowsUpper_eq_LDLT Z m3_ld_9 m3_qr_9 m3_ld_9_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m3_qrows[e]!) (k := 10) ((evalQRowsUpper_eq_LDLT Z m3_ld_10 m3_qr_10 m3_ld_10_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m3_qrows[e]!) (k := 11) ((evalQRowsUpper_eq_LDLT Z m3_ld_11 m3_qr_11 m3_ld_11_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m3_qrows[e]!) (k := 12) ((evalQRowsUpper_eq_LDLT Z m3_ld_12 m3_qr_12 m3_ld_12_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m3_qrows[e]!) (k := 13) ((evalQRowsUpper_eq_LDLT Z m3_ld_13 m3_qr_13 m3_ld_13_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m3_qrows[e]!) (k := 14) ((evalQRowsUpper_eq_LDLT Z m3_ld_14 m3_qr_14 m3_ld_14_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m3_qrows[e]!) (k := 15) ((evalQRowsUpper_eq_LDLT Z m3_ld_15 m3_qr_15 m3_ld_15_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m3_qrows[e]!) (k := 16) ((evalQRowsUpper_eq_LDLT Z m3_ld_16 m3_qr_16 m3_ld_16_ok).2) (prop_of_all_cons (P := fun e => 0 ≤ evalQRowsUpper Z 0 m3_qrows[e]!) (k := 17) ((evalQRowsUpper_eq_LDLT Z m3_ld_17 m3_qr_17 m3_ld_17_ok).2) ((fun _ h1 h2 => (by dsimp only [m3_d] at h2; omega : False).elim)))))))))))))))))))) e (Nat.zero_le e) he
  have hf_eq : evalMonTrie Z (ofSparse10 m3_fFinal) 0 m3_mon3 =
      ((m3_Dm : Int) ^ 6) * (∑ p1 ∈ Finset.range 36, ∑ p2 ∈ Finset.range 36, ∑ p3 ∈ Finset.range 36,
        dir3Weight p1 p2 p3 * (M p1 * M p2 * M p3)) := by
    rw [m3_f_eval_eq, evalFList_zip_eq_sum Z m3_Psp m3_t1All (by rw [m3_Psp_len, m3_t1All_len]), m3_Psp_len]
    have ht1_sum : ∀ i ∈ Finset.range m3_d, evalT1List Z m3_t1All[i]! =
        ∑ dj ∈ Finset.range (m3_d - i), ∑ dl ∈ Finset.range (m3_d - (i + dj)),
          mult3 i (i + dj) (i + dj + dl) * m3_wOf i (i + dj) (i + dj + dl) *
            (evalSparseDot Z m3_Psp[i + dj]! * evalSparseDot Z m3_Psp[i + dj + dl]!) := by
      intro i hi; have hi' := Finset.mem_range.mp hi
      have hchk2 : m3_checkT2_i i = true := (prop_of_all_cons (P := fun i => m3_checkT2_i i = true) (k := 0) (m3_t2_0_ok) (prop_of_all_cons (P := fun i => m3_checkT2_i i = true) (k := 1) (m3_t2_1_ok) (prop_of_all_cons (P := fun i => m3_checkT2_i i = true) (k := 2) (m3_t2_2_ok) (prop_of_all_cons (P := fun i => m3_checkT2_i i = true) (k := 3) (m3_t2_3_ok) (prop_of_all_cons (P := fun i => m3_checkT2_i i = true) (k := 4) (m3_t2_4_ok) (prop_of_all_cons (P := fun i => m3_checkT2_i i = true) (k := 5) (m3_t2_5_ok) (prop_of_all_cons (P := fun i => m3_checkT2_i i = true) (k := 6) (m3_t2_6_ok) (prop_of_all_cons (P := fun i => m3_checkT2_i i = true) (k := 7) (m3_t2_7_ok) (prop_of_all_cons (P := fun i => m3_checkT2_i i = true) (k := 8) (m3_t2_8_ok) (prop_of_all_cons (P := fun i => m3_checkT2_i i = true) (k := 9) (m3_t2_9_ok) (prop_of_all_cons (P := fun i => m3_checkT2_i i = true) (k := 10) (m3_t2_10_ok) (prop_of_all_cons (P := fun i => m3_checkT2_i i = true) (k := 11) (m3_t2_11_ok) (prop_of_all_cons (P := fun i => m3_checkT2_i i = true) (k := 12) (m3_t2_12_ok) (prop_of_all_cons (P := fun i => m3_checkT2_i i = true) (k := 13) (m3_t2_13_ok) (prop_of_all_cons (P := fun i => m3_checkT2_i i = true) (k := 14) (m3_t2_14_ok) (prop_of_all_cons (P := fun i => m3_checkT2_i i = true) (k := 15) (m3_t2_15_ok) (prop_of_all_cons (P := fun i => m3_checkT2_i i = true) (k := 16) (m3_t2_16_ok) (prop_of_all_cons (P := fun i => m3_checkT2_i i = true) (k := 17) (m3_t2_17_ok) ((fun _ h1 h2 => (by dsimp only [m3_d] at h2; omega : False).elim)))))))))))))))))))) i (Nat.zero_le i) hi'
      have hchk1 : m3_checkT1_i i = true := (prop_of_all_cons (P := fun i => m3_checkT1_i i = true) (k := 0) (m3_t1_0_ok) (prop_of_all_cons (P := fun i => m3_checkT1_i i = true) (k := 1) (m3_t1_1_ok) (prop_of_all_cons (P := fun i => m3_checkT1_i i = true) (k := 2) (m3_t1_2_ok) (prop_of_all_cons (P := fun i => m3_checkT1_i i = true) (k := 3) (m3_t1_3_ok) (prop_of_all_cons (P := fun i => m3_checkT1_i i = true) (k := 4) (m3_t1_4_ok) (prop_of_all_cons (P := fun i => m3_checkT1_i i = true) (k := 5) (m3_t1_5_ok) (prop_of_all_cons (P := fun i => m3_checkT1_i i = true) (k := 6) (m3_t1_6_ok) (prop_of_all_cons (P := fun i => m3_checkT1_i i = true) (k := 7) (m3_t1_7_ok) (prop_of_all_cons (P := fun i => m3_checkT1_i i = true) (k := 8) (m3_t1_8_ok) (prop_of_all_cons (P := fun i => m3_checkT1_i i = true) (k := 9) (m3_t1_9_ok) (prop_of_all_cons (P := fun i => m3_checkT1_i i = true) (k := 10) (m3_t1_10_ok) (prop_of_all_cons (P := fun i => m3_checkT1_i i = true) (k := 11) (m3_t1_11_ok) (prop_of_all_cons (P := fun i => m3_checkT1_i i = true) (k := 12) (m3_t1_12_ok) (prop_of_all_cons (P := fun i => m3_checkT1_i i = true) (k := 13) (m3_t1_13_ok) (prop_of_all_cons (P := fun i => m3_checkT1_i i = true) (k := 14) (m3_t1_14_ok) (prop_of_all_cons (P := fun i => m3_checkT1_i i = true) (k := 15) (m3_t1_15_ok) (prop_of_all_cons (P := fun i => m3_checkT1_i i = true) (k := 16) (m3_t1_16_ok) (prop_of_all_cons (P := fun i => m3_checkT1_i i = true) (k := 17) (m3_t1_17_ok) ((fun _ h1 h2 => (by dsimp only [m3_d] at h2; omega : False).elim)))))))))))))))))))) i (Nat.zero_le i) hi'
      exact evalT1_eq_sum_of_t2 (by decide) (by decide) Z m3_wOf m3_Psp m3_Psp_len m3_Psp_bounds i hi'
        m3_t2All[i]! m3_t1All[i]! (m3_t2_keys_ok i hi') (m3_t2_bounds_ok i hi') (m3_t1_bounds_ok i hi') hchk2 hchk1
    have htrip : (∑ i ∈ Finset.range m3_d, evalSparseDot Z m3_Psp[i]! * evalT1List Z m3_t1All[i]!) =
        ∑ i ∈ Finset.range m3_d, ∑ j ∈ Finset.range m3_d, ∑ l ∈ Finset.range m3_d,
          m3_wOf i j l * (evalSparseDot Z m3_Psp[i]! * evalSparseDot Z m3_Psp[j]! * evalSparseDot Z m3_Psp[l]!) := by
      rw [sum_triple_symm_eq m3_wOf (wOf_symm m3_allowed)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ht1_sum i hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun dj _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun dl _ => by ring
    rw [htrip, sum_allowed_triple_eq m3_allowed_nodup m3_allowed_lt M hsupp, m3_allowed_len, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl => ?_
    rw [hPeq i (Finset.mem_range.mp hi), hPeq j (Finset.mem_range.mp hj), hPeq l (Finset.mem_range.mp hl)]
    dsimp only [m3_wOf]; ring
  have hcf_le : m3_cf * evalMonTrie Z (ofSparse10 m3_fFinal) 0 m3_mon3 ≤ m3_rhs * (t : Int) ^ 3 := by
    have hcAz_nn : 0 ≤ m3_cAzDm2 := by decide +kernel
    linarith [mul_nonneg hcAz_nn haz_nn]
  rw [hf_eq] at hcf_le
  dsimp only [m3_cf, m3_rhs, m3_Dm] at hcf_le
  norm_num at hcf_le
  push_cast
  ring_nf at hcf_le ⊢
  linarith

/-- Virtual pair-color assignment on `V \ {u}` sending `v` to the diagonal `(c(u,v), c(u,v))`
so that all 6 row sums and all 6 column sums equal `t` exactly. -/
def pairColorAt {n t : Nat} (c : BalancedColoring n 6 t) (u v w : Fin n) : Fin 6 × Fin 6 :=
  if w = v then (c.color u v, c.color u v) else (c.color u w, c.color v w)

def pairColorCode {n t : Nat} (c : BalancedColoring n 6 t) (u v w : Fin n) : Nat :=
  (pairColorAt c u v w).1.val * 6 + (pairColorAt c u v w).2.val

private lemma m_allowed_eq_canonAllowed (oid : Fin 4) (allowed : List Nat)
    (h : (List.finRange 36).all (fun p => decide ((p.val ∈ allowed) ↔ canonAllowed oid ⟨p.val / 6, by omega⟩ ⟨p.val % 6, by omega⟩ = true)) = true) :
    ∀ a b : Fin 6, canonAllowed oid a b = true → a.val * 6 + b.val ∈ allowed := by
  intro a b hab
  have ha := a.isLt; have hb := b.isLt
  have hp : a.val * 6 + b.val < 36 := by omega
  have hmem := decide_eq_true_iff.mp (List.all_eq_true.mp h ⟨a.val * 6 + b.val, hp⟩ (List.mem_finRange _))
  have h1 : (⟨(a.val * 6 + b.val) / 6, by omega⟩ : Fin 6) = a := Fin.ext (by dsimp only; omega)
  have h2 : (⟨(a.val * 6 + b.val) % 6, by omega⟩ : Fin 6) = b := Fin.ext (by dsimp only; omega)
  rw [h1, h2] at hmem
  exact hmem.mpr hab

private lemma m0_canon_iff : ∀ a b : Fin 6, canonAllowed 0 a b = true → a.val * 6 + b.val ∈ m0_allowed :=
  m_allowed_eq_canonAllowed 0 m0_allowed (by decide +kernel)
private lemma m1_canon_iff : ∀ a b : Fin 6, canonAllowed 1 a b = true → a.val * 6 + b.val ∈ m1_allowed :=
  m_allowed_eq_canonAllowed 1 m1_allowed (by decide +kernel)
private lemma m2_canon_iff : ∀ a b : Fin 6, canonAllowed 2 a b = true → a.val * 6 + b.val ∈ m2_allowed :=
  m_allowed_eq_canonAllowed 2 m2_allowed (by decide +kernel)
private lemma m3_canon_iff : ∀ a b : Fin 6, canonAllowed 3 a b = true → a.val * 6 + b.val ∈ m3_allowed :=
  m_allowed_eq_canonAllowed 3 m3_allowed (by decide +kernel)

/-- For any distinct pair `(u, v)` in a rainbow-`K_{2,3}`-free balanced 6-coloring of `K_n`,
the sum of `dir3Weight` over all triples `(w1, w2, w3) ∈ (V \ {u})^3` via `pairColorCode`
satisfies `5000 * S ≤ 57149 * (6 * t)^3`. -/
theorem pair_tb_bound_of_no_K23 {n t : Nat} (c : BalancedColoring n 6 t)
    (hno : ¬ HasRainbow c graphK23) {u v : Fin n} (huv : u ≠ v) :
    5000 * (∑ w1 ∈ Finset.univ.erase u, ∑ w2 ∈ Finset.univ.erase u, ∑ w3 ∈ Finset.univ.erase u,
      dir3Weight (pairColorCode c u v w1) (pairColorCode c u v w2) (pairColorCode c u v w3)) ≤
      57149 * ((6 * t : Nat) : Int) ^ 3 := by
  obtain ⟨oid, π, hπ⟩ := pair_color_mask_of_no_K23 c hno huv
  let code' (w : Fin n) : Nat := (π (pairColorAt c u v w).1).val * 6 + (π (pairColorAt c u v w).2).val
  let M' (p : Nat) : Int := ((Finset.univ.erase u).filter (fun w => code' w = p)).card
  have hgroup : (∑ w1 ∈ Finset.univ.erase u, ∑ w2 ∈ Finset.univ.erase u, ∑ w3 ∈ Finset.univ.erase u,
        dir3Weight (pairColorCode c u v w1) (pairColorCode c u v w2) (pairColorCode c u v w3)) =
      ∑ p1 ∈ Finset.range 36, ∑ p2 ∈ Finset.range 36, ∑ p3 ∈ Finset.range 36,
        dir3Weight p1 p2 p3 * (M' p1 * M' p2 * M' p3) := by
    have hrecol : ∀ w1 w2 w3,
        dir3Weight (pairColorCode c u v w1) (pairColorCode c u v w2) (pairColorCode c u v w3) =
        dir3Weight (code' w1) (code' w2) (code' w3) :=
      fun w1 w2 w3 => (dir3Weight_recolor π (pairColorAt c u v w1).1 (pairColorAt c u v w1).2
        (pairColorAt c u v w2).1 (pairColorAt c u v w2).2 (pairColorAt c u v w3).1 (pairColorAt c u v w3).2).symm
    simp_rw [hrecol]
    have hcode'_lt : ∀ w, code' w < 36 := fun w => by
      dsimp only [code']; have := (π (pairColorAt c u v w).1).isLt; have := (π (pairColorAt c u v w).2).isLt; omega
    have hfib1 : ∀ (f : Nat → Int), ∑ w ∈ Finset.univ.erase u, f (code' w) = ∑ p ∈ Finset.range 36, f p * M' p := by
      intro f
      calc ∑ w ∈ Finset.univ.erase u, f (code' w)
          = ∑ p ∈ Finset.range 36, ∑ w ∈ (Finset.univ.erase u).filter (fun w => code' w = p), f (code' w) :=
            (Finset.sum_fiberwise_of_maps_to (fun w _ => Finset.mem_range.mpr (hcode'_lt w)) _).symm
        _ = ∑ p ∈ Finset.range 36, ∑ _w ∈ (Finset.univ.erase u).filter (fun w => code' w = p), f p := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
        _ = ∑ p ∈ Finset.range 36, f p * M' p := by
            refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    calc ∑ w1 ∈ Finset.univ.erase u, ∑ w2 ∈ Finset.univ.erase u, ∑ w3 ∈ Finset.univ.erase u,
            dir3Weight (code' w1) (code' w2) (code' w3)
        = ∑ p1 ∈ Finset.range 36, (∑ w2 ∈ Finset.univ.erase u, ∑ w3 ∈ Finset.univ.erase u,
            dir3Weight p1 (code' w2) (code' w3)) * M' p1 :=
          hfib1 (fun p1 => ∑ w2 ∈ Finset.univ.erase u, ∑ w3 ∈ Finset.univ.erase u, dir3Weight p1 (code' w2) (code' w3))
      _ = ∑ p1 ∈ Finset.range 36, ∑ p2 ∈ Finset.range 36, (∑ w3 ∈ Finset.univ.erase u,
            dir3Weight p1 p2 (code' w3)) * (M' p1 * M' p2) := by
          refine Finset.sum_congr rfl fun p1 _ => ?_
          rw [hfib1 (fun p2 => ∑ w3 ∈ Finset.univ.erase u, dir3Weight p1 p2 (code' w3)), Finset.sum_mul]
          exact Finset.sum_congr rfl fun p2 _ => by ring
      _ = ∑ p1 ∈ Finset.range 36, ∑ p2 ∈ Finset.range 36, ∑ p3 ∈ Finset.range 36,
            dir3Weight p1 p2 p3 * (M' p1 * M' p2 * M' p3) := by
          refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
          rw [hfib1 (dir3Weight p1 p2), Finset.sum_mul]
          exact Finset.sum_congr rfl fun p3 _ => by ring
  have hnn : ∀ p < 36, 0 ≤ M' p := fun _ _ => Int.natCast_nonneg _
  have hsupp_canon : ∀ (p : Nat) (hp : p < 36), ¬ (canonAllowed oid ⟨p / 6, by omega⟩ ⟨p % 6, by omega⟩ = true) → M' p = 0 := by
    intro p hp hnot
    dsimp only [M']
    have hemp : (Finset.univ.erase u).filter (fun w => code' w = p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w hw heq
      have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
      have hca : canonAllowed oid (π (pairColorAt c u v w).1) (π (pairColorAt c u v w).2) = true := by
        unfold pairColorAt
        by_cases hwv : w = v
        · simp [hwv, canonAllowed]
        · simp only [if_neg hwv]; exact hπ w hwu hwv
      have hl1 := (π (pairColorAt c u v w).1).isLt
      have hl2 := (π (pairColorAt c u v w).2).isLt
      have h1 : (⟨p / 6, by omega⟩ : Fin 6) = π (pairColorAt c u v w).1 := Fin.ext (by dsimp only [code'] at heq ⊢; omega)
      have h2 : (⟨p % 6, by omega⟩ : Fin 6) = π (pairColorAt c u v w).2 := Fin.ext (by dsimp only [code'] at heq ⊢; omega)
      rw [h1, h2] at hnot; exact hnot hca
    simp [hemp]
  have hrow : ∀ a < 6, ∑ b ∈ Finset.range 6, M' (a * 6 + b) = (t : Int) := by
    intro a ha
    let ca : Fin 6 := π.symm ⟨a, ha⟩
    have hcard : ((Finset.univ.erase u).filter (fun w => c.color u w = ca)).card = t := by
      have hb := c.deg_eq u ca
      convert hb using 2; ext w; simp [and_comm]
    have hsum_nat : (∑ b ∈ Finset.range 6, ((Finset.univ.erase u).filter (fun w => code' w = a * 6 + b)).card) = t := by
      trans ((Finset.univ.erase u).filter (fun w => c.color u w = ca)).card
      · rw [← Finset.card_biUnion]
        · congr 1; ext w
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ]
          constructor
          · rintro ⟨b, hb, ⟨hwu, _⟩, heq⟩
            have hl2 := (π (pairColorAt c u v w).2).isLt
            have h1 : (π (pairColorAt c u v w).1).val = a := by dsimp only [code'] at heq; omega
            have hfirst : (pairColorAt c u v w).1 = c.color u w := by unfold pairColorAt; split_ifs with h <;> simp [h]
            refine ⟨⟨hwu, trivial⟩, ?_⟩; rw [← hfirst, ← π.symm_apply_apply (pairColorAt c u v w).1]; congr 1; exact Fin.ext h1
          · rintro ⟨⟨hwu, _⟩, hcol⟩
            have hfirst : (pairColorAt c u v w).1 = c.color u w := by unfold pairColorAt; split_ifs with h <;> simp [h]
            refine ⟨(π (pairColorAt c u v w).2).val, (π (pairColorAt c u v w).2).isLt, ⟨hwu, trivial⟩, ?_⟩
            dsimp only [code']; rw [hfirst, hcol]; simp [ca]
        · intro b1 _ b2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w h1 h2
          simp only [Finset.mem_filter] at h1 h2; omega
      · exact hcard
    dsimp only [M']; exact_mod_cast hsum_nat
  have hcol : ∀ b < 6, ∑ a ∈ Finset.range 6, M' (a * 6 + b) = (t : Int) := by
    intro b hb
    let cb : Fin 6 := π.symm ⟨b, hb⟩
    have hcard : ((Finset.univ.erase v).filter (fun w => c.color v w = cb)).card = t := by
      have h := c.deg_eq v cb
      convert h using 2; ext w; simp [and_comm]
    have hcard' : ((Finset.univ.erase u).filter (fun w => (pairColorAt c u v w).2 = cb)).card = t := by
      trans ((Finset.univ.erase v).filter (fun w => c.color v w = cb)).card
      · refine Finset.card_bij (fun w _ => if w = v then u else w) ?_ ?_ ?_
        · intro w hw; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hw ⊢
          by_cases hwv : w = v
          · simp only [if_pos hwv]; refine ⟨huv, ?_⟩; unfold pairColorAt at hw; simp only [if_pos hwv] at hw; rw [c.symm v u]; exact hw.2
          · simp only [if_neg hwv]; refine ⟨hwv, ?_⟩; unfold pairColorAt at hw; simp only [if_neg hwv] at hw; exact hw.2
        · intro w1 h1 w2 h2 heq; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at h1 h2
          by_cases hw1 : w1 = v <;> by_cases hw2 : w2 = v
          · exact hw1.trans hw2.symm
          · simp only [if_pos hw1, if_neg hw2] at heq; exact (h2.1 heq.symm).elim
          · simp only [if_neg hw1, if_pos hw2] at heq; exact (h1.1 heq).elim
          · simp only [if_neg hw1, if_neg hw2] at heq; exact heq
        · intro w hw; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hw
          by_cases hwu : w = u
          · refine ⟨v, ?_, by simp [hwu]⟩; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨huv.symm, by unfold pairColorAt; simp only [ite_true]; rw [hwu, c.symm v u] at hw; exact hw.2⟩
          · refine ⟨w, ?_, by simp [hw.1]⟩; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨hwu, by unfold pairColorAt; simp only [if_neg hw.1]; exact hw.2⟩
      · exact hcard
    have hsum_nat : (∑ a ∈ Finset.range 6, ((Finset.univ.erase u).filter (fun w => code' w = a * 6 + b)).card) = t := by
      trans ((Finset.univ.erase u).filter (fun w => (pairColorAt c u v w).2 = cb)).card
      · rw [← Finset.card_biUnion]
        · congr 1; ext w
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ]
          constructor
          · rintro ⟨a, ha, ⟨hwu, _⟩, heq⟩
            have hl2 := (π (pairColorAt c u v w).2).isLt
            have h2 : (π (pairColorAt c u v w).2).val = b := by dsimp only [code'] at heq; omega
            refine ⟨⟨hwu, trivial⟩, ?_⟩; rw [← π.symm_apply_apply (pairColorAt c u v w).2]; congr 1; exact Fin.ext h2
          · rintro ⟨⟨hwu, _⟩, hcol'⟩
            refine ⟨(π (pairColorAt c u v w).1).val, (π (pairColorAt c u v w).1).isLt, ⟨hwu, trivial⟩, ?_⟩
            dsimp only [code']; rw [hcol']; simp [cb]
        · intro a1 _ a2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w h1 h2
          simp only [Finset.mem_filter] at h1 h2; omega
      · exact hcard'
    dsimp only [M']; exact_mod_cast hsum_nat
  rw [hgroup]
  fin_cases oid
  · exact sos3_mask_bound_0 t M' hnn (fun p hp hn => hsupp_canon p hp (fun h => hn (m0_canon_iff _ _ h |> fun hm => by simpa [show (p / 6) * 6 + p % 6 = p by omega] using hm))) hrow hcol
  · exact sos3_mask_bound_1 t M' hnn (fun p hp hn => hsupp_canon p hp (fun h => hn (m1_canon_iff _ _ h |> fun hm => by simpa [show (p / 6) * 6 + p % 6 = p by omega] using hm))) hrow hcol
  · exact sos3_mask_bound_2 t M' hnn (fun p hp hn => hsupp_canon p hp (fun h => hn (m2_canon_iff _ _ h |> fun hm => by simpa [show (p / 6) * 6 + p % 6 = p by omega] using hm))) hrow hcol
  · exact sos3_mask_bound_3 t M' hnn (fun p hp hn => hsupp_canon p hp (fun h => hn (m3_canon_iff _ _ h |> fun hm => by simpa [show (p / 6) * 6 + p % 6 = p by omega] using hm))) hrow hcol

end Erdos811
