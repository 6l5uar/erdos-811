import Erdos811.K23m6SOS3Core
import Erdos811.K23m6SOS3Data_0
import Erdos811.K23m6SOS3Data_1
import Erdos811.K23m6SOS3Data_2
import Erdos811.K23m6SOS3Data_3

namespace Erdos811

/-! # Birkhoff Affine Parameterization Proofs for the 4 Canonical Masks -/

/-- Construct the scaled Birkhoff coordinate vector `Z : Fin kp1 → Int`:
`Z 0 = Dm * t`, `Z (j+1) = Dm * M (allowed[freeCols[j]]) - m0[freeCols[j]] * t`. -/
def mkBirkhoffZ (kp1 Dm : Nat) (allowed freeCols : List Nat) (m0 : List Int)
    (M : Nat → Int) (t : Nat) : Fin kp1 → Int := fun c =>
  if c.val == 0 then (Dm : Int) * (t : Int)
  else
    let fc := freeCols[c.val - 1]!
    (Dm : Int) * M allowed[fc]! - m0[fc]! * (t : Int)

/-- Generic box-bound check for `mkBirkhoffZ` when `0 ≤ M p ≤ t` and
`B[0] = Dm`, `B[j+1] ≥ max(m0[fc_j], Dm - m0[fc_j])`, `0 ≤ m0[fc_j] ≤ Dm`. -/
def checkBirkhoffBox (kp1 Dm : Nat) (allowed freeCols : List Nat) (m0 : List Int) (B : List Nat) : Bool :=
  decide (0 < kp1 ∧ B.length == kp1 ∧ freeCols.length + 1 == kp1 ∧ B[0]! == Dm) &&
  (List.range (kp1 - 1)).all fun j =>
    let fc := freeCols[j]!
    let m := m0[fc]!
    let b := B[j + 1]!
    decide (fc < allowed.length ∧ allowed[fc]! < 36 ∧ 0 ≤ m ∧ m ≤ Dm ∧
      m ≤ b ∧ (Dm : Int) - m ≤ b)

lemma mkBirkhoffZ_box {kp1 Dm : Nat} {allowed freeCols : List Nat} {m0 : List Int} {B : List Nat}
    (hchk : checkBirkhoffBox kp1 Dm allowed freeCols m0 B = true)
    (M : Nat → Int) (t : Nat) (hM : ∀ p < 36, 0 ≤ M p ∧ M p ≤ (t : Int)) :
    ∀ c : Fin kp1, (mkBirkhoffZ kp1 Dm allowed freeCols m0 M t c).natAbs ≤ B[c.val]! * t := by
  unfold checkBirkhoffBox at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hkp1, hBlen, hfclen, hB0⟩, hj⟩
  intro c
  unfold mkBirkhoffZ
  by_cases hc0 : c.val == 0
  · have hc0' : c.val = 0 := by simpa using hc0
    rw [if_pos hc0, hc0', hB0]
    have hnn : (Dm : Int) * (t : Int) = ((Dm * t : Nat) : Int) := by push_cast; rfl
    rw [hnn, Int.natAbs_natCast]
  · rw [if_neg hc0]
    have hcpos : 1 ≤ c.val := by
      have hne : c.val ≠ 0 := by intro h; simp [h] at hc0
      omega
    have h := hj (c.val - 1) (by omega)
    have hidx : c.val - 1 + 1 = c.val := by omega
    rw [hidx] at h
    rcases h with ⟨_, halt, hm0, hmd, hmb, hdb⟩
    have ⟨hMp0, hMpt⟩ := hM allowed[freeCols[c.val - 1]!]! halt
    set mv := m0[freeCols[c.val - 1]!]!
    set Mp := M allowed[freeCols[c.val - 1]!]!
    set bv := B[c.val]!
    have hup : (Dm : Int) * Mp - mv * (t : Int) ≤ (bv : Int) * (t : Int) := by
      have h1 : (Dm : Int) * Mp ≤ (Dm : Int) * (t : Int) := mul_le_mul_of_nonneg_left hMpt (Int.natCast_nonneg _)
      nlinarith
    have hlo : -((bv : Int) * (t : Int)) ≤ (Dm : Int) * Mp - mv * (t : Int) := by
      have h1 : 0 ≤ (Dm : Int) * Mp := mul_nonneg (Int.natCast_nonneg _) hMp0
      nlinarith
    exact Int.ofNat_le.mp (by
      rw [Int.natCast_mul]
      exact abs_le.mpr ⟨hlo, hup⟩ |> fun h => by rwa [← Int.abs_eq_natAbs])

/-- Linear-combination certificate check for `evalSparseDot Z P_sp[e] = Dm^2 * M (allowed[e])`:
given `row_cert = (Da, alpha)` (`alpha.length = 12`), verify:
1) For every `e' ∈ 0..d-1`, `Da * (1_{e'=e} - (P_sp[e][e']_N)) == alpha[row(e')] + alpha[6 + col(e')]`
2) `sum alpha == Da * (m0[e] - sum_j N[e][j] * m0[fc_j]) / Dm` (exact integer check!). -/
private def spLookup (row : List (Nat × Int)) (c : Nat) : Int :=
  match row with
  | [] => 0
  | (k, v) :: rest => if k == c then v else spLookup rest c

def evalRowColCert (alpha : List Int) (M : Nat → Int) : Int :=
  (∑ a ∈ Finset.range 6, alpha[a]! * ∑ b ∈ Finset.range 6, M (a * 6 + b)) +
  (∑ b ∈ Finset.range 6, alpha[6 + b]! * ∑ a ∈ Finset.range 6, M (a * 6 + b))

lemma evalRowColCert_eq_sum_t (alpha : List Int) (M : Nat → Int) (t : Nat)
    (hrow : ∀ a < 6, ∑ b ∈ Finset.range 6, M (a * 6 + b) = (t : Int))
    (hcol : ∀ b < 6, ∑ a ∈ Finset.range 6, M (a * 6 + b) = (t : Int)) :
    evalRowColCert alpha M = (∑ i ∈ Finset.range 12, alpha[i]!) * (t : Int) := by
  unfold evalRowColCert
  have hr : ∑ a ∈ Finset.range 6, alpha[a]! * ∑ b ∈ Finset.range 6, M (a * 6 + b) =
      ∑ a ∈ Finset.range 6, alpha[a]! * (t : Int) :=
    Finset.sum_congr rfl fun a ha => by rw [hrow a (Finset.mem_range.mp ha)]
  have hc : ∑ b ∈ Finset.range 6, alpha[6 + b]! * ∑ a ∈ Finset.range 6, M (a * 6 + b) =
      ∑ b ∈ Finset.range 6, alpha[6 + b]! * (t : Int) :=
    Finset.sum_congr rfl fun b hb => by rw [hcol b (Finset.mem_range.mp hb)]
  rw [hr, hc, ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
  congr 1
  have hsplit : Finset.range 12 = Finset.range 6 ∪ Finset.Ico 6 12 := by
    ext i; simp; omega
  rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega)]
  refine congrArg _ ?_
  refine Finset.sum_bij (fun b _ => 6 + b) ?_ ?_ ?_ ?_
  · intro b hb; simp at hb ⊢; omega
  · intro b1 _ b2 _ h; omega
  · intro i hi; simp at hi; exact ⟨i - 6, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

lemma evalRowColCert_eq_coeff (alpha : List Int) (M : Nat → Int) (allowed : List Nat)
    (hnodup : allowed.Nodup) (halt : ∀ p ∈ allowed, p < 36)
    (hsupp : ∀ p < 36, p ∉ allowed → M p = 0) :
    evalRowColCert alpha M =
      ∑ e ∈ Finset.range allowed.length, (alpha[allowed[e]! / 6]! + alpha[6 + allowed[e]! % 6]!) * M allowed[e]! := by
  unfold evalRowColCert
  have h1 : (∑ a ∈ Finset.range 6, alpha[a]! * ∑ b ∈ Finset.range 6, M (a * 6 + b)) =
      ∑ p ∈ Finset.range 36, alpha[p / 6]! * M p := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun ab _ => ab.1 * 6 + ab.2) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ h; simp at h ⊢; omega
    · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq; simp at h1 h2; exact Prod.ext (by omega) (by omega)
    · intro p hp; simp at hp; exact ⟨(p / 6, p % 6), by simp; omega, by omega⟩
    · intro ⟨a, b⟩ h; simp at h; rw [show (a * 6 + b) / 6 = a by omega]
  have h2 : (∑ b ∈ Finset.range 6, alpha[6 + b]! * ∑ a ∈ Finset.range 6, M (a * 6 + b)) =
      ∑ p ∈ Finset.range 36, alpha[6 + p % 6]! * M p := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun ba _ => ba.2 * 6 + ba.1) ?_ ?_ ?_ ?_
    · intro ⟨b, a⟩ h; simp at h ⊢; omega
    · intro ⟨b1, a1⟩ h1 ⟨b2, a2⟩ h2 heq; simp at h1 h2; exact Prod.ext (by omega) (by omega)
    · intro p hp; simp at hp; exact ⟨(p % 6, p / 6), by simp; omega, by omega⟩
    · intro ⟨b, a⟩ h; simp at h; rw [show (a * 6 + b) % 6 = b by omega]
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hcomb : ∀ p ∈ Finset.range 36,
      alpha[p / 6]! * M p + alpha[6 + p % 6]! * M p = (alpha[p / 6]! + alpha[6 + p % 6]!) * M p :=
    fun _ _ => by ring
  rw [Finset.sum_congr rfl hcomb]
  have hsub : allowed.toFinset ⊆ Finset.range 36 := by
    intro p hp; exact Finset.mem_range.mpr (halt p (List.mem_toFinset.mp hp))
  rw [← Finset.sum_subset hsub (fun p hp hnot => by
    have hnot' : p ∉ allowed := mt List.mem_toFinset.mpr hnot
    rw [hsupp p (Finset.mem_range.mp hp) hnot', mul_zero])]
  refine Finset.sum_bij (fun p hp => allowed.idxOf p) ?_ ?_ ?_ ?_
  · intro p hp; exact Finset.mem_range.mpr (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hp))
  · intro p1 hp1 p2 hp2 heq
    have hlt1 := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hp1)
    have hlt2 := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hp2)
    have h1' := List.getElem_idxOf hlt1
    have h2' := List.getElem_idxOf hlt2
    calc p1 = allowed[allowed.idxOf p1]'hlt1 := h1'.symm
      _ = allowed[allowed.idxOf p2]'hlt2 := by congr 1
      _ = p2 := h2'
  · intro e he
    have he' := Finset.mem_range.mp he
    refine ⟨allowed[e]'he', List.mem_toFinset.mpr (List.getElem_mem he'), ?_⟩
    exact List.Nodup.idxOf_getElem hnodup e he'
  · intro p hp
    have hlt := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hp)
    rw [getElem!_pos allowed _ hlt, List.getElem_idxOf hlt]

/-- Check one edge's affine relation certificate `(Da, alpha)`. -/
def checkEdgeAffine (kp1 Dm : Nat) (allowed freeCols : List Nat) (m0 : List Int)
    (pe : List (Nat × Int)) (e Da : Nat) (alpha : List Int) : Bool :=
  decide (0 < Da ∧ 0 < kp1 ∧ 0 < Dm ∧ alpha.length == 12 ∧ e < allowed.length ∧
    allowed.length ≤ 36 ∧ freeCols.length + 1 == kp1 ∧
    freeCols.all (· < allowed.length) ∧
    pe.all (fun p => p.1 < kp1) ∧ (pe.map Prod.fst).Nodup) &&
  decide (spLookup pe 0 == m0[e]!) &&
  (List.range allowed.length).all (fun e' =>
    let lhs := alpha[allowed[e']! / 6]! + alpha[6 + allowed[e']! % 6]!
    let nTerm := (List.range (kp1 - 1)).foldl (fun acc j =>
      if freeCols[j]! == e' then acc + spLookup pe (j + 1) else acc) 0
    decide (lhs * (Dm : Int) == (Da : Int) * ((if e' == e then (Dm : Int) else 0) - nTerm))) &&
  decide ((∑ i ∈ Finset.range 12, alpha[i]!) * ((Dm : Int) * (Dm : Int)) ==
    (Da : Int) * ((Dm : Int) * m0[e]! - (List.range (kp1 - 1)).foldl (fun acc j =>
      acc + spLookup pe (j + 1) * m0[freeCols[j]!]!) 0))

private lemma spLookup_eq_zero_of_not_mem (row : List (Nat × Int)) (c : Nat)
    (h : c ∉ row.map Prod.fst) : spLookup row c = 0 := by
  induction row with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, v⟩
      simp only [List.map_cons, List.mem_cons, not_or] at h
      unfold spLookup
      rw [if_neg (by simp; exact Ne.symm h.1)]
      exact ih h.2

private lemma evalSparseDot_eq_sum_spLookup {kp1 : Nat} (Z : Fin kp1 → Int) :
    ∀ (pe : List (Nat × Int)), (∀ p ∈ pe, p.1 < kp1) → (pe.map Prod.fst).Nodup →
      evalSparseDot Z pe = ∑ c ∈ Finset.range kp1, spLookup pe c * zget Z c := by
  intro pe
  induction pe with
  | nil => intro _ _; simp [evalSparseDot, spLookup]
  | cons p rest ih =>
      rcases p with ⟨k, v⟩
      intro hlt hnd
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hk : k < kp1 := hlt (k, v) List.mem_cons_self
      have hrest : ∀ q ∈ rest, q.1 < kp1 := fun q hq => hlt q (List.mem_cons_of_mem _ hq)
      rw [evalSparseDot, ih hrest hnd.2]
      have hsplit : ∑ c ∈ Finset.range kp1, spLookup ((k, v) :: rest) c * zget Z c =
          v * zget Z k + ∑ c ∈ (Finset.range kp1).erase k, spLookup rest c * zget Z c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk)]
        congr 1
        · unfold spLookup; simp
        · refine Finset.sum_congr rfl fun c hc => ?_
          have hne : k ≠ c := (Finset.mem_erase.mp hc).1.symm
          change (if (k == c) = true then v else spLookup rest c) * zget Z c = spLookup rest c * zget Z c
          rw [if_neg (by simp [hne])]
      rw [hsplit]
      have hrest_sum : ∑ c ∈ Finset.range kp1, spLookup rest c * zget Z c =
          ∑ c ∈ (Finset.range kp1).erase k, spLookup rest c * zget Z c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk), spLookup_eq_zero_of_not_mem rest k hnd.1,
          zero_mul, zero_add]
      rw [hrest_sum]

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x rest ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

private lemma list_range_map_sum (m : Nat) (f : Nat → Int) :
    ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih, Finset.sum_range_succ]

theorem evalSparseDot_eq_of_checkEdgeAffine {kp1 Dm : Nat} {allowed freeCols : List Nat}
    {m0 : List Int} {pe : List (Nat × Int)} {e Da : Nat} {alpha : List Int}
    (hnodup : allowed.Nodup) (halt : ∀ p ∈ allowed, p < 36)
    (hchk : checkEdgeAffine kp1 Dm allowed freeCols m0 pe e Da alpha = true)
    (M : Nat → Int) (t : Nat)
    (hsupp : ∀ p < 36, p ∉ allowed → M p = 0)
    (hrow : ∀ a < 6, ∑ b ∈ Finset.range 6, M (a * 6 + b) = (t : Int))
    (hcol : ∀ b < 6, ∑ a ∈ Finset.range 6, M (a * 6 + b) = (t : Int)) :
    evalSparseDot (mkBirkhoffZ kp1 Dm allowed freeCols m0 M t) pe =
      ((Dm : Int) * (Dm : Int)) * M allowed[e]! := by
  unfold checkEdgeAffine at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hDa, hkp1, hDm, halpha, he, hlen, hfclen, hfclt, hplt, hpnd⟩, hsp0⟩, heq1⟩, heq2⟩
  set Z := mkBirkhoffZ kp1 Dm allowed freeCols m0 M t
  have hdot : evalSparseDot Z pe =
      m0[e]! * ((Dm : Int) * (t : Int)) +
      ∑ j ∈ Finset.range (kp1 - 1),
        spLookup pe (j + 1) * ((Dm : Int) * M allowed[freeCols[j]!]! - m0[freeCols[j]!]! * (t : Int)) := by
    rw [evalSparseDot_eq_sum_spLookup Z pe (by simpa using hplt) hpnd]
    have hsplit : Finset.range kp1 = Finset.range (kp1 - 1 + 1) := congrArg Finset.range (by omega)
    rw [hsplit, Finset.sum_range_succ']
    have h0 : spLookup pe 0 * zget Z 0 = m0[e]! * ((Dm : Int) * (t : Int)) := by
      rw [hsp0]; simp [zget, hkp1, Z, mkBirkhoffZ]
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hj1 : j + 1 < kp1 := by omega
    simp only [zget, dif_pos hj1, Z, mkBirkhoffZ]
    rw [if_neg (by simp)]
    simp
  rw [hdot]
  have hsum_t : evalRowColCert alpha M = (∑ i ∈ Finset.range 12, alpha[i]!) * (t : Int) :=
    evalRowColCert_eq_sum_t alpha M t hrow hcol
  have hsum_c : evalRowColCert alpha M =
      ∑ e' ∈ Finset.range allowed.length,
        (alpha[allowed[e']! / 6]! + alpha[6 + allowed[e']! % 6]!) * M allowed[e']! :=
    evalRowColCert_eq_coeff alpha M allowed hnodup halt hsupp
  have hlin : (Dm : Int) * evalRowColCert alpha M =
      (Da : Int) * ((Dm : Int) * M allowed[e]! -
        ∑ j ∈ Finset.range (kp1 - 1), spLookup pe (j + 1) * M allowed[freeCols[j]!]!) := by
    rw [hsum_c, Finset.mul_sum]
    have hrw : ∀ e' ∈ Finset.range allowed.length,
        (Dm : Int) * ((alpha[allowed[e']! / 6]! + alpha[6 + allowed[e']! % 6]!) * M allowed[e']!) =
        (Da : Int) * (((if e' == e then (Dm : Int) else 0) -
          ∑ j ∈ Finset.range (kp1 - 1), if freeCols[j]! = e' then spLookup pe (j + 1) else 0) * M allowed[e']!) := by
      intro e' he'
      have he1 := heq1 e' (Finset.mem_range.mp he')
      have hfold : (List.range (kp1 - 1)).foldl (fun acc j =>
          if freeCols[j]! = e' then acc + spLookup pe (j + 1) else acc) 0 =
          ∑ j ∈ Finset.range (kp1 - 1), if freeCols[j]! = e' then spLookup pe (j + 1) else 0 := by
        rw [show (fun acc j => if freeCols[j]! = e' then acc + spLookup pe (j + 1) else acc) =
            (fun acc j => acc + if freeCols[j]! = e' then spLookup pe (j + 1) else 0) from by
              funext acc j'; by_cases h : freeCols[j']! = e'
              · rw [if_pos h, if_pos h]
              · rw [if_neg h, if_neg h, add_zero]]
        rw [foldl_add_eq_sum, zero_add]
        exact list_range_map_sum _ _
      rw [hfold] at he1
      by_cases heeq : e' = e
      · subst heeq; rw [if_pos rfl] at he1; simp only [beq_self_eq_true, ↓reduceIte]
        have hm := congrArg (· * M allowed[e']!) he1
        linarith
      · rw [if_neg heeq] at he1; simp only [beq_iff_eq, if_neg heeq]
        have hm := congrArg (· * M allowed[e']!) he1
        linarith
    rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum]
    congr 1
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single e]
      · simp
      · intro e' _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_range.mpr he)).elim
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have hfc : freeCols[j]! < allowed.length := by
        have hlen_fc : j < freeCols.length := by omega
        rw [getElem!_pos freeCols j hlen_fc]
        exact hfclt _ (List.getElem_mem hlen_fc)
      rw [Finset.sum_eq_single freeCols[j]!]
      · simp
      · intro e' _ hne; rw [if_neg (Ne.symm hne), zero_mul]
      · intro h; exact (h (Finset.mem_range.mpr hfc)).elim
  have heq2' : (∑ i ∈ Finset.range 12, alpha[i]!) * ((Dm : Int) * (Dm : Int)) =
      (Da : Int) * ((Dm : Int) * m0[e]! -
        ∑ j ∈ Finset.range (kp1 - 1), spLookup pe (j + 1) * m0[freeCols[j]!]!) := by
    rw [foldl_add_eq_sum, zero_add] at heq2
    rwa [list_range_map_sum] at heq2
  have hDm_pos : (0 : Int) < (Dm : Int) := Int.natCast_pos.mpr hDm
  have hDa_pos : (0 : Int) < (Da : Int) := Int.natCast_pos.mpr hDa
  have hmul : (Da : Int) * (m0[e]! * ((Dm : Int) * (t : Int)) +
      ∑ j ∈ Finset.range (kp1 - 1),
        spLookup pe (j + 1) * ((Dm : Int) * M allowed[freeCols[j]!]! - m0[freeCols[j]!]! * (t : Int))) =
      (Da : Int) * (((Dm : Int) * (Dm : Int)) * M allowed[e]!) := by
    have hsum_split : ∑ j ∈ Finset.range (kp1 - 1),
        spLookup pe (j + 1) * ((Dm : Int) * M allowed[freeCols[j]!]! - m0[freeCols[j]!]! * (t : Int)) =
        (Dm : Int) * (∑ j ∈ Finset.range (kp1 - 1), spLookup pe (j + 1) * M allowed[freeCols[j]!]!) -
        (t : Int) * (∑ j ∈ Finset.range (kp1 - 1), spLookup pe (j + 1) * m0[freeCols[j]!]!) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_split]
    have h1 := congrArg (fun x => (Dm : Int) * x) hlin
    rw [hsum_t] at h1
    nlinarith
  exact mul_left_cancel₀ (ne_of_gt hDa_pos) hmul

/- Note: scaling check:
evalSparseDot Z pe = m0[e] * Dm * t + sum_j (spLookup pe (j+1)) * (Dm * M[fc_j] - m0[fc_j] * t).
`sum alpha * Dm^2 == Da * (Dm * m0[e] - sum_j p_{j+1} * m0[fc_j])` gives
`evalSparseDot Z pe = Dm^2 * M[e]` exactly. -/

end Erdos811
