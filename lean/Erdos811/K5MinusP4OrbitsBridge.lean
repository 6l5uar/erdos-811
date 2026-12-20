import Erdos811.K5MinusP4Bridge

/-!
# K_{7t+1} Orbit-Sum Bridge (`v1`, `mono`, `bi`, `rain` for arbitrary `m ≥ 3`)

Pure-integer, zero-division bridge from the finite-graph PSD identities (`sum_v1_psd_nonneg`,
`sum_v3_psd_nonneg` in `K5MinusP4Bridge.lean`) to sparse `(w, v_int)` 1D orbit arrays `q_int`
and $O(\log |\text{orbits}|)$ `Pat5` evaluation via:
1. Prefix-RGS canonicalization (`rgsFrom`, `exists_perm_rgsFrom`, base-`m` `pack6`)
2. Finite group-orbit double-counting (`sum_group_eq_orbit_sum`)
3. Sharded `decide +kernel` array-sum verification (`checkShardV1`, `checkShardV3`)
4. Fast 10-triangle + 15/60/30 `v1` `Pat5` evaluators (`evalPat5K5P4`)
-/

namespace Erdos811

open scoped BigOperators
open Finset

/-! ### Section 1: Prefix-RGS Canonicalization (`rgsFrom`), `pack6`, and Min-List Helpers -/

/-- Prefix-preserving RGS relabeling: colors `< ku` keep their identity `0..ku-1`,
new colors `≥ ku` get assigned `ku, ku+1, ...` in first-appearance order. -/
def rgsFrom (ku : ℕ) (xs : List ℕ) : List ℕ :=
  rgsListAux xs (List.range ku)

private lemma firstIdxAux_append_of_mem' (seen rest : List ℕ) (x acc : ℕ) (hx : x ∈ seen) :
    firstIdxAux (seen ++ rest) x acc = firstIdxAux seen x acc := by
  induction seen generalizing acc with
  | nil => simp at hx
  | cons a s ih =>
      simp only [List.cons_append, firstIdxAux]
      by_cases hxa : x == a
      · simp [hxa]
      · simp only [hxa, Bool.false_eq_true, ↓reduceIte]
        have hx' : x ∈ s := by
          rcases List.mem_cons.mp hx with rfl | hs
          · exact False.elim (hxa (beq_self_eq_true x))
          · exact hs
        exact ih (acc + 1) hx'

private lemma firstIdxAux_range (ku a : ℕ) (ha : a < ku) :
    firstIdxAux (List.range ku) a 0 = a := by
  have hmem : a ∈ List.range ku := List.mem_range.mpr ha
  have hi : ∀ (n acc : ℕ), a < n → firstIdxAux (List.range n) a acc = acc + a := by
    intro n
    induction n with
    | zero => intro _ h; omega
    | succ k ih =>
        intro acc hk
        rw [List.range_succ]
        by_cases hak : a < k
        · rw [firstIdxAux_append_of_mem' (List.range k) [k] a acc (List.mem_range.mpr hak)]
          exact ih acc hak
        · have hEq : a = k := by omega
          subst hEq
          clear hk hak
          have hnot : a ∉ List.range a := by simp
          have hlen : (List.range a).length = a := List.length_range
          have happ : ∀ (s : List ℕ) (acc' : ℕ), a ∉ s →
              firstIdxAux (s ++ [a]) a acc' = acc' + s.length := by
            intro s
            induction s with
            | nil => intro acc' _; simp [firstIdxAux]
            | cons b bs ihs =>
                intro acc' hnb
                simp only [List.cons_append, firstIdxAux]
                have hba : (a == b) = false := beq_false_of_ne (fun h => hnb (h ▸ List.mem_cons_self))
                simp only [hba, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                rw [ihs (acc' + 1) (fun hm => hnb (List.mem_cons_of_mem b hm))]
                omega
          rw [happ (List.range a) acc hnot, hlen]
  rw [hi ku 0 ha, Nat.zero_add]

lemma rgsFrom_map_inj {ku : ℕ} {f : ℕ → ℕ} (hf : Function.Injective f)
    (hfix : ∀ c < ku, f c = c) (xs : List ℕ) :
    rgsFrom ku (xs.map f) = rgsFrom ku xs := by
  unfold rgsFrom
  have hrange : (List.range ku).map f = List.range ku := by
    induction ku with
    | zero => rfl
    | succ k ih =>
        rw [List.range_succ, List.map_append, ih (fun c hc => hfix c (Nat.lt_succ_of_lt hc)),
          List.map_cons, List.map_nil, hfix k (Nat.lt_succ_self k)]
  conv_lhs => rw [← hrange]
  exact rgsListAux_map_inj hf xs (List.range ku)

lemma rgsFrom_length (ku : ℕ) (xs : List ℕ) : (rgsFrom ku xs).length = xs.length := by
  unfold rgsFrom
  rw [rgsListAux_eq_map_firstIdx, List.length_map]

private lemma firstIdxAux_lt_length : ∀ (s : List ℕ) (x acc : ℕ),
    x ∈ s → firstIdxAux s x acc < acc + s.length
  | [], _, _, hx => by cases hx
  | a :: s, x, acc, hx => by
      simp only [firstIdxAux, List.length_cons]
      by_cases hxa : x == a
      · simp [hxa]
      · simp only [hxa, Bool.false_eq_true, ↓reduceIte]
        have hx' : x ∈ s := by
          rcases List.mem_cons.mp hx with rfl | hs
          · exact False.elim (hxa (beq_self_eq_true x))
          · exact hs
        have := firstIdxAux_lt_length s x (acc + 1) hx'
        omega

private lemma firstIdxAux_inj_nodup : ∀ (s : List ℕ) (x y acc : ℕ),
    s.Nodup → x ∈ s → y ∈ s → firstIdxAux s x acc = firstIdxAux s y acc → x = y
  | [], _, _, _, _, hx, _, _ => by cases hx
  | a :: s, x, y, acc, hnd, hx, hy, heq => by
      simp only [firstIdxAux] at heq
      have hna : a ∉ s := (List.nodup_cons.mp hnd).1
      have hnds : s.Nodup := (List.nodup_cons.mp hnd).2
      by_cases hxa : x == a <;> by_cases hya : y == a
      · exact (beq_iff_eq.mp hxa).trans (beq_iff_eq.mp hya).symm
      · simp only [hxa, hya, Bool.false_eq_true, ↓reduceIte] at heq
        have hlt : acc + 1 ≤ firstIdxAux s y (acc + 1) := by
          have : ∀ (l : List ℕ) (z acc' : ℕ), acc' ≤ firstIdxAux l z acc' := by
            intro l
            induction l with
            | nil => intro _ _; simp [firstIdxAux]
            | cons b bs ihl =>
                intro z acc'; simp only [firstIdxAux]; split_ifs
                · exact le_refl _
                · exact le_trans (Nat.le_succ acc') (ihl z (acc' + 1))
          exact this s y (acc + 1)
        omega
      · simp only [hxa, hya, Bool.false_eq_true, ↓reduceIte] at heq
        have hlt : acc + 1 ≤ firstIdxAux s x (acc + 1) := by
          have : ∀ (l : List ℕ) (z acc' : ℕ), acc' ≤ firstIdxAux l z acc' := by
            intro l
            induction l with
            | nil => intro _ _; simp [firstIdxAux]
            | cons b bs ihl =>
                intro z acc'; simp only [firstIdxAux]; split_ifs
                · exact le_refl _
                · exact le_trans (Nat.le_succ acc') (ihl z (acc' + 1))
          exact this s x (acc + 1)
        omega
      · simp only [hxa, hya, Bool.false_eq_true, ↓reduceIte] at heq
        have hx' : x ∈ s := (List.mem_cons.mp hx).resolve_left (fun h => hxa (beq_iff_eq.mpr h))
        have hy' : y ∈ s := (List.mem_cons.mp hy).resolve_left (fun h => hya (beq_iff_eq.mpr h))
        exact firstIdxAux_inj_nodup s x y (acc + 1) hnds hx' hy' heq

lemma exists_perm_rgsFrom {m ku : ℕ} (hku : ku ≤ m) (xs : List ℕ) (hvalid : ∀ a ∈ xs, a < m) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ c : Fin m, c.val < ku → σ c = c) ∧
      xs.map (permFun σ) = rgsFrom ku xs := by
  let seen := rgsSeenAux xs (List.range ku)
  have hnd : seen.Nodup := rgsSeenAux_nodup xs (List.range ku) List.nodup_range
  have hseen_lt : ∀ a ∈ seen, a < m := by
    intro a ha
    rcases rgsSeenAux_subset xs (List.range ku) a ha with h | h
    · exact hvalid a h
    · exact lt_of_lt_of_le (List.mem_range.mp h) hku
  let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.val ∈ seen)
  have hS_card : S.card = seen.length := by
    have hbij : (seen.attach.map (fun ⟨a, ha⟩ => (⟨a, hseen_lt a ha⟩ : Fin m))).Nodup := by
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
  have hidx_lt : ∀ i ∈ S, firstIdxAux seen i.val 0 < m := by
    intro i hi
    have hmem : i.val ∈ seen := (mem_filter.mp hi).2
    have h1 := firstIdxAux_lt_length seen i.val 0 hmem
    omega
  let fS : {i : Fin m // i ∈ S} → Fin m := fun ⟨i, hi⟩ => ⟨firstIdxAux seen i.val 0, hidx_lt i hi⟩
  have hfS_inj : Function.Injective fS := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hv : firstIdxAux seen i.val 0 = firstIdxAux seen j.val 0 := congrArg Fin.val heq
    have := firstIdxAux_inj_nodup seen i.val j.val 0 hnd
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
  refine ⟨σ, ?_, ?_⟩
  · intro c hc
    have hmemR : c.val ∈ List.range ku := List.mem_range.mpr hc
    have hmemS : c ∈ S := mem_filter.mpr ⟨mem_univ _, rgsSeenAux_mem_self xs (List.range ku) c.val hmemR⟩
    rcases rgsSeenAux_prefix xs (List.range ku) with ⟨rest, hpref⟩
    apply Fin.ext
    change (g c).val = c.val
    dsimp only [g]
    rw [dif_pos hmemS]
    dsimp only [fS]
    rw [show seen = List.range ku ++ rest from hpref,
        firstIdxAux_append_of_mem' (List.range ku) rest c.val 0 hmemR,
        firstIdxAux_range ku c.val hc]
  · unfold rgsFrom
    rw [rgsListAux_eq_map_firstIdx]
    apply List.map_congr_left
    intro a ha
    have hlt : a < m := hvalid a ha
    have hmemS : (⟨a, hlt⟩ : Fin m) ∈ S :=
      mem_filter.mpr ⟨mem_univ _, rgsSeenAux_mem_xs xs (List.range ku) a ha⟩
    simp [σ, g, hlt, hmemS, fS, seen, permFun]

/-- Pack a 6-element list in base `base`. -/
def packBaseList (base : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc x => acc * base + x) 0

lemma rgsFrom_lt {ku m : ℕ} (hku : ku ≤ m) (xs : List ℕ) (hvalid : ∀ a ∈ xs, a < m) :
    ∀ y ∈ rgsFrom ku xs, y < m := by
  intro y hy
  unfold rgsFrom at hy
  rw [rgsListAux_eq_map_firstIdx] at hy
  rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩
  let seen := rgsSeenAux xs (List.range ku)
  have hnd : seen.Nodup := rgsSeenAux_nodup xs (List.range ku) List.nodup_range
  have hseen_lt : ∀ b ∈ seen, b < m := fun b hb => by
    rcases rgsSeenAux_subset xs (List.range ku) b hb with h | h
    · exact hvalid b h
    · exact lt_of_lt_of_le (List.mem_range.mp h) hku
  have hlen : seen.length ≤ m := by
    have hsub : seen.toFinset ⊆ Finset.range m := by
      intro b hb; exact Finset.mem_range.mpr (hseen_lt b (List.mem_toFinset.mp hb))
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hle
    exact hle
  have h1 : firstIdxAux (rgsSeenAux xs (List.range ku)) a 0 < 0 + seen.length :=
    firstIdxAux_lt_length (rgsSeenAux xs (List.range ku)) a 0 (rgsSeenAux_mem_xs xs (List.range ku) a ha)
  omega

private lemma list_length_eq_six : ∀ {xs : List ℕ}, xs.length = 6 →
    ∃ y0 y1 y2 y3 y4 y5, xs = [y0, y1, y2, y3, y4, y5]
  | [y0, y1, y2, y3, y4, y5], _ => ⟨y0, y1, y2, y3, y4, y5, rfl⟩

private lemma rgsFrom_6_lt {base ku : ℕ} (hku : ku ≤ base)
    (a0 a1 a2 a3 a4 a5 : ℕ) (h0 : a0 < base) (h1 : a1 < base) (h2 : a2 < base)
    (h3 : a3 < base) (h4 : a4 < base) (h5 : a5 < base) :
    packBaseList base (rgsFrom ku [a0, a1, a2, a3, a4, a5]) < base ^ 6 := by
  have hlt : ∀ y ∈ rgsFrom ku [a0, a1, a2, a3, a4, a5], y < base :=
    rgsFrom_lt hku _ (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have hlen : (rgsFrom ku [a0, a1, a2, a3, a4, a5]).length = 6 := rgsFrom_length ku _
  rcases list_length_eq_six hlen with ⟨y0, y1, y2, y3, y4, y5, hy⟩
  rw [hy]
  have hy0 : y0 < base := hlt y0 (hy ▸ by simp)
  have hy1 : y1 < base := hlt y1 (hy ▸ by simp)
  have hy2 : y2 < base := hlt y2 (hy ▸ by simp)
  have hy3 : y3 < base := hlt y3 (hy ▸ by simp)
  have hy4 : y4 < base := hlt y4 (hy ▸ by simp)
  have hy5 : y5 < base := hlt y5 (hy ▸ by simp)
  dsimp only [packBaseList, List.foldl_cons, List.foldl_nil]
  simp only [Nat.zero_mul, Nat.zero_add]
  have h01 : y0 * base + y1 < base * base := by nlinarith
  have h02 : (y0 * base + y1) * base + y2 < base ^ 3 := by nlinarith
  have h03 : ((y0 * base + y1) * base + y2) * base + y3 < base ^ 4 := by nlinarith
  have h04 : (((y0 * base + y1) * base + y2) * base + y3) * base + y4 < base ^ 5 := by nlinarith
  nlinarith

lemma packBaseList_6_inj {base : ℕ}
    {xs ys : List ℕ} (hxlen : xs.length = 6) (hylen : ys.length = 6)
    (hxlt : ∀ a ∈ xs, a < base) (hylt : ∀ b ∈ ys, b < base)
    (heq : packBaseList base xs = packBaseList base ys) : xs = ys := by
  rcases list_length_eq_six hxlen with ⟨x0, x1, x2, x3, x4, x5, rfl⟩
  rcases list_length_eq_six hylen with ⟨y0, y1, y2, y3, y4, y5, rfl⟩
  have hx0 : x0 < base := hxlt x0 (by simp); have hx1 : x1 < base := hxlt x1 (by simp)
  have hx2 : x2 < base := hxlt x2 (by simp); have hx3 : x3 < base := hxlt x3 (by simp)
  have hx4 : x4 < base := hxlt x4 (by simp); have hx5 : x5 < base := hxlt x5 (by simp)
  have hy0 : y0 < base := hylt y0 (by simp); have hy1 : y1 < base := hylt y1 (by simp)
  have hy2 : y2 < base := hylt y2 (by simp); have hy3 : y3 < base := hylt y3 (by simp)
  have hy4 : y4 < base := hylt y4 (by simp); have hy5 : y5 < base := hylt y5 (by simp)
  dsimp only [packBaseList, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add] at heq
  have step : ∀ (a b c d : ℕ), c < base → d < base → a * base + c = b * base + d → a = b ∧ c = d := by
    intro a b c d hc hd h
    have hm := congrArg (· % base) h
    have hd' := congrArg (· / base) h
    have hb : 0 < base := lt_of_le_of_lt (Nat.zero_le c) hc
    rw [mul_comm a base, mul_comm b base] at hm hd'
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd] at hm
    rw [Nat.mul_add_div hb, Nat.mul_add_div hb, Nat.div_eq_of_lt hc, Nat.div_eq_of_lt hd, Nat.add_zero, Nat.add_zero] at hd'
    exact ⟨hd', hm⟩
  obtain ⟨h4, rfl⟩ := step _ _ x5 y5 hx5 hy5 heq
  obtain ⟨h3, rfl⟩ := step _ _ x4 y4 hx4 hy4 h4
  obtain ⟨h2, rfl⟩ := step _ _ x3 y3 hx3 hy3 h3
  obtain ⟨h1, rfl⟩ := step _ _ x2 y2 hx2 hy2 h2
  obtain ⟨h0, rfl⟩ := step _ _ x1 y1 hx1 hy1 h1
  have : x0 = y0 := by simpa using h0
  subst this; rfl

private lemma foldl_min_le_init (l : List ℕ) (B : ℕ) : l.foldl min B ≤ B := by
  induction l generalizing B with
  | nil => exact le_refl B
  | cons a t ih => exact le_trans (ih (min B a)) (min_le_left B a)

private lemma foldl_min_le_mem (l : List ℕ) (B x : ℕ) (hx : x ∈ l) : l.foldl min B ≤ x := by
  induction l generalizing B with
  | nil => cases hx
  | cons a t ih =>
      rcases List.mem_cons.mp hx with rfl | ht
      · exact le_trans (foldl_min_le_init t (min B x)) (min_le_right B x)
      · exact ih (min B a) ht

private lemma le_foldl_min_iff (x B : ℕ) (l : List ℕ) :
    x ≤ l.foldl min B ↔ x ≤ B ∧ ∀ a ∈ l, x ≤ a := by
  induction l generalizing B with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, ih, le_min_iff, List.mem_cons, forall_eq_or_imp]
      tauto

private lemma foldl_min_mem (B : ℕ) (l : List ℕ) :
    l.foldl min B = B ∨ l.foldl min B ∈ l := by
  induction l generalizing B with
  | nil => left; rfl
  | cons a t ih =>
      simp only [List.foldl_cons, List.mem_cons]
      rcases ih (min B a) with h | h
      · rw [h]
        rcases min_cases B a with ⟨h1, _⟩ | ⟨h1, _⟩
        · left; exact h1
        · right; left; exact h1
      · right; right; exact h

/-- Minimum of a non-empty list of natural numbers. -/
def listMin : List ℕ → ℕ
  | [] => 0
  | x :: xs => xs.foldl min x

lemma listMin_le_mem {xs : List ℕ} {a : ℕ} (ha : a ∈ xs) : listMin xs ≤ a := by
  cases xs with
  | nil => cases ha
  | cons x t =>
      dsimp only [listMin]
      rcases List.mem_cons.mp ha with rfl | ht
      · exact ((le_foldl_min_iff (t.foldl min a) a t).mp (le_refl _)).1
      · exact ((le_foldl_min_iff (t.foldl min x) x t).mp (le_refl _)).2 a ht

lemma listMin_mem {xs : List ℕ} (hne : xs ≠ []) : listMin xs ∈ xs := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x t =>
      dsimp only [listMin]
      rcases foldl_min_mem x t with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem x h

lemma listMin_eq_of_mem_iff {l1 l2 : List ℕ} (h1 : l1 ≠ []) (h2 : l2 ≠ [])
    (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) : listMin l1 = listMin l2 := by
  apply le_antisymm
  · cases l2 with
    | nil => exact (h2 rfl).elim
    | cons x t =>
        dsimp only [listMin]
        exact (le_foldl_min_iff _ _ _).mpr
          ⟨listMin_le_mem ((hmem x).mpr List.mem_cons_self),
           fun a ha => listMin_le_mem ((hmem a).mpr (List.mem_cons_of_mem x ha))⟩
  · cases l1 with
    | nil => exact (h1 rfl).elim
    | cons x t =>
        dsimp only [listMin]
        exact (le_foldl_min_iff _ _ _).mpr
          ⟨listMin_le_mem ((hmem x).mp List.mem_cons_self),
           fun a ha => listMin_le_mem ((hmem a).mp (List.mem_cons_of_mem x ha))⟩

/-! ### Section 2: General Finite Group-Orbit Double Counting -/

/-- Exact finite-group orbit double counting:
for any `G`-action on finite `α` with `G`-invariant `code` whose fibers are transitive `G`-orbits,
and ANY weight `F : α → ℤ`,
`(|O(x0)| : ℤ) * ∑ g : G, F (g • x0) = (|G| : ℤ) * ∑ y ∈ O(x0), F y`. -/
theorem sum_group_eq_orbit_sum {G α : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype α] [DecidableEq α] [MulAction G α]
    (code : α → ℕ) (hcode : ∀ (g : G) (x : α), code (g • x) = code x)
    (htrans : ∀ (x y : α), code x = code y → ∃ g : G, g • x = y)
    (F : α → ℤ) (x0 : α) :
    let O := Finset.univ.filter (fun y : α => code y = code x0)
    (O.card : ℤ) * ∑ g : G, F (g • x0) = (Fintype.card G : ℤ) * ∑ y ∈ O, F y := by
  intro O
  have hconst : ∀ y ∈ O, ∑ g : G, F (g • y) = ∑ g : G, F (g • x0) := by
    intro y hy
    have hcy : code x0 = code y := ((mem_filter.mp hy).2).symm
    rcases htrans x0 y hcy with ⟨h, rfl⟩
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
    simp only [Equiv.coe_mulRight, mul_smul]
  have hLHS : ∑ y ∈ O, ∑ g : G, F (g • y) = (O.card : ℤ) * ∑ g : G, F (g • x0) := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hRHS : ∑ y ∈ O, ∑ g : G, F (g • y) = (Fintype.card G : ℤ) * ∑ y ∈ O, F y := by
    rw [Finset.sum_comm]
    have hact : ∀ g : G, ∑ y ∈ O, F (g • y) = ∑ y ∈ O, F y := by
      intro g
      refine Finset.sum_bij (fun y _ => g • y) ?_ ?_ ?_ ?_
      · intro y hy
        rw [mem_filter] at hy ⊢
        exact ⟨mem_univ _, (hcode g y).trans hy.2⟩
      · intro y1 _ y2 _ h
        exact MulAction.injective g h
      · intro y hy
        dsimp only [O] at hy ⊢
        rw [mem_filter] at hy
        refine ⟨g⁻¹ • y, Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (hcode g⁻¹ y).trans hy.2⟩), ?_⟩
        simp [smul_smul]
      · intro _ _; rfl
    simp_rw [hact, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact hLHS.symm.trans hRHS

/-! ### Section 3: `PermFix m ku`, 4 Block Actions, and Canonicalizers -/

/-- Subgroup of `Equiv.Perm (Fin m)` fixing `0..ku-1`. -/
def PermFix (m ku : ℕ) : Subgroup (Equiv.Perm (Fin m)) where
  carrier := {τ | ∀ c : Fin m, c.val < ku → τ c = c}
  mul_mem' h1 h2 c hc := by simp [h2 c hc, h1 c hc]
  one_mem' _ _ := rfl
  inv_mem' h c hc := by rw [Equiv.Perm.inv_eq_iff_eq]; exact (h c hc).symm

instance instDecidablePredPermFix (m ku : ℕ) : DecidablePred (· ∈ PermFix m ku) :=
  fun _ => Fintype.decidableForallFintype

instance instFintypePermFix (m ku : ℕ) : Fintype (PermFix m ku) :=
  Subtype.fintype (· ∈ PermFix m ku)

lemma card_permFix {m ku : ℕ} (hku : ku ≤ m) :
    Fintype.card (PermFix m ku) = Nat.factorial (m - ku) := by
  let S : Type := {c : Fin m // ku ≤ c.val}
  have heq_S : S ≃ Fin (m - ku) :=
    { toFun := fun ⟨c, hc⟩ => ⟨c.val - ku, by omega⟩
      invFun := fun ⟨i, hi⟩ => ⟨⟨ku + i, by omega⟩, by simp⟩
      left_inv := fun ⟨⟨c, hc⟩, h⟩ => Subtype.ext (Fin.ext (by dsimp; rw [Nat.add_sub_of_le h]))
      right_inv := fun ⟨i, hi⟩ => Fin.ext (by dsimp; omega) }
  let ePerm : PermFix m ku ≃ Equiv.Perm S :=
    { toFun := fun ⟨τ, hτ⟩ =>
        { toFun := fun ⟨c, hc⟩ => ⟨τ c, by
            by_contra hlt
            push Not at hlt
            have hfix : τ (τ c) = τ c := hτ (τ c) hlt
            have hc' : τ c = c := τ.injective hfix
            omega⟩
          invFun := fun ⟨c, hc⟩ => ⟨τ⁻¹ c, by
            by_contra hlt
            push Not at hlt
            have hfix : τ (τ⁻¹ c) = τ⁻¹ c := hτ (τ⁻¹ c) hlt
            change τ (Equiv.symm τ c) = τ⁻¹ c at hfix
            rw [Equiv.apply_symm_apply] at hfix
            omega⟩
          left_inv := fun ⟨c, _⟩ => Subtype.ext (τ.left_inv c)
          right_inv := fun ⟨c, _⟩ => Subtype.ext (τ.right_inv c) }
      invFun := fun ρ => ⟨{
        toFun := fun c => if h : c.val < ku then c else (ρ ⟨c, le_of_not_gt h⟩).val
        invFun := fun c => if h : c.val < ku then c else (ρ⁻¹ ⟨c, le_of_not_gt h⟩).val
        left_inv := fun c => by
          by_cases h : c.val < ku
          · simp [h]
          · have h' : ¬ ((ρ ⟨c, le_of_not_gt h⟩).val.val < ku) :=
              not_lt_of_ge (ρ ⟨c, le_of_not_gt h⟩).property
            dsimp only
            rw [dif_neg h, dif_neg h']
            exact congrArg Subtype.val (ρ.symm_apply_apply _)
        right_inv := fun c => by
          by_cases h : c.val < ku
          · simp [h]
          · have h' : ¬ ((ρ⁻¹ ⟨c, le_of_not_gt h⟩).val.val < ku) :=
              not_lt_of_ge (ρ⁻¹ ⟨c, le_of_not_gt h⟩).property
            dsimp only
            rw [dif_neg h, dif_neg h']
            exact congrArg Subtype.val (ρ.apply_symm_apply _) }, fun c hc => by simp [hc]⟩
      left_inv := fun ⟨τ, hτ⟩ => by
        apply Subtype.ext; ext c
        by_cases h : c.val < ku
        · simp [h, hτ c h]
        · simp [h]
      right_inv := fun ρ => by
        ext ⟨c, hc⟩
        have h : ¬ c.val < ku := not_lt_of_ge hc
        simp [h] }
  rw [Fintype.card_congr ePerm, Fintype.card_congr (Equiv.permCongr heq_S), Fintype.card_perm, Fintype.card_fin]

/-- Normalized `v1` flag type `{ (a, b, c) // a ≤ b }`. -/
abbrev V1Flag (m : ℕ) := {x : Fin m × Fin m × Fin m // x.1 ≤ x.2.1}

/-- Normalize an ordered triple `(a, b, c)` into `V1Flag m` by swapping `a, b` if needed. -/
def normV1 {m : ℕ} (x : Fin m × Fin m × Fin m) : V1Flag m :=
  if h : x.1 ≤ x.2.1 then ⟨x, h⟩ else ⟨(x.2.1, x.1, x.2.2), le_of_not_ge h⟩

lemma normV1_symm {m : ℕ} (a b c : Fin m) :
    normV1 (a, b, c) = normV1 (b, a, c) := by
  unfold normV1
  by_cases hab : a ≤ b <;> by_cases hba : b ≤ a
  · have hEq : a = b := le_antisymm hab hba
    subst hEq; simp
  · simp [hab, hba]
  · simp [hab, hba]
  · exact False.elim (hab (le_trans (le_of_not_ge hba) (le_of_not_ge hab |> fun _ => le_refl _)) |> fun _ =>
      by cases le_total a b <;> contradiction)

lemma normV1_self {m : ℕ} (x : V1Flag m) : normV1 x.1 = x := by
  unfold normV1; simp [x.2]

private lemma normV1_map {m : ℕ} (φ : Equiv.Perm (Fin m)) (x : Fin m × Fin m × Fin m) :
    normV1 (φ (normV1 x).1.1, φ (normV1 x).1.2.1, φ (normV1 x).1.2.2) =
    normV1 (φ x.1, φ x.2.1, φ x.2.2) := by
  unfold normV1
  by_cases hx : x.1 ≤ x.2.1
  · simp [hx]
  · simp only [hx, ↓reduceDIte]
    exact normV1_symm (φ x.2.1) (φ x.1) (φ x.2.2)

/-- Group acting on pairs of `V1Flag m`: `Perm (Fin 2) × Perm (Fin m)`. -/
abbrev GV1 (m : ℕ) := Equiv.Perm (Fin 2) × Equiv.Perm (Fin m)

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

instance instMulActionGV1 (m : ℕ) : MulAction (GV1 m) (V1Flag m × V1Flag m) where
  smul g p :=
    let p1 := normV1 (g.2 p.1.1.1, g.2 p.1.1.2.1, g.2 p.1.1.2.2)
    let p2 := normV1 (g.2 p.2.1.1, g.2 p.2.1.2.1, g.2 p.2.1.2.2)
    if g.1 0 = 0 then (p1, p2) else (p2, p1)
  one_smul p := by
    dsimp only [HSMul.hSMul, SMul.smul]
    simp [normV1_self]
  mul_smul g1 g2 p := by
    rcases g1 with ⟨s1, φ1⟩; rcases g2 with ⟨s2, φ2⟩
    have hs1 : s1 0 = 0 ∨ s1 0 = 1 := fin2_eq (s1 0)
    have hs2 : s2 0 = 0 ∨ s2 0 = 1 := fin2_eq (s2 0)
    have hs1_1 : s1 0 = 0 → s1 1 = 1 := fun h => by
      have hne : s1 1 ≠ s1 0 := s1.injective.ne (by decide)
      rw [h] at hne; exact (fin2_eq (s1 1)).resolve_left hne
    have hs1_0 : s1 0 = 1 → s1 1 = 0 := fun h => by
      have hne : s1 1 ≠ s1 0 := s1.injective.ne (by decide)
      rw [h] at hne; exact (fin2_eq (s1 1)).resolve_right hne
    dsimp only [HSMul.hSMul, SMul.smul]
    rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2
    · have h12 : (s1 * s2) 0 = 0 := by simp [Equiv.Perm.mul_apply, h1, h2]
      simp [h1, h2, h12, normV1_map]
    · have h12 : (s1 * s2) 0 = 1 := by simp [Equiv.Perm.mul_apply, h2, hs1_1 h1]
      simp [h1, h2, h12, normV1_map]
    · have h12 : (s1 * s2) 0 = 1 := by simp [Equiv.Perm.mul_apply, h1, h2]
      simp [h1, h2, h12, normV1_map]
    · have h12 : (s1 * s2) 0 = 0 := by simp [Equiv.Perm.mul_apply, h2, hs1_0 h1]
      simp [h1, h2, h12, normV1_map]

/-- Fast `ℕ`-level canonical code for a `v1` pair `(a1,b1,c1), (a2,b2,c2)`. -/
def canonV1CodeN (base a1 b1 c1 a2 b2 c2 : ℕ) : ℕ :=
  listMin [
    packBaseList base (rgsFrom 0 [a1, b1, c1, a2, b2, c2]),
    packBaseList base (rgsFrom 0 [a1, b1, c1, b2, a2, c2]),
    packBaseList base (rgsFrom 0 [b1, a1, c1, a2, b2, c2]),
    packBaseList base (rgsFrom 0 [b1, a1, c1, b2, a2, c2]),
    packBaseList base (rgsFrom 0 [a2, b2, c2, a1, b1, c1]),
    packBaseList base (rgsFrom 0 [a2, b2, c2, b1, a1, c1]),
    packBaseList base (rgsFrom 0 [b2, a2, c2, a1, b1, c1]),
    packBaseList base (rgsFrom 0 [b2, a2, c2, b1, a1, c1])
  ]

def canonV1Code {m : ℕ} (p : V1Flag m × V1Flag m) : ℕ :=
  canonV1CodeN m p.1.1.1.val p.1.1.2.1.val p.1.1.2.2.val p.2.1.1.val p.2.1.2.1.val p.2.1.2.2.val

private lemma canonV1CodeN_swap1 (base a1 b1 c1 a2 b2 c2 : ℕ) :
    canonV1CodeN base a1 b1 c1 a2 b2 c2 = canonV1CodeN base b1 a1 c1 a2 b2 c2 := by
  apply listMin_eq_of_mem_iff (by simp) (by simp)
  intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto

private lemma canonV1CodeN_swap2 (base a1 b1 c1 a2 b2 c2 : ℕ) :
    canonV1CodeN base a1 b1 c1 a2 b2 c2 = canonV1CodeN base a1 b1 c1 b2 a2 c2 := by
  apply listMin_eq_of_mem_iff (by simp) (by simp)
  intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto

private lemma canonV1CodeN_swapPair (base a1 b1 c1 a2 b2 c2 : ℕ) :
    canonV1CodeN base a1 b1 c1 a2 b2 c2 = canonV1CodeN base a2 b2 c2 a1 b1 c1 := by
  apply listMin_eq_of_mem_iff (by simp) (by simp)
  intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto

private lemma canonV1CodeN_norm {m : ℕ} (x y : Fin m × Fin m × Fin m) :
    canonV1CodeN m (normV1 x).1.1.val (normV1 x).1.2.1.val (normV1 x).1.2.2.val
      (normV1 y).1.1.val (normV1 y).1.2.1.val (normV1 y).1.2.2.val =
    canonV1CodeN m x.1.val x.2.1.val x.2.2.val y.1.val y.2.1.val y.2.2.val := by
  unfold normV1
  by_cases hx : x.1 ≤ x.2.1 <;> by_cases hy : y.1 ≤ y.2.1
  · simp [hx, hy]
  · simp [hx, hy, canonV1CodeN_swap2]
  · simp [hx, hy, canonV1CodeN_swap1]
  · simp [hx, hy, canonV1CodeN_swap1, canonV1CodeN_swap2]

lemma canonV1Code_smul {m : ℕ} (g : GV1 m) (p : V1Flag m × V1Flag m) :
    canonV1Code (g • p) = canonV1Code p := by
  rcases g with ⟨s, φ⟩
  change canonV1Code (if s 0 = 0 then _ else _) = _
  have hbase : canonV1CodeN m (normV1 (φ p.1.1.1, φ p.1.1.2.1, φ p.1.1.2.2)).1.1.val
      (normV1 (φ p.1.1.1, φ p.1.1.2.1, φ p.1.1.2.2)).1.2.1.val
      (normV1 (φ p.1.1.1, φ p.1.1.2.1, φ p.1.1.2.2)).1.2.2.val
      (normV1 (φ p.2.1.1, φ p.2.1.2.1, φ p.2.1.2.2)).1.1.val
      (normV1 (φ p.2.1.1, φ p.2.1.2.1, φ p.2.1.2.2)).1.2.1.val
      (normV1 (φ p.2.1.1, φ p.2.1.2.1, φ p.2.1.2.2)).1.2.2.val = canonV1Code p := by
    rw [canonV1CodeN_norm]
    unfold canonV1CodeN canonV1Code
    have hmap : ∀ l : List ℕ,
        packBaseList m (rgsFrom 0 (l.map (permFun φ))) = packBaseList m (rgsFrom 0 l) := fun l => by
      rw [rgsFrom_map_inj (permFun_injective φ) (fun _ h => by omega)]
    have h1 : rgsFrom 0 [((φ p.1.1.1).val), ((φ p.1.1.2.1).val), ((φ p.1.1.2.2).val),
                         ((φ p.2.1.1).val), ((φ p.2.1.2.1).val), ((φ p.2.1.2.2).val)] =
              rgsFrom 0 ([p.1.1.1.val, p.1.1.2.1.val, p.1.1.2.2.val,
                          p.2.1.1.val, p.2.1.2.1.val, p.2.1.2.2.val].map (permFun φ)) := by
      simp [permFun]
    simp only [canonV1CodeN]
    have hm : ∀ a1 b1 c1 a2 b2 c2 : Fin m,
        rgsFrom 0 [(φ a1).val, (φ b1).val, (φ c1).val, (φ a2).val, (φ b2).val, (φ c2).val] =
        rgsFrom 0 [a1.val, b1.val, c1.val, a2.val, b2.val, c2.val] := fun a1 b1 c1 a2 b2 c2 => by
      have hh : [(φ a1).val, (φ b1).val, (φ c1).val, (φ a2).val, (φ b2).val, (φ c2).val] =
          [a1.val, b1.val, c1.val, a2.val, b2.val, c2.val].map (permFun φ) := by simp [permFun]
      rw [hh]; exact rgsFrom_map_inj (permFun_injective φ) (fun _ h => by omega) _
    rw [hm, hm, hm, hm, hm, hm, hm, hm]
  split_ifs with hs
  · exact hbase
  · unfold canonV1Code at hbase ⊢
    rw [canonV1CodeN_swapPair] at hbase
    exact hbase

lemma canonV1Code_trans {m : ℕ} (p q : V1Flag m × V1Flag m)
    (heq : canonV1Code p = canonV1Code q) : ∃ g : GV1 m, g • p = q := by
  have hcand : ∀ (x : V1Flag m × V1Flag m),
      ∃ (sw : Bool) (t1 t2 : Bool),
        let f1 := if sw then x.2 else x.1
        let f2 := if sw then x.1 else x.2
        let a1 := if t1 then f1.1.2.1 else f1.1.1
        let b1 := if t1 then f1.1.1 else f1.1.2.1
        let a2 := if t2 then f2.1.2.1 else f2.1.1
        let b2 := if t2 then f2.1.1 else f2.1.2.1
        canonV1Code x = packBaseList m (rgsFrom 0 [a1.val, b1.val, f1.1.2.2.val, a2.val, b2.val, f2.1.2.2.val]) := by
    intro x
    have hmem := listMin_mem (by simp : ([
      packBaseList m (rgsFrom 0 [x.1.1.1.val, x.1.1.2.1.val, x.1.1.2.2.val, x.2.1.1.val, x.2.1.2.1.val, x.2.1.2.2.val]),
      packBaseList m (rgsFrom 0 [x.1.1.1.val, x.1.1.2.1.val, x.1.1.2.2.val, x.2.1.2.1.val, x.2.1.1.val, x.2.1.2.2.val]),
      packBaseList m (rgsFrom 0 [x.1.1.2.1.val, x.1.1.1.val, x.1.1.2.2.val, x.2.1.1.val, x.2.1.2.1.val, x.2.1.2.2.val]),
      packBaseList m (rgsFrom 0 [x.1.1.2.1.val, x.1.1.1.val, x.1.1.2.2.val, x.2.1.2.1.val, x.2.1.1.val, x.2.1.2.2.val]),
      packBaseList m (rgsFrom 0 [x.2.1.1.val, x.2.1.2.1.val, x.2.1.2.2.val, x.1.1.1.val, x.1.1.2.1.val, x.1.1.2.2.val]),
      packBaseList m (rgsFrom 0 [x.2.1.1.val, x.2.1.2.1.val, x.2.1.2.2.val, x.1.1.2.1.val, x.1.1.1.val, x.1.1.2.2.val]),
      packBaseList m (rgsFrom 0 [x.2.1.2.1.val, x.2.1.1.val, x.2.1.2.2.val, x.1.1.1.val, x.1.1.2.1.val, x.1.1.2.2.val]),
      packBaseList m (rgsFrom 0 [x.2.1.2.1.val, x.2.1.1.val, x.2.1.2.2.val, x.1.1.2.1.val, x.1.1.1.val, x.1.1.2.2.val])
    ] : List ℕ) ≠ [])
    change canonV1Code x ∈ _ at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h|h|h|h|h|h|h|h
    · exact ⟨false, false, false, h⟩
    · exact ⟨false, false, true, h⟩
    · exact ⟨false, true, false, h⟩
    · exact ⟨false, true, true, h⟩
    · exact ⟨true, false, false, h⟩
    · exact ⟨true, false, true, h⟩
    · exact ⟨true, true, false, h⟩
    · exact ⟨true, true, true, h⟩
  rcases hcand p with ⟨swp, t1p, t2p, hp⟩
  rcases hcand q with ⟨swq, t1q, t2q, hq⟩
  dsimp only at hp hq
  let f1p := if swp then p.2 else p.1
  let f2p := if swp then p.1 else p.2
  let a1p := if t1p then f1p.1.2.1 else f1p.1.1
  let b1p := if t1p then f1p.1.1 else f1p.1.2.1
  let a2p := if t2p then f2p.1.2.1 else f2p.1.1
  let b2p := if t2p then f2p.1.1 else f2p.1.2.1
  let f1q := if swq then q.2 else q.1
  let f2q := if swq then q.1 else q.2
  let a1q := if t1q then f1q.1.2.1 else f1q.1.1
  let b1q := if t1q then f1q.1.1 else f1q.1.2.1
  let a2q := if t2q then f2q.1.2.1 else f2q.1.1
  let b2q := if t2q then f2q.1.1 else f2q.1.2.1
  have hrgs : rgsFrom 0 [a1p.val, b1p.val, f1p.1.2.2.val, a2p.val, b2p.val, f2p.1.2.2.val] =
              rgsFrom 0 [a1q.val, b1q.val, f1q.1.2.2.val, a2q.val, b2q.val, f2q.1.2.2.val] := by
    apply packBaseList_6_inj (rgsFrom_length 0 _) (rgsFrom_length 0 _)
    · exact rgsFrom_lt (Nat.zero_le m) _ (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Fin.isLt _)
    · exact rgsFrom_lt (Nat.zero_le m) _ (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Fin.isLt _)
    · exact hp.symm.trans (heq.trans hq)
  rcases exists_perm_rgsFrom (Nat.zero_le m) [a1p.val, b1p.val, f1p.1.2.2.val, a2p.val, b2p.val, f2p.1.2.2.val]
    (fun a ha => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Fin.isLt _) with ⟨σp, _, hσp⟩
  rcases exists_perm_rgsFrom (Nat.zero_le m) [a1q.val, b1q.val, f1q.1.2.2.val, a2q.val, b2q.val, f2q.1.2.2.val]
    (fun a ha => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Fin.isLt _) with ⟨σq, _, hσq⟩
  rw [← hσp, ← hσq] at hrgs
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, permFun, Fin.isLt, ↓reduceDIte, Fin.eta] at hrgs
  rcases hrgs with ⟨h0, h1, h2, h3, h4, h5⟩
  let σ : Equiv.Perm (Fin m) := σq⁻¹ * σp
  have ha1 : σ a1p = a1q := by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]; exact Fin.ext h0
  have hb1 : σ b1p = b1q := by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]; exact Fin.ext h1
  have hc1 : σ f1p.1.2.2 = f1q.1.2.2 := by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]; exact Fin.ext h2
  have ha2 : σ a2p = a2q := by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]; exact Fin.ext h3
  have hb2 : σ b2p = b2q := by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]; exact Fin.ext h4
  have hc2 : σ f2p.1.2.2 = f2q.1.2.2 := by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]; exact Fin.ext h5
  have hf1 : normV1 (σ f1p.1.1, σ f1p.1.2.1, σ f1p.1.2.2) = f1q := by
    have hnormp : normV1 (σ a1p, σ b1p, σ f1p.1.2.2) = normV1 (σ f1p.1.1, σ f1p.1.2.1, σ f1p.1.2.2) := by
      cases t1p <;> simp only [a1p, b1p, Bool.false_eq_true, ↓reduceIte, normV1_symm]
    have hnormq : normV1 (a1q, b1q, f1q.1.2.2) = f1q := by
      cases t1q
      · exact normV1_self f1q
      · simp only [a1q, b1q, ↓reduceIte]; rw [normV1_symm]; exact normV1_self f1q
    rw [← hnormp, ha1, hb1, hc1, hnormq]
  have hf2 : normV1 (σ f2p.1.1, σ f2p.1.2.1, σ f2p.1.2.2) = f2q := by
    have hnormp : normV1 (σ a2p, σ b2p, σ f2p.1.2.2) = normV1 (σ f2p.1.1, σ f2p.1.2.1, σ f2p.1.2.2) := by
      cases t2p <;> simp only [a2p, b2p, Bool.false_eq_true, ↓reduceIte, normV1_symm]
    have hnormq : normV1 (a2q, b2q, f2q.1.2.2) = f2q := by
      cases t2q
      · exact normV1_self f2q
      · simp only [a2q, b2q, ↓reduceIte]; rw [normV1_symm]; exact normV1_self f2q
    rw [← hnormp, ha2, hb2, hc2, hnormq]
  let sp : Equiv.Perm (Fin 2) := if swp then Equiv.swap 0 1 else 1
  let sq_ : Equiv.Perm (Fin 2) := if swq then Equiv.swap 0 1 else 1
  refine ⟨(sq_⁻¹ * sp, σ), ?_⟩
  change (if (sq_⁻¹ * sp) 0 = 0 then _ else _) = q
  have hsw01 : (Equiv.swap (0 : Fin 2) 1)⁻¹ = Equiv.swap 0 1 := Equiv.swap_inv 0 1
  cases swp <;> cases swq <;>
    simp only [sp, sq_, Bool.false_eq_true, ↓reduceIte, inv_one, one_mul, mul_one,
      Equiv.Perm.one_apply, hsw01, Equiv.swap_apply_left, Equiv.Perm.mul_apply,
      Fin.one_eq_zero_iff, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, f1p, f2p, f1q, f2q] at hf1 hf2 ⊢
  · exact Prod.ext hf1 hf2
  · exact Prod.ext hf2 hf1
  · exact Prod.ext hf1 hf2
  · exact Prod.ext hf2 hf1

/-! #### `v3` Finite Permutation Helpers & 3 Block Actions (`mono`, `bi`, `rain`) -/

abbrev V3Flag (m : ℕ) := Fin m × Fin m × Fin m

/-- Index of unordered pair `{a, b}` among `0=(0,1), 1=(0,2), 2=(1,2)` on `Fin 3`. -/
def triEdgeIdx (a b : Fin 3) : Fin 3 :=
  if (a == 0 && b == 1) || (a == 1 && b == 0) then 0
  else if (a == 0 && b == 2) || (a == 2 && b == 0) then 1
  else 2

/-- Induced edge-color permutation on `Fin 3` from vertex permutation `vp : Equiv.Perm (Fin 3)`. -/
def edgePerm3 (vp : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) where
  toFun e := match e with
    | 0 => triEdgeIdx (vp 0) (vp 1)
    | 1 => triEdgeIdx (vp 0) (vp 2)
    | 2 => triEdgeIdx (vp 1) (vp 2)
  invFun e := match e with
    | 0 => triEdgeIdx (vp⁻¹ 0) (vp⁻¹ 1)
    | 1 => triEdgeIdx (vp⁻¹ 0) (vp⁻¹ 2)
    | 2 => triEdgeIdx (vp⁻¹ 1) (vp⁻¹ 2)
  left_inv := by revert vp; decide
  right_inv := by revert vp; decide

lemma edgePerm3_one : edgePerm3 (1 : Equiv.Perm (Fin 3)) = 1 := by decide
lemma edgePerm3_mul (v1 v2 : Equiv.Perm (Fin 3)) :
    edgePerm3 (v1 * v2) = edgePerm3 v1 * edgePerm3 v2 := by
  revert v1 v2; decide

/-- Embed `Equiv.Perm (Fin 3)` into `Equiv.Perm (Fin m)` fixing `≥ 3`. -/
def extend3 {m : ℕ} (hm3 : 3 ≤ m) (ρ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin m) where
  toFun c := if h : c.val < 3 then ⟨(ρ ⟨c.val, h⟩).val, lt_of_lt_of_le (Fin.isLt _) hm3⟩ else c
  invFun c := if h : c.val < 3 then ⟨(ρ⁻¹ ⟨c.val, h⟩).val, lt_of_lt_of_le (Fin.isLt _) hm3⟩ else c
  left_inv c := by
    by_cases h : c.val < 3
    · have h' : (ρ ⟨c.val, h⟩).val < 3 := Fin.isLt _
      simp [h, h']
    · simp [h]
  right_inv c := by
    by_cases h : c.val < 3
    · simp [h]
    · simp [h]

lemma extend3_one {m : ℕ} (hm3 : 3 ≤ m) : extend3 hm3 1 = 1 := by
  ext c; simp [extend3]

lemma extend3_mul {m : ℕ} (hm3 : 3 ≤ m) (ρ1 ρ2 : Equiv.Perm (Fin 3)) :
    extend3 hm3 (ρ1 * ρ2) = extend3 hm3 ρ1 * extend3 hm3 ρ2 := by
  ext c
  by_cases h : c.val < 3
  · simp [extend3, h, Equiv.Perm.mul_apply]
  · simp [extend3, h]

lemma extend3_comm_permFix {m : ℕ} (hm3 : 3 ≤ m) (ρ : Equiv.Perm (Fin 3)) (τ : PermFix m 3) :
    extend3 hm3 ρ * τ.1 = τ.1 * extend3 hm3 ρ := by
  ext c
  by_cases h : c.val < 3
  · have h' : ((ρ ⟨c.val, h⟩).val) < 3 := Fin.isLt _
    have hτ1 : τ.1 c = c := τ.2 c h
    have hτ2 : τ.1 ⟨(ρ ⟨c.val, h⟩).val, lt_of_lt_of_le (Fin.isLt _) hm3⟩ =
        ⟨(ρ ⟨c.val, h⟩).val, lt_of_lt_of_le (Fin.isLt _) hm3⟩ := τ.2 _ h'
    simp [Equiv.Perm.mul_apply, extend3, h, hτ1, hτ2]
  · have hτ : ¬ (τ.1 c).val < 3 := by
      intro hlt; exact h (by rw [← τ.1.injective (τ.2 (τ.1 c) hlt)]; exact hlt)
    simp [Equiv.Perm.mul_apply, extend3, h, hτ]

/-- Permute 3 coordinates of `(a, b, c) : V3Flag m` by `vp : Equiv.Perm (Fin 3)`: `(vp • f)[k] = f[vp⁻¹ k]`. -/
def permCoords3 {m : ℕ} (vp : Equiv.Perm (Fin 3)) (f : V3Flag m) : V3Flag m :=
  let get (i : Fin 3) : Fin m := match i with | 0 => f.1 | 1 => f.2.1 | 2 => f.2.2
  (get (vp⁻¹ 0), get (vp⁻¹ 1), get (vp⁻¹ 2))

lemma permCoords3_one {m : ℕ} (f : V3Flag m) : permCoords3 1 f = f := by
  rcases f with ⟨a, b, c⟩; rfl

lemma permCoords3_mul {m : ℕ} (v1 v2 : Equiv.Perm (Fin 3)) (f : V3Flag m) :
    permCoords3 (v1 * v2) f = permCoords3 v1 (permCoords3 v2 f) := by
  rcases f with ⟨a, b, c⟩
  unfold permCoords3
  have hv : ∀ i : Fin 3, Equiv.symm (v1 * v2) i = Equiv.symm v2 (Equiv.symm v1 i) := by
    intro i; change ((v1 * v2)⁻¹ i) = _; rw [mul_inv_rev]; rfl
  rcases fin3_eq (Equiv.symm v1 0) with h0|h0|h0 <;>
  rcases fin3_eq (Equiv.symm v1 1) with h1|h1|h1 <;>
  rcases fin3_eq (Equiv.symm v1 2) with h2|h2|h2 <;>
  simp [h0, h1, h2]

/-- Map a permutation `φ : Equiv.Perm (Fin m)` across a `V3Flag m`. -/
def mapColor3 {m : ℕ} (φ : Equiv.Perm (Fin m)) (f : V3Flag m) : V3Flag m :=
  (φ f.1, φ f.2.1, φ f.2.2)

lemma mapColor3_one {m : ℕ} (f : V3Flag m) : mapColor3 1 f = f := rfl
lemma mapColor3_mul {m : ℕ} (φ1 φ2 : Equiv.Perm (Fin m)) (f : V3Flag m) :
    mapColor3 (φ1 * φ2) f = mapColor3 φ1 (mapColor3 φ2 f) := rfl

lemma mapColor3_permCoords3 {m : ℕ} (φ : Equiv.Perm (Fin m)) (vp : Equiv.Perm (Fin 3)) (f : V3Flag m) :
    mapColor3 φ (permCoords3 vp f) = permCoords3 vp (mapColor3 φ f) := by
  rcases f with ⟨a, b, c⟩
  unfold mapColor3 permCoords3
  rcases fin3_eq (Equiv.symm vp 0) with h0|h0|h0 <;>
  rcases fin3_eq (Equiv.symm vp 1) with h1|h1|h1 <;>
  rcases fin3_eq (Equiv.symm vp 2) with h2|h2|h2 <;>
  simp [h0, h1, h2]

/-- General parameterized `v3` action for `mono` (`ku=1`), `bi` (`ku=2`), `rain` (`ku=3`). -/
def v3Smul {m : ℕ} (hm3 : 3 ≤ m) (useCM : Bool)
    (s : Equiv.Perm (Fin 2)) (vp : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin m))
    (p : V3Flag m × V3Flag m) : V3Flag m × V3Flag m :=
  let φ := if useCM then τ * extend3 hm3 (edgePerm3 vp) else τ
  let p1 := mapColor3 φ (permCoords3 vp p.1)
  let p2 := mapColor3 φ (permCoords3 vp p.2)
  if s 0 = 0 then (p1, p2) else (p2, p1)

lemma v3Smul_mul {m : ℕ} (hm3 : 3 ≤ m) (useCM : Bool) (ku : ℕ)
    (hcm_comm : useCM = true → ku = 3)
    (s1 s2 : Equiv.Perm (Fin 2)) (v1 v2 : Equiv.Perm (Fin 3)) (τ1 τ2 : PermFix m ku)
    (p : V3Flag m × V3Flag m) :
    v3Smul hm3 useCM (s1 * s2) (v1 * v2) (τ1.1 * τ2.1) p =
    v3Smul hm3 useCM s1 v1 τ1.1 (v3Smul hm3 useCM s2 v2 τ2.1 p) := by
  unfold v3Smul
  have hs1 : s1 0 = 0 ∨ s1 0 = 1 := fin2_eq (s1 0)
  have hs2 : s2 0 = 0 ∨ s2 0 = 1 := fin2_eq (s2 0)
  have hs1_1 : s1 0 = 0 → s1 1 = 1 := fun h => by
    have hne : s1 1 ≠ s1 0 := s1.injective.ne (by decide)
    rw [h] at hne; exact (fin2_eq (s1 1)).resolve_left hne
  have hs1_0 : s1 0 = 1 → s1 1 = 0 := fun h => by
    have hne : s1 1 ≠ s1 0 := s1.injective.ne (by decide)
    rw [h] at hne; exact (fin2_eq (s1 1)).resolve_right hne
  have hφ : (if useCM then (τ1.1 * τ2.1) * extend3 hm3 (edgePerm3 (v1 * v2)) else τ1.1 * τ2.1) =
      (if useCM then τ1.1 * extend3 hm3 (edgePerm3 v1) else τ1.1) *
      (if useCM then τ2.1 * extend3 hm3 (edgePerm3 v2) else τ2.1) := by
    cases useCM
    · rfl
    · simp only [↓reduceIte, edgePerm3_mul, extend3_mul]
      rcases hcm_comm rfl with rfl
      have hcomm := extend3_comm_permFix hm3 (edgePerm3 v1) τ2
      calc (τ1.1 * τ2.1) * (extend3 hm3 (edgePerm3 v1) * extend3 hm3 (edgePerm3 v2))
          = τ1.1 * ((τ2.1 * extend3 hm3 (edgePerm3 v1)) * extend3 hm3 (edgePerm3 v2)) := by group
        _ = τ1.1 * ((extend3 hm3 (edgePerm3 v1) * τ2.1) * extend3 hm3 (edgePerm3 v2)) := by rw [← hcomm]
        _ = (τ1.1 * extend3 hm3 (edgePerm3 v1)) * (τ2.1 * extend3 hm3 (edgePerm3 v2)) := by group
  have hact : ∀ q : V3Flag m,
      mapColor3 (if useCM then (τ1.1 * τ2.1) * extend3 hm3 (edgePerm3 (v1 * v2)) else τ1.1 * τ2.1)
        (permCoords3 (v1 * v2) q) =
      mapColor3 (if useCM then τ1.1 * extend3 hm3 (edgePerm3 v1) else τ1.1)
        (permCoords3 v1 (mapColor3 (if useCM then τ2.1 * extend3 hm3 (edgePerm3 v2) else τ2.1)
          (permCoords3 v2 q))) := by
    intro q
    rw [hφ, permCoords3_mul, ← mapColor3_permCoords3, mapColor3_mul]
  rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2
  · have h12 : (s1 * s2) 0 = 0 := by simp [Equiv.Perm.mul_apply, h1, h2]
    simp [h1, h2, h12, hact]
  · have h12 : (s1 * s2) 0 = 1 := by simp [Equiv.Perm.mul_apply, h2, hs1_1 h1]
    simp [h1, h2, h12, hact]
  · have h12 : (s1 * s2) 0 = 1 := by simp [Equiv.Perm.mul_apply, h1, h2]
    simp [h1, h2, h12, hact]
  · have h12 : (s1 * s2) 0 = 0 := by simp [Equiv.Perm.mul_apply, h2, hs1_0 h1]
    simp [h1, h2, h12, hact]

/-- `S₂` embedded in `Equiv.Perm (Fin 3)` fixing `2`. -/
def perm3Of2 (s : Equiv.Perm (Fin 2)) : Equiv.Perm (Fin 3) :=
  if s 0 = 0 then 1 else Equiv.swap 0 1

lemma perm3Of2_one : perm3Of2 1 = 1 := by simp [perm3Of2]

lemma perm3Of2_mul (s1 s2 : Equiv.Perm (Fin 2)) : perm3Of2 (s1 * s2) = perm3Of2 s1 * perm3Of2 s2 := by
  revert s1 s2; decide

lemma v3Smul_one {m : ℕ} (hm3 : 3 ≤ m) (useCM : Bool) (p : V3Flag m × V3Flag m) :
    v3Smul hm3 useCM 1 1 1 p = p := by
  unfold v3Smul
  cases useCM
  · simp [permCoords3_one, mapColor3_one]
  · simp [edgePerm3_one, extend3_one, permCoords3_one, mapColor3_one]

/-- Block-parametrized `v3` automorphism groups (`mono`, `bi`, `rain`). -/
abbrev GMono (m : ℕ) := Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3) × PermFix m 1
abbrev GBi (m : ℕ) := Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) × PermFix m 2
abbrev GRain (m : ℕ) := Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3) × PermFix m 3

@[instance_reducible]
def instMulActionGMono (m : ℕ) (hm3 : 3 ≤ m) : MulAction (GMono m) (V3Flag m × V3Flag m) where
  smul g p := v3Smul hm3 false g.1 g.2.1 g.2.2.1 p
  one_smul p := v3Smul_one hm3 false p
  mul_smul g1 g2 p := v3Smul_mul hm3 false 1 (fun h => by cases h) g1.1 g2.1 g1.2.1 g2.2.1 g1.2.2 g2.2.2 p

@[instance_reducible]
def instMulActionGBi (m : ℕ) (hm3 : 3 ≤ m) : MulAction (GBi m) (V3Flag m × V3Flag m) where
  smul g p := v3Smul hm3 false g.1 (perm3Of2 g.2.1) g.2.2.1 p
  one_smul p := by
    change v3Smul hm3 false 1 (perm3Of2 1) 1 p = p
    rw [perm3Of2_one]; exact v3Smul_one hm3 false p
  mul_smul g1 g2 p := by
    change v3Smul hm3 false (g1.1 * g2.1) (perm3Of2 (g1.2.1 * g2.2.1)) (g1.2.2.1 * g2.2.2.1) p = _
    rw [perm3Of2_mul]
    exact v3Smul_mul hm3 false 2 (fun h => by cases h) g1.1 g2.1 (perm3Of2 g1.2.1) (perm3Of2 g2.2.1) g1.2.2 g2.2.2 p

@[instance_reducible]
def instMulActionGRain (m : ℕ) (hm3 : 3 ≤ m) : MulAction (GRain m) (V3Flag m × V3Flag m) where
  smul g p := v3Smul hm3 true g.1 g.2.1 g.2.2.1 p
  one_smul p := v3Smul_one hm3 true p
  mul_smul g1 g2 p := v3Smul_mul hm3 true 3 (fun _ => rfl) g1.1 g2.1 g1.2.1 g2.2.1 g1.2.2 g2.2.2 p

lemma card_GMono {m : ℕ} (hm1 : 1 ≤ m) : Fintype.card (GMono m) = 12 * Nat.factorial (m - 1) := by
  unfold GMono
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin, card_permFix hm1]
  have h : Nat.factorial 2 * Nat.factorial 3 = 12 := by decide
  nlinarith

lemma card_GBi {m : ℕ} (hm2 : 2 ≤ m) : Fintype.card (GBi m) = 4 * Nat.factorial (m - 2) := by
  unfold GBi
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, card_permFix hm2]
  have h : Nat.factorial 2 * Nat.factorial 2 = 4 := by decide
  nlinarith

lemma card_GRain {m : ℕ} (hm3 : 3 ≤ m) : Fintype.card (GRain m) = 12 * Nat.factorial (m - 3) := by
  unfold GRain
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin, card_permFix hm3]
  have h : Nat.factorial 2 * Nat.factorial 3 = 12 := by decide
  nlinarith

/-- Fast `ℕ`-level canonical code for `v3` blocks: `b = 0 (mono), 1 (bi), 2 (rain)`. -/
def canonV3CodeN (b : Fin 3) (base a0 a1 a2 b0 b1 b2 : ℕ) : ℕ :=
  let eval1 (ku : ℕ) (x0 x1 x2 y0 y1 y2 : ℕ) : ℕ :=
    packBaseList base (rgsFrom ku [x0, x1, x2, y0, y1, y2])
  match b with
  | 0 =>
      listMin [
        eval1 1 a0 a1 a2 b0 b1 b2, eval1 1 a0 a2 a1 b0 b2 b1,
        eval1 1 a1 a0 a2 b1 b0 b2, eval1 1 a2 a0 a1 b2 b0 b1,
        eval1 1 a1 a2 a0 b1 b2 b0, eval1 1 a2 a1 a0 b2 b1 b0,
        eval1 1 b0 b1 b2 a0 a1 a2, eval1 1 b0 b2 b1 a0 a2 a1,
        eval1 1 b1 b0 b2 a1 a0 a2, eval1 1 b2 b0 b1 a2 a0 a1,
        eval1 1 b1 b2 b0 a1 a2 a0, eval1 1 b2 b1 b0 a2 a1 a0
      ]
  | 1 =>
      listMin [
        eval1 2 a0 a1 a2 b0 b1 b2, eval1 2 a1 a0 a2 b1 b0 b2,
        eval1 2 b0 b1 b2 a0 a1 a2, eval1 2 b1 b0 b2 a1 a0 a2
      ]
  | 2 =>
      let mp (c0 c1 c2 c : ℕ) : ℕ := if c == 0 then c0 else if c == 1 then c1 else if c == 2 then c2 else c
      let e (c0 c1 c2 x0 x1 x2 y0 y1 y2 : ℕ) : ℕ :=
        eval1 3 (mp c0 c1 c2 x0) (mp c0 c1 c2 x1) (mp c0 c1 c2 x2)
                (mp c0 c1 c2 y0) (mp c0 c1 c2 y1) (mp c0 c1 c2 y2)
      listMin [
        e 0 1 2 a0 a1 a2 b0 b1 b2, e 1 0 2 a0 a2 a1 b0 b2 b1,
        e 0 2 1 a1 a0 a2 b1 b0 b2, e 2 0 1 a2 a0 a1 b2 b0 b1,
        e 1 2 0 a1 a2 a0 b1 b2 b0, e 2 1 0 a2 a1 a0 b2 b1 b0,
        e 0 1 2 b0 b1 b2 a0 a1 a2, e 1 0 2 b0 b2 b1 a0 a2 a1,
        e 0 2 1 b1 b0 b2 a1 a0 a2, e 2 0 1 b2 b0 b1 a2 a0 a1,
        e 1 2 0 b1 b2 b0 a1 a2 a0, e 2 1 0 b2 b1 b0 a2 a1 a0
      ]

def canonV3Code {m : ℕ} (b : Fin 3) (p : V3Flag m × V3Flag m) : ℕ :=
  canonV3CodeN b m p.1.1.val p.1.2.1.val p.1.2.2.val p.2.1.val p.2.2.1.val p.2.2.2.val

private def s3Perms : List (Equiv.Perm (Fin 3)) :=
  [1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
   Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2]

private lemma mem_s3Perms (vp : Equiv.Perm (Fin 3)) : vp ∈ s3Perms := by
  have hnd : s3Perms.Nodup := by decide
  have hcard : s3Perms.toFinset.card = Fintype.card (Equiv.Perm (Fin 3)) := by
    rw [List.toFinset_card_of_nodup hnd]; decide
  have huniv := Finset.eq_univ_of_card s3Perms.toFinset hcard
  exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ vp)

private def s2Perms : List (Equiv.Perm (Fin 2)) := [1, Equiv.swap 0 1]

private lemma mem_s2Perms (s : Equiv.Perm (Fin 2)) : s ∈ s2Perms := by
  have hs : s 0 = 0 ∨ s 0 = 1 := fin2_eq (s 0)
  have h1 : s 0 = 0 → s = 1 := fun h => by
    ext i; fin_cases i
    · simp [h]
    · have hne : s 1 ≠ s 0 := s.injective.ne (by decide)
      rw [h] at hne
      simp [(fin2_eq (s 1)).resolve_left hne]
  have h2 : s 0 = 1 → s = Equiv.swap 0 1 := fun h => by
    ext i; fin_cases i
    · simp [h]
    · have hne : s 1 ≠ s 0 := s.injective.ne (by decide)
      rw [h] at hne
      simp [(fin2_eq (s 1)).resolve_right hne]
  rcases hs with h | h
  · simp [s2Perms, h1 h]
  · simp [s2Perms, h2 h]

private def v3CandList {m : ℕ} (hm3 : 3 ≤ m) (useCM : Bool) (ku : ℕ)
    (vps : List (Equiv.Perm (Fin 3))) (p : V3Flag m × V3Flag m) : List ℕ :=
  (s2Perms.flatMap fun s => vps.map fun vp =>
    let q := v3Smul hm3 useCM s vp 1 p
    packBaseList m (rgsFrom ku [q.1.1.val, q.1.2.1.val, q.1.2.2.val, q.2.1.val, q.2.2.1.val, q.2.2.2.val]))

private lemma extend3_val {m : ℕ} (hm3 : 3 ≤ m) (ρ : Equiv.Perm (Fin 3)) (c : Fin m) :
    (extend3 hm3 ρ c).val =
      if c.val == 0 then (ρ 0).val
      else if c.val == 1 then (ρ 1).val
      else if c.val == 2 then (ρ 2).val
      else c.val := by
  by_cases h0 : c.val = 0
  · simp [extend3, h0, show Fin.mk 0 (by omega : 0 < 3) = 0 from rfl]
  · by_cases h1 : c.val = 1
    · simp [extend3, h1, show Fin.mk 1 (by omega : 1 < 3) = 1 from rfl]
    · by_cases h2 : c.val = 2
      · simp [extend3, h2, show Fin.mk 2 (by omega : 2 < 3) = 2 from rfl]
      · have hlt : ¬ c.val < 3 := by omega
        simp [extend3, h0, h1, h2, hlt]

private lemma canonV3Code_eq_candList {m : ℕ} (hm3 : 3 ≤ m) (b : Fin 3) (p : V3Flag m × V3Flag m) :
    canonV3Code b p = match b with
      | 0 => listMin (v3CandList hm3 false 1 s3Perms p)
      | 1 => listMin (v3CandList hm3 false 2 (s2Perms.map perm3Of2) p)
      | 2 => listMin (v3CandList hm3 true 3 s3Perms p) := by
  rcases p with ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩
  have hsw : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := by decide
  have h12 : ∀ i : Fin 3, (Equiv.swap (1 : Fin 3) 2)⁻¹ i = match i with | 0 => 0 | 1 => 2 | 2 => 1 := by decide
  have h01 : ∀ i : Fin 3, (Equiv.swap (0 : Fin 3) 1)⁻¹ i = match i with | 0 => 1 | 1 => 0 | 2 => 2 := by decide
  have h012 : ∀ i : Fin 3, ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 3)) i = match i with | 0 => 2 | 1 => 0 | 2 => 1 := by decide
  have h120 : ∀ i : Fin 3, ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)⁻¹ : Equiv.Perm (Fin 3)) i = match i with | 0 => 1 | 1 => 2 | 2 => 0 := by decide
  have h02 : ∀ i : Fin 3, (Equiv.swap (0 : Fin 3) 2)⁻¹ i = match i with | 0 => 2 | 1 => 1 | 2 => 0 := by decide
  fin_cases b
  · dsimp only [canonV3Code, canonV3CodeN, v3CandList, s2Perms, s3Perms, v3Smul, mapColor3, permCoords3]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, ↓reduceIte, Equiv.Perm.one_apply, hsw,
      inv_one, h12, h01, h012, h120, h02]
    rfl
  · dsimp only [canonV3Code, canonV3CodeN, v3CandList, s2Perms, perm3Of2, v3Smul, mapColor3, permCoords3]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, ↓reduceIte, Equiv.Perm.one_apply, hsw]
    rfl
  · have hc0 : edgePerm3 (1 : Equiv.Perm (Fin 3)) 0 = 0 ∧ edgePerm3 (1 : Equiv.Perm (Fin 3)) 1 = 1 ∧ edgePerm3 (1 : Equiv.Perm (Fin 3)) 2 = 2 := by decide
    have hc1 : edgePerm3 (Equiv.swap 1 2) 0 = 1 ∧ edgePerm3 (Equiv.swap 1 2) 1 = 0 ∧ edgePerm3 (Equiv.swap 1 2) 2 = 2 := by decide
    have hc2 : edgePerm3 (Equiv.swap 0 1) 0 = 0 ∧ edgePerm3 (Equiv.swap 0 1) 1 = 2 ∧ edgePerm3 (Equiv.swap 0 1) 2 = 1 := by decide
    have hc3 : edgePerm3 (Equiv.swap 0 1 * Equiv.swap 1 2) 0 = 2 ∧ edgePerm3 (Equiv.swap 0 1 * Equiv.swap 1 2) 1 = 0 ∧ edgePerm3 (Equiv.swap 0 1 * Equiv.swap 1 2) 2 = 1 := by decide
    have hc4 : edgePerm3 (Equiv.swap 1 2 * Equiv.swap 0 1) 0 = 1 ∧ edgePerm3 (Equiv.swap 1 2 * Equiv.swap 0 1) 1 = 2 ∧ edgePerm3 (Equiv.swap 1 2 * Equiv.swap 0 1) 2 = 0 := by decide
    have hc5 : edgePerm3 (Equiv.swap 0 2) 0 = 2 ∧ edgePerm3 (Equiv.swap 0 2) 1 = 1 ∧ edgePerm3 (Equiv.swap 0 2) 2 = 0 := by decide
    have hcm : ∀ (ρ : Equiv.Perm (Fin 3)) (c0 c1 c2 : ℕ),
        (ρ 0).val = c0 → (ρ 1).val = c1 → (ρ 2).val = c2 →
        ∀ (x : Fin m), (extend3 hm3 ρ x).val = if x.val == 0 then c0 else if x.val == 1 then c1 else if x.val == 2 then c2 else x.val := by
      intro ρ c0 c1 c2 h0 h1 h2 x
      rw [extend3_val, h0, h1, h2]
    have hm0 := hcm (edgePerm3 1) 0 1 2 (by simp [hc0]) (by simp [hc0]) (by simp [hc0])
    have hm1 := hcm (edgePerm3 (Equiv.swap 1 2)) 1 0 2 (by simp [hc1]) (by simp [hc1]) (by simp [hc1])
    have hm2 := hcm (edgePerm3 (Equiv.swap 0 1)) 0 2 1 (by simp [hc2]) (by simp [hc2]) (by simp [hc2])
    have hm3' := hcm (edgePerm3 (Equiv.swap 0 1 * Equiv.swap 1 2)) 2 0 1 (by simp [hc3]) (by simp [hc3]) (by simp [hc3])
    have hm4 := hcm (edgePerm3 (Equiv.swap 1 2 * Equiv.swap 0 1)) 1 2 0 (by simp [hc4]) (by simp [hc4]) (by simp [hc4])
    have hm5 := hcm (edgePerm3 (Equiv.swap 0 2)) 2 1 0 (by simp [hc5]) (by simp [hc5]) (by simp [hc5])
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    dsimp only [canonV3Code, canonV3CodeN, v3CandList, s2Perms, s3Perms, v3Smul, mapColor3, permCoords3]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, ↓reduceIte, one_mul, Equiv.Perm.one_apply, hsw, h10,
      inv_one, h12, h01, h012, h120, h02,
      hm0, hm1, hm2, hm3', hm4, hm5]

/-! #### Section 3c: `canonV3Code` Invariance and Transitivity (`mono`, `bi`, `rain`) -/

private def v3CoordList {m : ℕ} (p : V3Flag m × V3Flag m) : List ℕ :=
  [p.1.1.val, p.1.2.1.val, p.1.2.2.val, p.2.1.val, p.2.2.1.val, p.2.2.2.val]

private lemma v3CoordList_length {m : ℕ} (p : V3Flag m × V3Flag m) :
    (v3CoordList p).length = 6 := rfl

private lemma v3CoordList_lt {m : ℕ} (p : V3Flag m × V3Flag m) :
    ∀ a ∈ v3CoordList p, a < m := by
  intro a ha
  simp only [v3CoordList, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Fin.isLt _

private lemma rgsFrom_map_permFix {m ku : ℕ} (τ : PermFix m ku) (xs : List ℕ) :
    rgsFrom ku (xs.map (permFun τ.1)) = rgsFrom ku xs := by
  have hf : Function.Injective (permFun τ.1) := by
    intro x y h
    by_cases hx : x < m <;> by_cases hy : y < m
    · simp only [permFun, hx, hy, ↓reduceDIte] at h
      exact congrArg Fin.val (τ.1.injective (Fin.ext h))
    · simp only [permFun, hx, hy, ↓reduceDIte] at h
      have := (τ.1 ⟨x, hx⟩).isLt; omega
    · simp only [permFun, hx, hy, ↓reduceDIte] at h
      have := (τ.1 ⟨y, hy⟩).isLt; omega
    · simp only [permFun, hx, hy, ↓reduceDIte] at h; exact h
  have hfix : ∀ c < ku, permFun τ.1 c = c := by
    intro c hc
    by_cases hcm : c < m
    · simp only [permFun, hcm, ↓reduceDIte]
      exact congrArg Fin.val (τ.2 ⟨c, hcm⟩ hc)
    · simp [permFun, hcm]
  exact rgsFrom_map_inj hf hfix xs

private lemma v3Smul_permFix_coords {m ku : ℕ} (hm3 : 3 ≤ m) (useCM : Bool)
    (hcm : useCM = true → ku = 3) (s : Equiv.Perm (Fin 2)) (vp : Equiv.Perm (Fin 3))
    (τ : PermFix m ku) (p : V3Flag m × V3Flag m) :
    rgsFrom ku (v3CoordList (v3Smul hm3 useCM s vp τ.1 p)) =
    rgsFrom ku (v3CoordList (v3Smul hm3 useCM s vp 1 p)) := by
  let q := v3Smul hm3 useCM s vp 1 p
  have hq : v3Smul hm3 useCM s vp τ.1 p = (mapColor3 τ.1 q.1, mapColor3 τ.1 q.2) := by
    have hmul := v3Smul_mul hm3 useCM ku hcm 1 s 1 vp τ 1 p
    change v3Smul hm3 useCM (1 * s) (1 * vp) (τ.1 * 1) p = _ at hmul
    simp only [one_mul, mul_one] at hmul
    rw [hmul]
    dsimp only [q, v3Smul]
    cases useCM <;> simp [permCoords3_one, mapColor3_one, edgePerm3_one, extend3_one]
  have hmap : v3CoordList (mapColor3 τ.1 q.1, mapColor3 τ.1 q.2) =
      (v3CoordList q).map (permFun τ.1) := by
    rcases q with ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩
    simp [v3CoordList, mapColor3, permFun]
  rw [hq, hmap]
  exact rgsFrom_map_permFix τ (v3CoordList q)

private lemma mem_perm3Of2_iff (vp : Equiv.Perm (Fin 3)) :
    vp ∈ s2Perms.map perm3Of2 ↔ vp 2 = 2 := by
  constructor
  · intro h
    simp only [s2Perms, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · intro h2
    have h01 : vp 0 = 0 ∨ vp 0 = 1 := by
      have : vp 0 ≠ vp 2 := vp.injective.ne (by decide)
      rw [h2] at this
      rcases fin3_eq (vp 0) with h|h|h
      · left; exact h
      · right; exact h
      · exact False.elim (this h)
    have h1_0 : vp 0 = 0 → vp = perm3Of2 1 := fun h0 => by
      have hne0 : vp 1 ≠ vp 0 := vp.injective.ne (by decide)
      have hne2 : vp 1 ≠ vp 2 := vp.injective.ne (by decide)
      rw [h0] at hne0; rw [h2] at hne2
      have h1 : vp 1 = 1 := by
        rcases fin3_eq (vp 1) with h|h|h <;> [exact False.elim (hne0 h); exact h; exact False.elim (hne2 h)]
      ext i; fin_cases i <;> simp [perm3Of2, h0, h1, h2]
    have h1_1 : vp 0 = 1 → vp = perm3Of2 (Equiv.swap 0 1) := fun h0 => by
      have hne0 : vp 1 ≠ vp 0 := vp.injective.ne (by decide)
      have hne2 : vp 1 ≠ vp 2 := vp.injective.ne (by decide)
      rw [h0] at hne0; rw [h2] at hne2
      have h1 : vp 1 = 0 := by
        rcases fin3_eq (vp 1) with h|h|h <;> [exact h; exact False.elim (hne0 h); exact False.elim (hne2 h)]
      ext i; fin_cases i <;> (simp [perm3Of2, h0, h1, h2]; try decide)
    simp only [s2Perms, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases h01 with h | h
    · left; exact h1_0 h
    · right; exact h1_1 h

private lemma v3CandList_ne_nil {m : ℕ} (hm3 : 3 ≤ m) (useCM : Bool) (ku : ℕ)
    (vps : List (Equiv.Perm (Fin 3))) (hv1 : (1 : Equiv.Perm (Fin 3)) ∈ vps)
    (p : V3Flag m × V3Flag m) :
    v3CandList hm3 useCM ku vps p ≠ [] := by
  intro h
  have hmem : packBaseList m (rgsFrom ku (v3CoordList (v3Smul hm3 useCM 1 1 1 p))) ∈
      v3CandList hm3 useCM ku vps p := by
    unfold v3CandList
    exact List.mem_flatMap.mpr ⟨1, mem_s2Perms 1, List.mem_map.mpr ⟨1, hv1, rfl⟩⟩
  rw [h] at hmem
  exact List.not_mem_nil hmem

private lemma v3CandList_smul_gen {m ku : ℕ} (hm3 : 3 ≤ m) (useCM : Bool)
    (hcm : useCM = true → ku = 3)
    (vps : List (Equiv.Perm (Fin 3))) (P : Equiv.Perm (Fin 3) → Prop)
    (hmem : ∀ vp, vp ∈ vps ↔ P vp)
    (hmulP : ∀ x y, P x → P y → P (x * y)) (hinvP : ∀ x, P x → P x⁻¹)
    (s0 : Equiv.Perm (Fin 2)) (vp0 : Equiv.Perm (Fin 3)) (hvp0 : P vp0)
    (τ0 : PermFix m ku) (p : V3Flag m × V3Flag m) :
    listMin (v3CandList hm3 useCM ku vps (v3Smul hm3 useCM s0 vp0 τ0.1 p)) =
    listMin (v3CandList hm3 useCM ku vps p) := by
  have h1 : P 1 := by
    have := hinvP vp0 hvp0
    simpa using hmulP vp0 vp0⁻¹ hvp0 this
  have hne1 := v3CandList_ne_nil hm3 useCM ku vps ((hmem 1).mpr h1)
    (v3Smul hm3 useCM s0 vp0 τ0.1 p)
  have hne2 := v3CandList_ne_nil hm3 useCM ku vps ((hmem 1).mpr h1) p
  apply listMin_eq_of_mem_iff hne1 hne2
  intro c
  unfold v3CandList
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨s, _, vp, hvp, rfl⟩
    refine ⟨s * s0, mem_s2Perms _, vp * vp0, (hmem _).mpr (hmulP vp vp0 ((hmem _).mp hvp) hvp0), ?_⟩
    change packBaseList m (rgsFrom ku (v3CoordList (v3Smul hm3 useCM (s * s0) (vp * vp0) 1 p))) =
      packBaseList m (rgsFrom ku (v3CoordList (v3Smul hm3 useCM s vp 1 (v3Smul hm3 useCM s0 vp0 τ0.1 p))))
    have hsm := v3Smul_mul hm3 useCM ku hcm s s0 vp vp0 1 τ0 p
    simp only [OneMemClass.coe_one, one_mul] at hsm
    rw [← hsm, v3Smul_permFix_coords hm3 useCM hcm]
  · rintro ⟨s, _, vp, hvp, rfl⟩
    refine ⟨s * s0⁻¹, mem_s2Perms _, vp * vp0⁻¹,
      (hmem _).mpr (hmulP vp vp0⁻¹ ((hmem _).mp hvp) (hinvP vp0 hvp0)), ?_⟩
    change packBaseList m (rgsFrom ku (v3CoordList (v3Smul hm3 useCM (s * s0⁻¹) (vp * vp0⁻¹) 1
      (v3Smul hm3 useCM s0 vp0 τ0.1 p)))) =
      packBaseList m (rgsFrom ku (v3CoordList (v3Smul hm3 useCM s vp 1 p)))
    have hsm := v3Smul_mul hm3 useCM ku hcm (s * s0⁻¹) s0 (vp * vp0⁻¹) vp0 1 τ0 p
    simp only [OneMemClass.coe_one, inv_mul_cancel_right, one_mul] at hsm
    rw [← hsm, v3Smul_permFix_coords hm3 useCM hcm]

private lemma v3CandList_trans_gen {m ku : ℕ} (hm3 : 3 ≤ m) (hku : ku ≤ m) (useCM : Bool)
    (hcm : useCM = true → ku = 3)
    (vps : List (Equiv.Perm (Fin 3))) (P : Equiv.Perm (Fin 3) → Prop)
    (hmem : ∀ vp, vp ∈ vps ↔ P vp)
    (hmulP : ∀ x y, P x → P y → P (x * y)) (hinvP : ∀ x, P x → P x⁻¹)
    (h1 : P 1)
    (p q : V3Flag m × V3Flag m)
    (heq : listMin (v3CandList hm3 useCM ku vps p) = listMin (v3CandList hm3 useCM ku vps q)) :
    ∃ (s : Equiv.Perm (Fin 2)) (vp : Equiv.Perm (Fin 3)) (τ : PermFix m ku),
      P vp ∧ v3Smul hm3 useCM s vp τ.1 p = q := by
  have hp_mem : listMin (v3CandList hm3 useCM ku vps p) ∈ v3CandList hm3 useCM ku vps p :=
    listMin_mem (v3CandList_ne_nil hm3 useCM ku vps ((hmem 1).mpr h1) p)
  have hq_mem : listMin (v3CandList hm3 useCM ku vps q) ∈ v3CandList hm3 useCM ku vps q :=
    listMin_mem (v3CandList_ne_nil hm3 useCM ku vps ((hmem 1).mpr h1) q)
  unfold v3CandList at hp_mem hq_mem
  simp only [List.mem_flatMap, List.mem_map] at hp_mem hq_mem
  rcases hp_mem with ⟨sp, _, vpp, hvpp, hp_eq⟩
  rcases hq_mem with ⟨sq, _, vpq, hvpq, hq_eq⟩
  let qp := v3Smul hm3 useCM sp vpp 1 p
  let qq := v3Smul hm3 useCM sq vpq 1 q
  have hcode : packBaseList m (rgsFrom ku (v3CoordList qp)) =
      packBaseList m (rgsFrom ku (v3CoordList qq)) :=
    hp_eq.trans (heq.trans hq_eq.symm)
  have hrgs : rgsFrom ku (v3CoordList qp) = rgsFrom ku (v3CoordList qq) := by
    apply packBaseList_6_inj (rgsFrom_length ku _) (rgsFrom_length ku _)
    · exact rgsFrom_lt hku _ (v3CoordList_lt qp)
    · exact rgsFrom_lt hku _ (v3CoordList_lt qq)
    · exact hcode
  rcases exists_perm_rgsFrom hku (v3CoordList qp) (v3CoordList_lt qp) with ⟨σp, hσp_fix, hσp_map⟩
  rcases exists_perm_rgsFrom hku (v3CoordList qq) (v3CoordList_lt qq) with ⟨σq, hσq_fix, hσq_map⟩
  rw [← hσp_map, ← hσq_map] at hrgs
  dsimp only [v3CoordList] at hrgs
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, permFun, Fin.isLt, ↓reduceDIte,
    Fin.eta] at hrgs
  rcases hrgs with ⟨h0, h1', h2, h3, h4, h5⟩
  let τ : PermFix m ku := ⟨σq⁻¹ * σp, fun c hc => by
    rw [Equiv.Perm.mul_apply, hσp_fix c hc, Equiv.Perm.inv_eq_iff_eq]
    exact (hσq_fix c hc).symm⟩
  have hτ_qp : v3Smul hm3 useCM 1 1 τ.1 qp = qq := by
    have hsm1 : v3Smul hm3 useCM 1 1 τ.1 qp = (mapColor3 τ.1 qp.1, mapColor3 τ.1 qp.2) := by
      dsimp only [v3Smul]
      cases useCM <;> simp [permCoords3_one, edgePerm3_one, extend3_one]
    rw [hsm1]
    have ha0 : τ.1 qp.1.1 = qq.1.1 := by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]; exact Fin.ext h0
    have ha1 : τ.1 qp.1.2.1 = qq.1.2.1 := by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]; exact Fin.ext h1'
    have ha2 : τ.1 qp.1.2.2 = qq.1.2.2 := by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]; exact Fin.ext h2
    have hb0 : τ.1 qp.2.1 = qq.2.1 := by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]; exact Fin.ext h3
    have hb1 : τ.1 qp.2.2.1 = qq.2.2.1 := by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]; exact Fin.ext h4
    have hb2 : τ.1 qp.2.2.2 = qq.2.2.2 := by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]; exact Fin.ext h5
    rcases qp with ⟨⟨pa0, pa1, pa2⟩, ⟨pb0, pb1, pb2⟩⟩
    rcases qq with ⟨⟨qa0, qa1, qa2⟩, ⟨qb0, qb1, qb2⟩⟩
    simp only [mapColor3] at ha0 ha1 ha2 hb0 hb1 hb2 ⊢
    rw [ha0, ha1, ha2, hb0, hb1, hb2]
  refine ⟨sq⁻¹ * sp, vpq⁻¹ * vpp, τ, hmulP _ _ (hinvP _ ((hmem _).mp hvpq)) ((hmem _).mp hvpp), ?_⟩
  have hstep1 : v3Smul hm3 useCM (sq⁻¹ * sp) (vpq⁻¹ * vpp) τ.1 p =
      v3Smul hm3 useCM sq⁻¹ vpq⁻¹ 1 (v3Smul hm3 useCM 1 1 τ.1 qp) := by
    have hA : v3Smul hm3 useCM sp vpp τ.1 p = v3Smul hm3 useCM 1 1 τ.1 qp := by
      simpa only [OneMemClass.coe_one, one_mul, mul_one] using
        v3Smul_mul hm3 useCM ku hcm 1 sp 1 vpp τ 1 p
    have hB : v3Smul hm3 useCM (sq⁻¹ * sp) (vpq⁻¹ * vpp) τ.1 p =
        v3Smul hm3 useCM sq⁻¹ vpq⁻¹ 1 (v3Smul hm3 useCM sp vpp τ.1 p) := by
      simpa only [OneMemClass.coe_one, one_mul] using
        v3Smul_mul hm3 useCM ku hcm sq⁻¹ sp vpq⁻¹ vpp 1 τ p
    rw [hB, hA]
  rw [hstep1, hτ_qp]
  have hC := v3Smul_mul hm3 useCM ku hcm sq⁻¹ sq vpq⁻¹ vpq (1 : PermFix m ku) (1 : PermFix m ku) q
  change v3Smul hm3 useCM (sq⁻¹ * sq) (vpq⁻¹ * vpq) ((1 : PermFix m ku).1 * (1 : PermFix m ku).1) q = _ at hC
  simp only [OneMemClass.coe_one, inv_mul_cancel, one_mul] at hC
  exact (hC.symm.trans (v3Smul_one hm3 useCM q))

lemma canonMono_smul {m : ℕ} (hm3 : 3 ≤ m) (g : GMono m) (p : V3Flag m × V3Flag m) :
    canonV3Code 0 (v3Smul hm3 false g.1 g.2.1 g.2.2.1 p) = canonV3Code 0 p := by
  rw [canonV3Code_eq_candList hm3 0 (v3Smul hm3 false g.1 g.2.1 g.2.2.1 p), canonV3Code_eq_candList hm3 0 p]
  exact v3CandList_smul_gen hm3 false (fun h => by cases h) s3Perms (fun _ => True)
    (fun vp => ⟨fun _ => trivial, fun _ => mem_s3Perms vp⟩)
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) g.1 g.2.1 trivial g.2.2 p

lemma canonMono_trans {m : ℕ} (hm3 : 3 ≤ m) (p q : V3Flag m × V3Flag m)
    (heq : canonV3Code 0 p = canonV3Code 0 q) :
    ∃ g : GMono m, v3Smul hm3 false g.1 g.2.1 g.2.2.1 p = q := by
  rw [canonV3Code_eq_candList hm3 0 p, canonV3Code_eq_candList hm3 0 q] at heq
  rcases v3CandList_trans_gen hm3 (by omega) false (fun h => by cases h) s3Perms (fun _ => True)
    (fun vp => ⟨fun _ => trivial, fun _ => mem_s3Perms vp⟩)
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) trivial p q heq with ⟨s, vp, τ, _, h⟩
  exact ⟨(s, vp, τ), h⟩

lemma canonBi_smul {m : ℕ} (hm3 : 3 ≤ m) (g : GBi m) (p : V3Flag m × V3Flag m) :
    canonV3Code 1 (v3Smul hm3 false g.1 (perm3Of2 g.2.1) g.2.2.1 p) = canonV3Code 1 p := by
  rw [canonV3Code_eq_candList hm3 1 (v3Smul hm3 false g.1 (perm3Of2 g.2.1) g.2.2.1 p), canonV3Code_eq_candList hm3 1 p]
  exact v3CandList_smul_gen hm3 false (fun h => by cases h) (s2Perms.map perm3Of2) (fun vp => vp 2 = 2)
    mem_perm3Of2_iff (fun x y hx hy => by simp [Equiv.Perm.mul_apply, hx, hy])
    (fun x hx => by rw [Equiv.Perm.inv_eq_iff_eq]; exact hx.symm)
    g.1 (perm3Of2 g.2.1) ((mem_perm3Of2_iff _).mp (List.mem_map.mpr ⟨g.2.1, mem_s2Perms _, rfl⟩)) g.2.2 p

lemma canonBi_trans {m : ℕ} (hm3 : 3 ≤ m) (p q : V3Flag m × V3Flag m)
    (heq : canonV3Code 1 p = canonV3Code 1 q) :
    ∃ g : GBi m, v3Smul hm3 false g.1 (perm3Of2 g.2.1) g.2.2.1 p = q := by
  rw [canonV3Code_eq_candList hm3 1 p, canonV3Code_eq_candList hm3 1 q] at heq
  rcases v3CandList_trans_gen hm3 (by omega) false (fun h => by cases h) (s2Perms.map perm3Of2)
    (fun vp => vp 2 = 2) mem_perm3Of2_iff
    (fun x y hx hy => by simp [Equiv.Perm.mul_apply, hx, hy])
    (fun x hx => by rw [Equiv.Perm.inv_eq_iff_eq]; exact hx.symm) rfl p q heq
    with ⟨s, vp, τ, hvp, h⟩
  have hmem := (mem_perm3Of2_iff vp).mpr hvp
  rcases List.mem_map.mp hmem with ⟨v2, _, rfl⟩
  exact ⟨(s, v2, τ), h⟩

lemma canonRain_smul {m : ℕ} (hm3 : 3 ≤ m) (g : GRain m) (p : V3Flag m × V3Flag m) :
    canonV3Code 2 (v3Smul hm3 true g.1 g.2.1 g.2.2.1 p) = canonV3Code 2 p := by
  rw [canonV3Code_eq_candList hm3 2 (v3Smul hm3 true g.1 g.2.1 g.2.2.1 p), canonV3Code_eq_candList hm3 2 p]
  exact v3CandList_smul_gen hm3 true (fun _ => rfl) s3Perms (fun _ => True)
    (fun vp => ⟨fun _ => trivial, fun _ => mem_s3Perms vp⟩)
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) g.1 g.2.1 trivial g.2.2 p

lemma canonRain_trans {m : ℕ} (hm3 : 3 ≤ m) (p q : V3Flag m × V3Flag m)
    (heq : canonV3Code 2 p = canonV3Code 2 q) :
    ∃ g : GRain m, v3Smul hm3 true g.1 g.2.1 g.2.2.1 p = q := by
  rw [canonV3Code_eq_candList hm3 2 p, canonV3Code_eq_candList hm3 2 q] at heq
  rcases v3CandList_trans_gen hm3 hm3 true (fun _ => rfl) s3Perms (fun _ => True)
    (fun vp => ⟨fun _ => trivial, fun _ => mem_s3Perms vp⟩)
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) trivial p q heq with ⟨s, vp, τ, _, h⟩
  exact ⟨(s, vp, τ), h⟩

/-! ### Section 4: Flag Enumeration, Binary Search, and Sharded `q_int` Soundness -/

instance {m : ℕ} [NeZero m] : Inhabited (V1Flag m) :=
  ⟨⟨(0, 0, 0), le_refl _⟩⟩

instance {m : ℕ} [NeZero m] : Inhabited (V3Flag m) :=
  ⟨(0, 0, 0)⟩

private lemma nodup_flatMap_of {α β : Type*} (l : List α) (f : α → List β)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a1 ∈ l, ∀ a2 ∈ l, a1 ≠ a2 → ∀ x, x ∈ f a1 → x ∉ f a2) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rcases List.nodup_cons.mp hl with ⟨hat, ht⟩
      simp only [List.flatMap_cons, List.nodup_append]
      refine ⟨hf a List.mem_cons_self, ih ht (fun b hb => hf b (List.mem_cons_of_mem _ hb))
        (fun a1 h1 a2 h2 hne => hdisj a1 (List.mem_cons_of_mem _ h1) a2 (List.mem_cons_of_mem _ h2) hne), ?_⟩
      intro x hx1 y hy hxy
      subst hxy
      rw [List.mem_flatMap] at hy
      rcases hy with ⟨b, hb, hxb⟩
      have hab : a ≠ b := fun h => hat (h ▸ hb)
      exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hab x hx1 hxb

def v1FlagsList (m : ℕ) : List (V1Flag m) :=
  (List.finRange m).flatMap fun a =>
    (List.finRange m).flatMap fun b =>
      if h : a ≤ b then (List.finRange m).map fun c => ⟨(a, b, c), h⟩ else []

def v1FlagsArr (m : ℕ) : Array (V1Flag m) := (v1FlagsList m).toArray

lemma mem_v1FlagsList {m : ℕ} (f : V1Flag m) : f ∈ v1FlagsList m := by
  rcases f with ⟨⟨a, b, c⟩, h⟩
  simp only [v1FlagsList, List.mem_flatMap, List.mem_finRange, true_and]
  exact ⟨a, b, by simp [h]⟩

lemma v1FlagsList_nodup (m : ℕ) : (v1FlagsList m).Nodup := by
  unfold v1FlagsList
  refine nodup_flatMap_of _ _ (List.nodup_finRange m) (fun a _ => ?_) (fun a1 _ a2 _ hne x h1 h2 => ?_)
  · refine nodup_flatMap_of _ _ (List.nodup_finRange m) (fun b _ => ?_) (fun b1 _ b2 _ hne x h1 h2 => ?_)
    · split_ifs with h
      · exact List.Nodup.map (fun _ _ heq => congrArg (fun x : V1Flag m => x.1.2.2) heq) (List.nodup_finRange m)
      · exact List.nodup_nil
    · split_ifs at h1 with hb1 <;> [simp only [List.mem_map, List.mem_finRange, true_and] at h1; simp at h1]
      split_ifs at h2 with hb2 <;> [simp only [List.mem_map, List.mem_finRange, true_and] at h2; simp at h2]
      rcases h1 with ⟨c1, rfl⟩; rcases h2 with ⟨c2, hc2⟩
      exact hne (congrArg (fun y : V1Flag m => y.1.2.1) hc2).symm
  · simp only [List.mem_flatMap, List.mem_finRange, true_and] at h1 h2
    rcases h1 with ⟨b1, hb1⟩; rcases h2 with ⟨b2, hb2⟩
    split_ifs at hb1 with h1' <;> [simp only [List.mem_map, List.mem_finRange, true_and] at hb1; simp at hb1]
    split_ifs at hb2 with h2' <;> [simp only [List.mem_map, List.mem_finRange, true_and] at hb2; simp at hb2]
    rcases hb1 with ⟨c1, rfl⟩; rcases hb2 with ⟨c2, hc2⟩
    exact hne (congrArg (fun y : V1Flag m => y.1.1) hc2).symm

def v3FlagsList (m : ℕ) : List (V3Flag m) :=
  (List.finRange m).flatMap fun a =>
    (List.finRange m).flatMap fun b =>
      (List.finRange m).map fun c => (a, b, c)

def v3FlagsArr (m : ℕ) : Array (V3Flag m) := (v3FlagsList m).toArray

lemma mem_v3FlagsList {m : ℕ} (f : V3Flag m) : f ∈ v3FlagsList m := by
  rcases f with ⟨a, b, c⟩
  simp [v3FlagsList]

lemma v3FlagsList_nodup (m : ℕ) : (v3FlagsList m).Nodup := by
  unfold v3FlagsList
  refine nodup_flatMap_of _ _ (List.nodup_finRange m) (fun a _ => ?_) (fun a1 _ a2 _ hne x h1 h2 => ?_)
  · refine nodup_flatMap_of _ _ (List.nodup_finRange m) (fun b _ => ?_) (fun b1 _ b2 _ hne x h1 h2 => ?_)
    · exact List.Nodup.map (fun _ _ heq => by cases heq; rfl) (List.nodup_finRange m)
    · simp only [List.mem_map, List.mem_finRange, true_and] at h1 h2
      rcases h1 with ⟨c1, rfl⟩; rcases h2 with ⟨c2, hc2⟩
      exact hne (congrArg (fun y : V3Flag m => y.2.1) hc2).symm
  · simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and] at h1 h2
    rcases h1 with ⟨b1, c1, rfl⟩; rcases h2 with ⟨b2, c2, hc2⟩
    exact hne (congrArg (fun y : V3Flag m => y.1) hc2).symm

/-- Binary search returning `some idx` with `codes[idx]! = x`. -/
def bsearchFuel (codes : Array ℕ) (x : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi) / 2
        let v := codes[mid]!
        if x < v then bsearchFuel codes x fuel lo mid
        else if v < x then bsearchFuel codes x fuel (mid + 1) hi
        else some mid
      else none

def bsearchIdx (codes : Array ℕ) (x : ℕ) : Option ℕ :=
  bsearchFuel codes x codes.size 0 codes.size

lemma bsearchFuel_some_eq {codes : Array ℕ} {x fuel lo hi idx : ℕ}
    (hhi : hi ≤ codes.size) (h : bsearchFuel codes x fuel lo hi = some idx) :
    idx < codes.size ∧ codes[idx]! = x := by
  induction fuel generalizing lo hi with
  | zero => cases h
  | succ k ih =>
      unfold bsearchFuel at h
      dsimp only at h
      split_ifs at h
      · have hmid : (lo + hi) / 2 ≤ codes.size := by omega
        exact ih hmid h
      · exact ih hhi h
      · injection h with hmid
        subst hmid
        refine ⟨by omega, by omega⟩

lemma bsearchIdx_some_eq {codes : Array ℕ} {x idx : ℕ} (h : bsearchIdx codes x = some idx) :
    idx < codes.size ∧ codes[idx]! = x :=
  bsearchFuel_some_eq (le_refl _) h

def checkSortedAux (codes : Array ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => (codes[i]! < codes[i + 1]!) && checkSortedAux codes i

def checkSorted (codes : Array ℕ) : Bool :=
  if codes.size ≤ 1 then true else checkSortedAux codes (codes.size - 1)

lemma checkSortedAux_lt {codes : Array ℕ} {n : ℕ} (h : checkSortedAux codes n = true) :
    ∀ i, i < n → codes[i]! < codes[i + 1]! := by
  induction n with
  | zero => intro _ hi; omega
  | succ k ih =>
      simp only [checkSortedAux, Bool.and_eq_true, decide_eq_true_eq] at h
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ih h.2 i hlt
      · exact h.1

lemma strictMono_of_checkSorted {codes : Array ℕ} (h : checkSorted codes = true) :
    ∀ i j, i < j → j < codes.size → codes[i]! < codes[j]! := by
  have hadj : ∀ k, k + 1 < codes.size → codes[k]! < codes[k + 1]! := by
    intro k hk
    unfold checkSorted at h
    split_ifs at h with hle
    · omega
    · exact checkSortedAux_lt h k (by omega)
  intro i j hij hj
  induction j with
  | zero => omega
  | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact lt_trans (ih hlt (by omega)) (hadj k hj)
      · exact hadj i hj

lemma inj_of_checkSorted {codes : Array ℕ} (h : checkSorted codes = true)
    {i j : ℕ} (hi : i < codes.size) (hj : j < codes.size)
    (heq : codes[i]! = codes[j]!) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (ne_of_lt (strictMono_of_checkSorted h i j hlt hj) heq)
  · rfl
  · exact False.elim (ne_of_lt (strictMono_of_checkSorted h j i hgt hi) heq.symm)

private lemma Ico_zero_eq_range (n : ℕ) : Finset.Ico 0 n = Finset.range n := by
  ext x; simp

private lemma Ico_succ_left {a b : ℕ} (h : a < b) :
    Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
  ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega

private lemma sum_Ico_split {α : Type*} [AddCommMonoid α] (f : ℕ → α)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ i ∈ Finset.Ico a b, f i) + (∑ i ∈ Finset.Ico b c, f i) = ∑ i ∈ Finset.Ico a c, f i := by
  have hu : Finset.Ico a b ∪ Finset.Ico b c = Finset.Ico a c := by
    ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hd : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Ico] at h1 h2; omega
  rw [← hu, Finset.sum_union hd]

def dotCut (ws : Array ℤ) (vs : Array (Array ℤ)) (i j : ℕ) : ℤ :=
  (List.range ws.size).foldl (fun (acc : ℤ) k => acc + ws[k]! * (vs[k]!)[i]! * (vs[k]!)[j]!) (0 : ℤ)

lemma dotCut_symm (ws : Array ℤ) (vs : Array (Array ℤ)) (i j : ℕ) :
    dotCut ws vs i j = dotCut ws vs j i := by
  unfold dotCut
  have hfn : (fun (acc : ℤ) (k : ℕ) => acc + ws[k]! * (vs[k]!)[i]! * (vs[k]!)[j]!) =
      (fun (acc : ℤ) (k : ℕ) => acc + ws[k]! * (vs[k]!)[j]! * (vs[k]!)[i]!) := by
    funext acc k; ring
  rw [hfn]

lemma dotCut_eq_sum (ws : Array ℤ) (vs : Array (Array ℤ)) (i j : ℕ) :
    dotCut ws vs i j = ∑ k ∈ Finset.range ws.size, ws[k]! * (vs[k]!)[i]! * (vs[k]!)[j]! := by
  unfold dotCut
  have hgen : ∀ (l : List ℕ) (init : ℤ), l.Nodup →
      l.foldl (fun (acc : ℤ) (k : ℕ) => acc + ws[k]! * (vs[k]!)[i]! * (vs[k]!)[j]!) init =
      init + ∑ k ∈ l.toFinset, ws[k]! * (vs[k]!)[i]! * (vs[k]!)[j]! := by
    intro l
    induction l with
    | nil => intro init _; simp
    | cons a t ih =>
        intro init hnd
        rcases List.nodup_cons.mp hnd with ⟨hna, hndt⟩
        rw [List.foldl_cons, ih (init + ws[a]! * (vs[a]!)[i]! * (vs[a]!)[j]!) hndt,
            List.toFinset_cons, Finset.sum_insert (by simp [hna])]
        ring
  rw [hgen (List.range ws.size) 0 List.nodup_range, zero_add, List.toFinset_range]

def shardLoopJ {α : Type} [Inhabited α] (codeFn : α → α → ℕ) (flags : Array α)
    (ws : Array ℤ) (vs : Array (Array ℤ)) (codes : Array ℕ) (i : ℕ) :
    ℕ → ℕ → Array ℕ → Array ℤ → Option (Array ℕ × Array ℤ)
  | 0, _, cnt, qsum => some (cnt, qsum)
  | fuel + 1, j, cnt, qsum =>
      if j < flags.size then
        match bsearchIdx codes (codeFn flags[i]! flags[j]!) with
        | none => none
        | some idx =>
            if hidx : idx < cnt.size ∧ idx < qsum.size then
              let mult : ℕ := if i = j then 1 else 2
              let dot : ℤ := dotCut ws vs i j
              let cnt' := cnt.set idx (cnt[idx]! + mult) hidx.1
              let qsum' := qsum.set idx (qsum[idx]! + (mult : ℤ) * dot) hidx.2
              shardLoopJ codeFn flags ws vs codes i fuel (j + 1) cnt' qsum'
            else none
      else some (cnt, qsum)

def shardLoopI {α : Type} [Inhabited α] (codeFn : α → α → ℕ) (flags : Array α)
    (ws : Array ℤ) (vs : Array (Array ℤ)) (codes : Array ℕ) :
    ℕ → ℕ → ℕ → Array ℕ → Array ℤ → Option (Array ℕ × Array ℤ)
  | 0, _, _, cnt, qsum => some (cnt, qsum)
  | fuel + 1, i, hi, cnt, qsum =>
      if i < hi then
        match shardLoopJ codeFn flags ws vs codes i (flags.size - i + 1) i cnt qsum with
        | none => none
        | some (cnt', qsum') => shardLoopI codeFn flags ws vs codes fuel (i + 1) hi cnt' qsum'
      else some (cnt, qsum)

def checkShardAcc {α : Type} [Inhabited α] (codeFn : α → α → ℕ) (flags : Array α)
    (ws : Array ℤ) (vs : Array (Array ℤ)) (codes : Array ℕ)
    (lo hi : ℕ) (expCnt : Array ℕ) (expQsum : Array ℤ) : Bool :=
  let nOrbs := codes.size
  match shardLoopI codeFn flags ws vs codes (hi - lo + 1) lo hi
      (Array.replicate nOrbs 0) (Array.replicate nOrbs 0) with
  | none => false
  | some (cnt, qsum) => cnt == expCnt && qsum == expQsum

private lemma shardLoopJ_spec {α : Type} [Inhabited α] (codeFn : α → α → ℕ) (flags : Array α)
    (ws : Array ℤ) (vs : Array (Array ℤ)) (codes : Array ℕ)
    (hsort : checkSorted codes = true) (i fuel j : ℕ)
    (hfuel : flags.size - j < fuel)
    (cnt : Array ℕ) (qsum : Array ℤ)
    (hsz1 : cnt.size = codes.size) (hsz2 : qsum.size = codes.size)
    (outCnt : Array ℕ) (outQsum : Array ℤ)
    (hrun : shardLoopJ codeFn flags ws vs codes i fuel j cnt qsum = some (outCnt, outQsum)) :
    outCnt.size = codes.size ∧ outQsum.size = codes.size ∧
    (∀ j', j ≤ j' → j' < flags.size → ∃ idx, bsearchIdx codes (codeFn flags[i]! flags[j']!) = some idx) ∧
    (∀ o, o < codes.size →
      outCnt[o]! = cnt[o]! + ∑ j' ∈ Finset.Ico j flags.size,
        (if codeFn flags[i]! flags[j']! = codes[o]! then (if i = j' then 1 else 2) else 0) ∧
      outQsum[o]! = qsum[o]! + ∑ j' ∈ Finset.Ico j flags.size,
        (if codeFn flags[i]! flags[j']! = codes[o]! then ((if i = j' then 1 else 2) : ℤ) * dotCut ws vs i j' else 0)) := by
  induction fuel generalizing j cnt qsum with
  | zero => omega
  | succ k ih =>
      unfold shardLoopJ at hrun
      by_cases hlt : j < flags.size
      · rw [if_pos hlt] at hrun
        cases hbs : bsearchIdx codes (codeFn flags[i]! flags[j]!) with
        | none => rw [hbs] at hrun; simp at hrun
        | some idx =>
            rw [hbs] at hrun
            dsimp only at hrun
            obtain ⟨hidx_lt, hidx_eq⟩ := bsearchIdx_some_eq hbs
            have hidx_both : idx < cnt.size ∧ idx < qsum.size := ⟨hsz1 ▸ hidx_lt, hsz2 ▸ hidx_lt⟩
            rw [dif_pos hidx_both] at hrun
            let mult : ℕ := if i = j then 1 else 2
            let dot : ℤ := dotCut ws vs i j
            let cnt' := cnt.set idx (cnt[idx]! + mult) hidx_both.1
            let qsum' := qsum.set idx (qsum[idx]! + (mult : ℤ) * dot) hidx_both.2
            have hsz1' : cnt'.size = codes.size := by simp [cnt', hsz1]
            have hsz2' : qsum'.size = codes.size := by simp [qsum', hsz2]
            obtain ⟨hs1, hs2, hmem, hspec⟩ := ih (j + 1) (by omega) cnt' qsum' hsz1' hsz2' hrun
            refine ⟨hs1, hs2, ?_, ?_⟩
            · intro j' hj'1 hj'2
              rcases Nat.eq_or_lt_of_le hj'1 with rfl | hj'lt
              · exact ⟨idx, hbs⟩
              · exact hmem j' hj'lt hj'2
            · intro o ho
              obtain ⟨hc_o, hq_o⟩ := hspec o ho
              have hidx_eq_o : idx = o ↔ codeFn flags[i]! flags[j]! = codes[o]! := by
                constructor
                · rintro rfl; exact hidx_eq.symm
                · intro hce; exact inj_of_checkSorted hsort hidx_lt ho (hidx_eq.trans hce)
              have hgetC : cnt'[o]! = cnt[o]! + (if codeFn flags[i]! flags[j]! = codes[o]! then mult else 0) := by
                dsimp only [cnt']
                have ho' : o < cnt.size := hsz1 ▸ ho
                rw [getElem!_pos (cnt.set idx (cnt[idx]! + mult) hidx_both.1) o (by simpa using ho'),
                    Array.getElem_set]
                by_cases hio : idx = o
                · subst hio; rw [if_pos rfl, if_pos (hidx_eq_o.mp rfl), getElem!_pos cnt idx hidx_both.1]
                · rw [if_neg hio, if_neg (fun hc => hio (hidx_eq_o.mpr hc)), Nat.add_zero, getElem!_pos cnt o ho']
              have hgetQ : qsum'[o]! = qsum[o]! + (if codeFn flags[i]! flags[j]! = codes[o]! then (mult : ℤ) * dot else 0) := by
                dsimp only [qsum']
                have ho' : o < qsum.size := hsz2 ▸ ho
                rw [getElem!_pos (qsum.set idx (qsum[idx]! + (mult : ℤ) * dot) hidx_both.2) o (by simpa using ho'),
                    Array.getElem_set]
                by_cases hio : idx = o
                · subst hio; rw [if_pos rfl, if_pos (hidx_eq_o.mp rfl), getElem!_pos qsum idx hidx_both.2]
                · rw [if_neg hio, if_neg (fun hc => hio (hidx_eq_o.mpr hc)), add_zero, getElem!_pos qsum o ho']
              rw [hc_o, hq_o, hgetC, hgetQ, Ico_succ_left hlt, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
              dsimp only [mult, dot]
              refine ⟨by omega, ?_⟩
              push_cast
              ring
      · rw [if_neg hlt] at hrun
        injection hrun with hPair
        rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
        have hIco : Finset.Ico j flags.size = ∅ := Finset.Ico_eq_empty_of_le (le_of_not_gt hlt)
        refine ⟨hsz1, hsz2, fun j' h1 h2 => by omega, fun o _ => ?_⟩
        simp [hIco]

private lemma shardLoopI_spec {α : Type} [Inhabited α] (codeFn : α → α → ℕ) (flags : Array α)
    (ws : Array ℤ) (vs : Array (Array ℤ)) (codes : Array ℕ)
    (hsort : checkSorted codes = true) (fuel i hi : ℕ)
    (hfuel : hi - i < fuel)
    (cnt : Array ℕ) (qsum : Array ℤ)
    (hsz1 : cnt.size = codes.size) (hsz2 : qsum.size = codes.size)
    (outCnt : Array ℕ) (outQsum : Array ℤ)
    (hrun : shardLoopI codeFn flags ws vs codes fuel i hi cnt qsum = some (outCnt, outQsum)) :
    outCnt.size = codes.size ∧ outQsum.size = codes.size ∧
    (∀ i' j', i ≤ i' → i' < hi → i' ≤ j' → j' < flags.size →
      ∃ idx, bsearchIdx codes (codeFn flags[i']! flags[j']!) = some idx) ∧
    (∀ o, o < codes.size →
      outCnt[o]! = cnt[o]! + ∑ i' ∈ Finset.Ico i hi, ∑ j' ∈ Finset.Ico i' flags.size,
        (if codeFn flags[i']! flags[j']! = codes[o]! then (if i' = j' then 1 else 2) else 0) ∧
      outQsum[o]! = qsum[o]! + ∑ i' ∈ Finset.Ico i hi, ∑ j' ∈ Finset.Ico i' flags.size,
        (if codeFn flags[i']! flags[j']! = codes[o]! then ((if i' = j' then 1 else 2) : ℤ) * dotCut ws vs i' j' else 0)) := by
  induction fuel generalizing i cnt qsum with
  | zero => omega
  | succ k ih =>
      unfold shardLoopI at hrun
      by_cases hlt : i < hi
      · rw [if_pos hlt] at hrun
        cases hJ : shardLoopJ codeFn flags ws vs codes i (flags.size - i + 1) i cnt qsum with
        | none => rw [hJ] at hrun; simp at hrun
        | some pJ =>
            rw [hJ] at hrun
            dsimp only at hrun
            rcases pJ with ⟨cnt', qsum'⟩
            obtain ⟨hs1', hs2', hmemJ, hspecJ⟩ := shardLoopJ_spec codeFn flags ws vs codes hsort
              i (flags.size - i + 1) i (by omega) cnt qsum hsz1 hsz2 cnt' qsum' hJ
            obtain ⟨hs1, hs2, hmemI, hspecI⟩ := ih (i + 1) (by omega) cnt' qsum' hs1' hs2' hrun
            refine ⟨hs1, hs2, ?_, ?_⟩
            · intro i' j' hi1 hi2 hj1 hj2
              rcases Nat.eq_or_lt_of_le hi1 with rfl | hilt
              · exact hmemJ j' hj1 hj2
              · exact hmemI i' j' hilt hi2 hj1 hj2
            · intro o ho
              obtain ⟨hcJ, hqJ⟩ := hspecJ o ho
              obtain ⟨hcI, hqI⟩ := hspecI o ho
              rw [hcI, hqI, hcJ, hqJ, Ico_succ_left hlt, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
              exact ⟨by omega, by ring⟩
      · rw [if_neg hlt] at hrun
        injection hrun with hPair
        rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
        have hIco : Finset.Ico i hi = ∅ := Finset.Ico_eq_empty_of_le (le_of_not_gt hlt)
        refine ⟨hsz1, hsz2, fun i' _ hi1 hi2 _ _ => by omega, fun o _ => ?_⟩
        simp [hIco]

lemma checkShardAcc_sound {α : Type} [Inhabited α] (codeFn : α → α → ℕ) (flags : Array α)
    (ws : Array ℤ) (vs : Array (Array ℤ)) (codes : Array ℕ)
    (hsort : checkSorted codes = true) (lo hi : ℕ)
    (expCnt : Array ℕ) (expQsum : Array ℤ)
    (h : checkShardAcc codeFn flags ws vs codes lo hi expCnt expQsum = true) :
    expCnt.size = codes.size ∧ expQsum.size = codes.size ∧
    (∀ i' j', lo ≤ i' → i' < hi → i' ≤ j' → j' < flags.size →
      ∃ idx, bsearchIdx codes (codeFn flags[i']! flags[j']!) = some idx) ∧
    (∀ o, o < codes.size →
      expCnt[o]! = ∑ i' ∈ Finset.Ico lo hi, ∑ j' ∈ Finset.Ico i' flags.size,
        (if codeFn flags[i']! flags[j']! = codes[o]! then (if i' = j' then 1 else 2) else 0) ∧
      expQsum[o]! = ∑ i' ∈ Finset.Ico lo hi, ∑ j' ∈ Finset.Ico i' flags.size,
        (if codeFn flags[i']! flags[j']! = codes[o]! then ((if i' = j' then 1 else 2) : ℤ) * dotCut ws vs i' j' else 0)) := by
  unfold checkShardAcc at h
  dsimp only at h
  cases hI : shardLoopI codeFn flags ws vs codes (hi - lo + 1) lo hi
      (Array.replicate codes.size 0) (Array.replicate codes.size 0) with
  | none => rw [hI] at h; simp at h
  | some pI =>
      rw [hI] at h
      dsimp only at h
      rcases pI with ⟨cnt, qsum⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl⟩
      have hsz1 : (Array.replicate codes.size (0 : ℕ)).size = codes.size := by simp
      have hsz2 : (Array.replicate codes.size (0 : ℤ)).size = codes.size := by simp
      obtain ⟨hs1, hs2, hmem, hspec⟩ := shardLoopI_spec codeFn flags ws vs codes hsort
        (hi - lo + 1) lo hi (by omega) _ _ hsz1 hsz2 cnt qsum hI
      refine ⟨hs1, hs2, hmem, fun o ho => ?_⟩
      obtain ⟨hc, hq⟩ := hspec o ho
      have hz1 : (Array.replicate codes.size (0 : ℕ))[o]! = 0 := by
        rw [getElem!_pos _ o (by simp [ho])]; simp
      have hz2 : (Array.replicate codes.size (0 : ℤ))[o]! = 0 := by
        rw [getElem!_pos _ o (by simp [ho])]; simp
      rw [hc, hq, hz1, hz2, Nat.zero_add, zero_add]
      exact ⟨rfl, rfl⟩

/-- Combine shard arrays and check equality against expected `sizes` and `qnum`. -/
def checkShardsTotal (cnts : List (Array ℕ)) (qsums : List (Array ℤ))
    (sizes : Array ℕ) (qnum : Array ℤ) : Bool :=
  let nOrbs := sizes.size
  let totCnt := (List.range nOrbs).map fun o => cnts.foldl (fun acc a => acc + a[o]!) 0
  let totQsum := (List.range nOrbs).map fun o => qsums.foldl (fun acc a => acc + a[o]!) 0
  (totCnt.toArray == sizes) && (totQsum.toArray == qnum)

private lemma foldl_add_nat_eq (l : List (Array ℕ)) (o : ℕ) :
    l.foldl (fun acc a => acc + a[o]!) 0 = (l.map (fun a => a[o]!)).sum := by
  have : ∀ init, l.foldl (fun acc a => acc + a[o]!) init = init + (l.map (fun a => a[o]!)).sum := by
    induction l with
    | nil => intro init; simp
    | cons a t ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [this 0, Nat.zero_add]

private lemma foldl_add_int_eq (l : List (Array ℤ)) (o : ℕ) :
    l.foldl (fun acc a => acc + a[o]!) 0 = (l.map (fun a => a[o]!)).sum := by
  have : ∀ init, l.foldl (fun acc a => acc + a[o]!) init = init + (l.map (fun a => a[o]!)).sum := by
    induction l with
    | nil => intro init; simp
    | cons a t ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  rw [this 0, zero_add]

lemma checkShardsTotal_sound (cnts : List (Array ℕ)) (qsums : List (Array ℤ))
    (sizes : Array ℕ) (qnum : Array ℤ)
    (h : checkShardsTotal cnts qsums sizes qnum = true) :
    ∀ o, o < sizes.size →
      sizes[o]! = (cnts.map (fun a => a[o]!)).sum ∧
      qnum[o]! = (qsums.map (fun a => a[o]!)).sum := by
  unfold checkShardsTotal at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hC, hQ⟩
  intro o ho
  have hc_o := congrArg (fun a : Array ℕ => a[o]!) hC
  have hq_o := congrArg (fun a : Array ℤ => a[o]!) hQ
  have hlC : ((List.range sizes.size).map fun o => cnts.foldl (fun acc a => acc + a[o]!) 0).toArray.size = sizes.size := by
    simp
  have hlQ : ((List.range sizes.size).map fun o => qsums.foldl (fun acc a => acc + a[o]!) 0).toArray.size = sizes.size := by
    simp
  rw [getElem!_pos _ o (hlC.symm ▸ ho)] at hc_o
  rw [getElem!_pos _ o (hlQ.symm ▸ ho)] at hq_o
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_range] at hc_o hq_o
  rw [foldl_add_nat_eq] at hc_o
  rw [foldl_add_int_eq] at hq_o
  exact ⟨hc_o.symm, hq_o.symm⟩

/-- Check `qint[o]! = (L_all / sizes[o]!) * qnum[o]!` and `0 < sizes[o]!`. -/
def checkQIntScale (L_all : ℕ) (sizes : Array ℕ) (qnum qint : Array ℤ) : Bool :=
  (sizes.size == qnum.size) && (sizes.size == qint.size) &&
  (List.range sizes.size).all fun o =>
    (0 < sizes[o]!) && (sizes[o]! ∣ L_all) &&
    (qint[o]! == ((L_all / sizes[o]! : ℕ) : ℤ) * qnum[o]!)

lemma checkQIntScale_sound (L_all : ℕ) (sizes : Array ℕ) (qnum qint : Array ℤ)
    (h : checkQIntScale L_all sizes qnum qint = true) :
    sizes.size = qnum.size ∧ sizes.size = qint.size ∧
    ∀ o, o < sizes.size →
      0 < sizes[o]! ∧ sizes[o]! ∣ L_all ∧ qint[o]! = ((L_all / sizes[o]! : ℕ) : ℤ) * qnum[o]! := by
  unfold checkQIntScale at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  rcases h with ⟨⟨h1, h2⟩, hall⟩
  refine ⟨h1, h2, fun o ho => ?_⟩
  have ho_res := hall o ho
  tauto

/-- Contiguous shard range cover check `[lo_0, hi_0), ..., [lo_{k-1}, hi_{k-1})` covers `[0, d)`. -/
def checkRangesCover : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | cur, d, [] => cur == d
  | cur, d, (lo, hi) :: rs => (cur == lo) && (lo ≤ hi) && checkRangesCover hi d rs

private lemma checkRangesCover_le {d : ℕ} :
    ∀ (rs : List (ℕ × ℕ)) (cur : ℕ), checkRangesCover cur d rs = true → cur ≤ d
  | [], cur, h => by simp only [checkRangesCover, beq_iff_eq] at h; exact le_of_eq h
  | (lo, hi) :: rs, cur, h => by
      simp only [checkRangesCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact le_trans (h.1.1 ▸ h.1.2) (checkRangesCover_le rs hi h.2)

lemma checkRangesCover_sum_Ico {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ (cur d : ℕ) (rs : List (ℕ × ℕ)),
      checkRangesCover cur d rs = true →
      (rs.map (fun r => ∑ i ∈ Finset.Ico r.1 r.2, f i)).sum = ∑ i ∈ Finset.Ico cur d, f i
  | cur, d, [], h => by
      simp only [checkRangesCover, beq_iff_eq] at h; subst h; simp
  | cur, d, (lo, hi) :: rs, h => by
      simp only [checkRangesCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨⟨rfl, hle⟩, hrest⟩
      have hid := checkRangesCover_sum_Ico f hi d rs hrest
      have hle_d : hi ≤ d := checkRangesCover_le rs hi hrest
      simp only [List.map_cons, List.sum_cons, hid]
      exact sum_Ico_split f hle hle_d

lemma checkRangesCover_mem {cur d : ℕ} {rs : List (ℕ × ℕ)} (h : checkRangesCover cur d rs = true) :
    ∀ x, cur ≤ x → x < d → ∃ r ∈ rs, r.1 ≤ x ∧ x < r.2 := by
  induction rs generalizing cur with
  | nil => simp only [checkRangesCover, beq_iff_eq] at h; intro x h1 h2; omega
  | cons r rs ih =>
      rcases r with ⟨lo, hi⟩
      simp only [checkRangesCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨⟨rfl, hle⟩, hrest⟩
      intro x hx1 hx2
      by_cases hxh : x < hi
      · exact ⟨(cur, hi), List.mem_cons_self, hx1, hxh⟩
      · obtain ⟨r', hr', h1', h2'⟩ := ih hrest x (Nat.le_of_not_lt hxh) hx2
        exact ⟨r', List.mem_cons_of_mem _ hr', h1', h2'⟩

private lemma symm_upper_tri_sum {d : ℕ} (f : ℕ → ℕ → ℤ) (hf : ∀ i j, i < d → j < d → f i j = f j i) :
    (∑ i ∈ Finset.range d, ∑ j ∈ Finset.Ico i d, (if i = j then (1 : ℤ) else 2) * f i j) =
    ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d, f i j := by
  have hswap : (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range i, f i j) =
      ∑ i ∈ Finset.range d, ∑ j ∈ Finset.Ico (i + 1) d, f i j := by
    have h1 : (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range i, f i j) =
        ∑ x ∈ (Finset.range d ×ˢ Finset.range d).filter (fun p => p.2 < p.1), f x.1 x.2 := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; have := Finset.mem_range.mp hi; omega
    have h2 : (∑ i ∈ Finset.range d, ∑ j ∈ Finset.Ico (i + 1) d, f i j) =
        ∑ x ∈ (Finset.range d ×ˢ Finset.range d).filter (fun p => p.1 < p.2), f x.1 x.2 := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [h1, h2]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem ⊢
      exact ⟨⟨hmem.1.2, hmem.1.1⟩, hmem.2⟩
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq; cases heq; rfl
    · intro ⟨a, b⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem ⊢
      exact ⟨(b, a), ⟨⟨hmem.1.2, hmem.1.1⟩, hmem.2⟩, rfl⟩
    · intro ⟨a, b⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem
      exact hf a b hmem.1.1 hmem.1.2
  have hRHS : (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d, f i j) =
      (∑ i ∈ Finset.range d, f i i) + 2 * ∑ i ∈ Finset.range d, ∑ j ∈ Finset.Ico (i + 1) d, f i j := by
    have hsum1 : (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d, f i j) =
        (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range i, f i j) +
        (∑ i ∈ Finset.range d, f i i) +
        (∑ i ∈ Finset.range d, ∑ j ∈ Finset.Ico (i + 1) d, f i j) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [← Ico_zero_eq_range d, ← Ico_zero_eq_range i]
      rw [← sum_Ico_split (f i) (Nat.zero_le i) (le_of_lt hi')]
      rw [add_assoc]
      congr 1
      rw [Ico_succ_left hi', Finset.sum_insert (by simp)]
    rw [hsum1, hswap]
    ring
  rw [hRHS]
  have hLHS : (∑ i ∈ Finset.range d, ∑ j ∈ Finset.Ico i d, (if i = j then (1 : ℤ) else 2) * f i j) =
      (∑ i ∈ Finset.range d, f i i) + 2 * ∑ i ∈ Finset.range d, ∑ j ∈ Finset.Ico (i + 1) d, f i j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [Ico_succ_left hi', Finset.sum_insert (by simp), if_pos rfl, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := by simp only [Finset.mem_Ico] at hj; omega
    rw [if_neg hne]
  exact hLHS

private lemma symm_upper_tri_sum_nat {d : ℕ} (f : ℕ → ℕ → ℕ) (hf : ∀ i j, i < d → j < d → f i j = f j i) :
    (∑ i ∈ Finset.range d, ∑ j ∈ Finset.Ico i d, (if i = j then 1 else 2) * f i j) =
    ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d, f i j := by
  have hz := symm_upper_tri_sum (fun i j => (f i j : ℤ)) (fun i j hi hj => congrArg Nat.cast (hf i j hi hj))
  refine Nat.cast_injective (R := ℤ) ?_
  push_cast
  exact hz

/-- Look up `qint` by `bsearchIdx` on `codes`. -/
def lookupQInt (codes : Array ℕ) (qint : Array ℤ) (c : ℕ) : ℤ :=
  match bsearchIdx codes c with
  | some o => qint[o]!
  | none => 0

private noncomputable def finArrayEquiv {α : Type} [Fintype α] [DecidableEq α]
    (flags : Array α) (hmem : ∀ x : α, x ∈ flags.toList) (hnd : flags.toList.Nodup) :
    Fin flags.size ≃ α := by
  have hbij : Function.Bijective (fun i : Fin flags.size => flags[i]) := by
    constructor
    · intro i j heq
      have hi : i.val < flags.toList.length := by simp [i.isLt]
      have hj : j.val < flags.toList.length := by simp [j.isLt]
      have hij : (⟨i.val, hi⟩ : Fin flags.toList.length) = ⟨j.val, hj⟩ :=
        (List.nodup_iff_injective_getElem.mp hnd) heq
      exact Fin.ext (congrArg Fin.val hij)
    · intro x
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hmem x)
      exact ⟨⟨i, by simpa using hi⟩, rfl⟩
  exact Equiv.ofBijective (fun i : Fin flags.size => flags[i]) hbij

/-- Check that every element of an `Array ℤ` is non-negative. -/
def checkAllNonneg (ws : Array ℤ) : Bool :=
  (List.range ws.size).all fun k => decide (0 ≤ ws[k]!)

lemma checkAllNonneg_sound (ws : Array ℤ) (h : checkAllNonneg ws = true) :
    ∀ k, k < ws.size → 0 ≤ ws[k]! := by
  unfold checkAllNonneg at h
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h

/-- General sharded orbit-matrix soundness theorem (`v1`, `mono`, `bi`, `rain`),
parameterized by arbitrary `m`-independent `MulAction G (α × α)` and shard list. -/
theorem orbitMatrix_shards_sound {G α : Type} [Group G] [Fintype G] [DecidableEq G]
    [Fintype α] [DecidableEq α] [Inhabited α] [MulAction G (α × α)]
    (flags : Array α) (hmemFlags : ∀ x : α, x ∈ flags.toList) (hndFlags : flags.toList.Nodup)
    (code : α → α → ℕ)
    (hcode_symm : ∀ x y, code x y = code y x)
    (hcode : ∀ (g : G) (p : α × α), code (g • p).1 (g • p).2 = code p.1 p.2)
    (htrans : ∀ (p q : α × α), code p.1 p.2 = code q.1 q.2 → ∃ g : G, g • p = q)
    (ws : Array ℤ) (vs : Array (Array ℤ))
    (codes : Array ℕ) (hsort : checkSorted codes = true)
    (L_all : ℕ) (sizes : Array ℕ) (qnum qint : Array ℤ)
    (hsz_cs : codes.size = sizes.size)
    (hscale : checkQIntScale L_all sizes qnum qint = true)
    (ranges : List (ℕ × ℕ)) (hranges : checkRangesCover 0 flags.size ranges = true)
    (cnts : List (Array ℕ)) (qsums : List (Array ℤ))
    (htot : checkShardsTotal cnts qsums sizes qnum = true)
    (hlen : cnts.length = ranges.length ∧ qsums.length = ranges.length)
    (hshards : ∀ idx, idx < ranges.length →
      checkShardAcc code flags ws vs codes ranges[idx]!.1 ranges[idx]!.2 cnts[idx]! qsums[idx]! = true) :
    let e := finArrayEquiv flags hmemFlags hndFlags
    let vCut : ℕ → α → ℤ := fun k x => (vs[k]!)[(e.symm x).val]!
    ∀ x0 y0 : α,
      (L_all : ℤ) * ∑ g : G, ∑ k ∈ Finset.range ws.size,
          ws[k]! * vCut k (g • (x0, y0)).1 * vCut k (g • (x0, y0)).2 =
        (Fintype.card G : ℤ) * lookupQInt codes qint (code x0 y0) := by
  intro e vCut x0 y0
  obtain ⟨hsz_sq, hsz_sqi, hscale_o⟩ := checkQIntScale_sound L_all sizes qnum qint hscale
  have htot_o := checkShardsTotal_sound cnts qsums sizes qnum htot
  -- Locate indices of x0 and y0 in flags
  let i0 : Fin flags.size := e.symm x0
  let j0 : Fin flags.size := e.symm y0
  have hx0 : flags[i0.val]! = x0 := by
    rw [getElem!_pos flags i0.val i0.isLt]
    exact e.apply_symm_apply x0
  have hy0 : flags[j0.val]! = y0 := by
    rw [getElem!_pos flags j0.val j0.isLt]
    exact e.apply_symm_apply y0
  -- Find o such that bsearchIdx codes (code x0 y0) = some o
  have hbsearch : ∃ o, bsearchIdx codes (code x0 y0) = some o := by
    by_cases hij : i0.val ≤ j0.val
    · obtain ⟨r, hr, hr1, hr2⟩ := checkRangesCover_mem hranges i0.val (Nat.zero_le _) i0.isLt
      obtain ⟨idx, hidx_lt, hr_eq⟩ := List.mem_iff_getElem.mp hr
      have hsh0 := hshards idx hidx_lt
      rw [getElem!_pos ranges idx hidx_lt, hr_eq] at hsh0
      have hsh := checkShardAcc_sound code flags ws vs codes hsort r.1 r.2 cnts[idx]! qsums[idx]! hsh0
      obtain ⟨o, ho⟩ := hsh.2.2.1 i0.val j0.val hr1 hr2 hij j0.isLt
      rw [hx0, hy0] at ho
      exact ⟨o, ho⟩
    · have hji : j0.val ≤ i0.val := Nat.le_of_not_ge hij
      obtain ⟨r, hr, hr1, hr2⟩ := checkRangesCover_mem hranges j0.val (Nat.zero_le _) j0.isLt
      obtain ⟨idx, hidx_lt, hr_eq⟩ := List.mem_iff_getElem.mp hr
      have hsh0 := hshards idx hidx_lt
      rw [getElem!_pos ranges idx hidx_lt, hr_eq] at hsh0
      have hsh := checkShardAcc_sound code flags ws vs codes hsort r.1 r.2 cnts[idx]! qsums[idx]! hsh0
      obtain ⟨o, ho⟩ := hsh.2.2.1 j0.val i0.val hr1 hr2 hji i0.isLt
      rw [hx0, hy0, hcode_symm y0 x0] at ho
      exact ⟨o, ho⟩
  rcases hbsearch with ⟨o, ho_bsearch⟩
  obtain ⟨ho_lt, ho_code⟩ := bsearchIdx_some_eq ho_bsearch
  have ho_sz : o < sizes.size := hsz_cs ▸ ho_lt
  -- Connect lookupQInt to qint[o]!
  have hlookup : lookupQInt codes qint (code x0 y0) = qint[o]! := by
    simp [lookupQInt, ho_bsearch]
  rw [hlookup]
  -- Pull orbit sum via sum_group_eq_orbit_sum on α × α
  let F : α × α → ℤ := fun p => ∑ k ∈ Finset.range ws.size, ws[k]! * vCut k p.1 * vCut k p.2
  have hgrp := sum_group_eq_orbit_sum (G := G) (α := α × α)
    (fun p => code p.1 p.2) hcode htrans F (x0, y0)
  dsimp only at hgrp
  let O := Finset.univ.filter (fun y : α × α => code y.1 y.2 = code x0 y0)
  change (O.card : ℤ) * ∑ g : G, F (g • (x0, y0)) = (Fintype.card G : ℤ) * ∑ y ∈ O, F y at hgrp
  -- Show O.card = sizes[o]! and ∑ y ∈ O, F y = qnum[o]! via shard sums
  have hsh_all : ∀ idx, idx < ranges.length →
      (cnts[idx]!)[o]! = ∑ i' ∈ Finset.Ico (ranges[idx]!).1 (ranges[idx]!).2,
        ∑ j' ∈ Finset.Ico i' flags.size,
          (if code flags[i']! flags[j']! = codes[o]! then (if i' = j' then 1 else 2) else 0) ∧
      (qsums[idx]!)[o]! = ∑ i' ∈ Finset.Ico (ranges[idx]!).1 (ranges[idx]!).2,
        ∑ j' ∈ Finset.Ico i' flags.size,
          (if code flags[i']! flags[j']! = codes[o]! then ((if i' = j' then 1 else 2) : ℤ) * dotCut ws vs i' j' else 0) := by
    intro idx hidx
    exact (checkShardAcc_sound code flags ws vs codes hsort _ _ _ _ (hshards idx hidx)).2.2.2 o ho_lt
  have htot_o' := htot_o o ho_sz
  have hcnt_sum : sizes[o]! = ∑ i' ∈ Finset.range flags.size, ∑ j' ∈ Finset.Ico i' flags.size,
      (if code flags[i']! flags[j']! = codes[o]! then (if i' = j' then 1 else 2) else 0) := by
    rw [htot_o'.1]
    have hmap : cnts.map (fun a => a[o]!) = (List.range ranges.length).map fun idx => (cnts[idx]!)[o]! := by
      refine List.ext_getElem (by simp [hlen.1]) fun idx h1 h2 => ?_
      simp [show idx < cnts.length by simp at h1; omega]
    have hmap2 : (List.range ranges.length).map (fun idx => (cnts[idx]!)[o]!) =
        ranges.map (fun r => ∑ i' ∈ Finset.Ico r.1 r.2, ∑ j' ∈ Finset.Ico i' flags.size,
          (if code flags[i']! flags[j']! = codes[o]! then (if i' = j' then 1 else 2) else 0)) := by
      refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_range]
      have hi : idx < ranges.length := by simpa using h1
      simpa [hi] using (hsh_all idx hi).1
    rw [hmap, hmap2, checkRangesCover_sum_Ico _ 0 flags.size ranges hranges, Ico_zero_eq_range]
  have hqnum_sum : qnum[o]! = ∑ i' ∈ Finset.range flags.size, ∑ j' ∈ Finset.Ico i' flags.size,
      (if code flags[i']! flags[j']! = codes[o]! then ((if i' = j' then 1 else 2) : ℤ) * dotCut ws vs i' j' else 0) := by
    rw [htot_o'.2]
    have hmap : qsums.map (fun a => a[o]!) = (List.range ranges.length).map fun idx => (qsums[idx]!)[o]! := by
      refine List.ext_getElem (by simp [hlen.2]) fun idx h1 h2 => ?_
      simp [show idx < qsums.length by simp at h1; omega]
    have hmap2 : (List.range ranges.length).map (fun idx => (qsums[idx]!)[o]!) =
        ranges.map (fun r => ∑ i' ∈ Finset.Ico r.1 r.2, ∑ j' ∈ Finset.Ico i' flags.size,
          (if code flags[i']! flags[j']! = codes[o]! then ((if i' = j' then 1 else 2) : ℤ) * dotCut ws vs i' j' else 0)) := by
      refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_range]
      have hi : idx < ranges.length := by simpa using h1
      simpa [hi] using (hsh_all idx hi).2
    rw [hmap, hmap2, checkRangesCover_sum_Ico _ 0 flags.size ranges hranges, Ico_zero_eq_range]
  -- Re-index O via e × e on Fin flags.size × Fin flags.size
  have he_apply : ∀ idx : Fin flags.size, e idx = flags[idx.val]! := fun idx => by
    rw [getElem!_pos flags idx.val idx.isLt]; rfl
  have hO_card : O.card = sizes[o]! := by
    rw [hcnt_sum]
    have hpull : (∑ i' ∈ Finset.range flags.size, ∑ j' ∈ Finset.Ico i' flags.size,
        (if code flags[i']! flags[j']! = codes[o]! then (if i' = j' then 1 else 2) else 0)) =
        ∑ i' ∈ Finset.range flags.size, ∑ j' ∈ Finset.Ico i' flags.size,
          (if i' = j' then 1 else 2) * (if code flags[i']! flags[j']! = codes[o]! then 1 else 0) := by
      refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => by split_ifs <;> simp
    rw [hpull, symm_upper_tri_sum_nat]
    · have hbi2 : O.card = ∑ i' : Fin flags.size, ∑ j' : Fin flags.size,
          (if code flags[i'.val]! flags[j'.val]! = codes[o]! then 1 else 0) := by
        have h1 : O.card = ∑ _y ∈ O, 1 := by simp
        rw [h1, Finset.sum_filter]
        rw [← Fintype.sum_equiv (Equiv.prodCongr e e)
          (fun p : Fin flags.size × Fin flags.size =>
            if code (e p.1) (e p.2) = code x0 y0 then (1 : ℕ) else 0)
          (fun p : α × α => if code p.1 p.2 = code x0 y0 then (1 : ℕ) else 0)
          (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
        simp only [he_apply, ho_code]
      rw [hbi2]
      have hinner : ∀ i' : Fin flags.size,
          (∑ j' : Fin flags.size, if code flags[i'.val]! flags[j'.val]! = codes[o]! then 1 else 0) =
          ∑ j' ∈ Finset.range flags.size, if code flags[i'.val]! flags[j']! = codes[o]! then 1 else 0 :=
        fun i' => Fin.sum_univ_eq_sum_range (fun j' : ℕ =>
          if code flags[i'.val]! flags[j']! = codes[o]! then 1 else 0) flags.size
      simp_rw [hinner]
      exact Fin.sum_univ_eq_sum_range (fun i' : ℕ =>
        ∑ j' ∈ Finset.range flags.size, if code flags[i']! flags[j']! = codes[o]! then 1 else 0) flags.size
    · intro i' j' hi hj
      rw [hcode_symm]
  have hO_sum : ∑ y ∈ O, F y = qnum[o]! := by
    rw [hqnum_sum]
    have hpull : (∑ i' ∈ Finset.range flags.size, ∑ j' ∈ Finset.Ico i' flags.size,
        (if code flags[i']! flags[j']! = codes[o]! then ((if i' = j' then 1 else 2) : ℤ) * dotCut ws vs i' j' else 0)) =
        ∑ i' ∈ Finset.range flags.size, ∑ j' ∈ Finset.Ico i' flags.size,
          (if i' = j' then (1 : ℤ) else 2) * (if code flags[i']! flags[j']! = codes[o]! then dotCut ws vs i' j' else 0) := by
      refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => by split_ifs <;> simp
    rw [hpull, symm_upper_tri_sum]
    · have hbi : ∑ y ∈ O, F y = ∑ i' : Fin flags.size, ∑ j' : Fin flags.size,
          (if code flags[i'.val]! flags[j'.val]! = codes[o]! then dotCut ws vs i'.val j'.val else 0) := by
        rw [Finset.sum_filter]
        rw [← Fintype.sum_equiv (Equiv.prodCongr e e)
          (fun p : Fin flags.size × Fin flags.size =>
            if code (e p.1) (e p.2) = code x0 y0 then F (e p.1, e p.2) else 0)
          (fun p : α × α => if code p.1 p.2 = code x0 y0 then F p else 0)
          (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
        have hF : F (e i', e j') = dotCut ws vs i'.val j'.val := by
          dsimp only [F, vCut]
          rw [e.symm_apply_apply i', e.symm_apply_apply j', dotCut_eq_sum]
        have hce : code (e i') (e j') = code flags[i'.val]! flags[j'.val]! := by
          rw [he_apply i', he_apply j']
        dsimp only
        rw [hce, ho_code]
        split_ifs
        · exact hF
        · rfl
      rw [hbi]
      have hinner : ∀ i' : Fin flags.size,
          (∑ j' : Fin flags.size, if code flags[i'.val]! flags[j'.val]! = codes[o]! then dotCut ws vs i'.val j'.val else 0) =
          ∑ j' ∈ Finset.range flags.size, if code flags[i'.val]! flags[j']! = codes[o]! then dotCut ws vs i'.val j' else 0 :=
        fun i' => Fin.sum_univ_eq_sum_range (fun j' : ℕ =>
          if code flags[i'.val]! flags[j']! = codes[o]! then dotCut ws vs i'.val j' else 0) flags.size
      simp_rw [hinner]
      exact Fin.sum_univ_eq_sum_range (fun i' : ℕ =>
        ∑ j' ∈ Finset.range flags.size, if code flags[i']! flags[j']! = codes[o]! then dotCut ws vs i' j' else 0) flags.size
    · intro i' j' hi hj
      rw [hcode_symm, dotCut_symm]
  -- Finish via checkQIntScale
  obtain ⟨_, hdvd, hqint_o⟩ := hscale_o o ho_sz
  rw [hO_card, hO_sum] at hgrp
  have hmul := congrArg (· * ((L_all / sizes[o]! : ℕ) : ℤ)) hgrp
  have hdiv : ((sizes[o]! : ℤ) * ((L_all / sizes[o]! : ℕ) : ℤ)) = (L_all : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  calc (L_all : ℤ) * ∑ g : G, ∑ k ∈ Finset.range ws.size,
          ws[k]! * vCut k (g • (x0, y0)).1 * vCut k (g • (x0, y0)).2
      = ((sizes[o]! : ℤ) * ∑ g : G, F (g • (x0, y0))) * ((L_all / sizes[o]! : ℕ) : ℤ) := by
          rw [← hdiv]; ring
    _ = ((Fintype.card G : ℤ) * qnum[o]!) * ((L_all / sizes[o]! : ℕ) : ℤ) := hmul
    _ = (Fintype.card G : ℤ) * qint[o]! := by rw [hqint_o]; ring

/-! ### Section 5: Fast `Pat5` Evaluators (`v1` 15/60/30, `v3` 10-triangle) & Finite-Graph Bridge -/

private lemma edge_lt_of_valid {m : ℕ} {p : Pat5} (hp : p.Valid m) (i j : Fin 5) (hij : i ≠ j) :
    p.edge i j < m := by
  rcases hp with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  fin_cases i <;> fin_cases j <;> simp_all [Pat5.edge]

def edgeFin {m : ℕ} (hm : 0 < m) (p : Pat5) (i j : Fin 5) : Fin m :=
  ⟨p.edge i j % m, Nat.mod_lt _ hm⟩

lemma edgeFin_of_valid {m : ℕ} (hm : 0 < m) {p : Pat5} (hp : p.Valid m)
    (i j : Fin 5) (hij : i ≠ j) :
    (edgeFin hm p i j).val = p.edge i j :=
  Nat.mod_eq_of_lt (edge_lt_of_valid hp i j hij)

lemma edgeFin_symm {m : ℕ} (hm : 0 < m) (p : Pat5) (i j : Fin 5) :
    edgeFin hm p i j = edgeFin hm p j i := by
  apply Fin.ext
  have he : p.edge i j = p.edge j i := by fin_cases i <;> fin_cases j <;> rfl
  simp [edgeFin, he]

def v1FlagOf {m : ℕ} (hm : 0 < m) (p : Pat5) (v x y : Fin 5) : V1Flag m :=
  normV1 (edgeFin hm p v x, edgeFin hm p v y, edgeFin hm p x y)

lemma v1FlagOf_swap {m : ℕ} (hm : 0 < m) (p : Pat5) (v x y : Fin 5) :
    v1FlagOf hm p v x y = v1FlagOf hm p v y x := by
  unfold v1FlagOf
  rw [edgeFin_symm hm p x y, normV1_symm]

def v1Splits15 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(0, 1, 2, 3, 4), (0, 1, 3, 2, 4), (0, 1, 4, 2, 3),
   (1, 0, 2, 3, 4), (1, 0, 3, 2, 4), (1, 0, 4, 2, 3),
   (2, 0, 1, 3, 4), (2, 0, 3, 1, 4), (2, 0, 4, 1, 3),
   (3, 0, 1, 2, 4), (3, 0, 2, 1, 4), (3, 0, 4, 1, 2),
   (4, 0, 1, 2, 3), (4, 0, 2, 1, 3), (4, 0, 3, 1, 2)]

def v1Pairs60 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 3, 4), (0, 2, 1, 3), (0, 2, 1, 4), (0, 2, 3, 4),
   (0, 3, 1, 2), (0, 3, 1, 4), (0, 3, 2, 4), (0, 4, 1, 2), (0, 4, 1, 3), (0, 4, 2, 3),
   (1, 0, 2, 3), (1, 0, 2, 4), (1, 0, 3, 4), (1, 2, 0, 3), (1, 2, 0, 4), (1, 2, 3, 4),
   (1, 3, 0, 2), (1, 3, 0, 4), (1, 3, 2, 4), (1, 4, 0, 2), (1, 4, 0, 3), (1, 4, 2, 3),
   (2, 0, 1, 3), (2, 0, 1, 4), (2, 0, 3, 4), (2, 1, 0, 3), (2, 1, 0, 4), (2, 1, 3, 4),
   (2, 3, 0, 1), (2, 3, 0, 4), (2, 3, 1, 4), (2, 4, 0, 1), (2, 4, 0, 3), (2, 4, 1, 3),
   (3, 0, 1, 2), (3, 0, 1, 4), (3, 0, 2, 4), (3, 1, 0, 2), (3, 1, 0, 4), (3, 1, 2, 4),
   (3, 2, 0, 1), (3, 2, 0, 4), (3, 2, 1, 4), (3, 4, 0, 1), (3, 4, 0, 2), (3, 4, 1, 2),
   (4, 0, 1, 2), (4, 0, 1, 3), (4, 0, 2, 3), (4, 1, 0, 2), (4, 1, 0, 3), (4, 1, 2, 3),
   (4, 2, 0, 1), (4, 2, 0, 3), (4, 2, 1, 3), (4, 3, 0, 1), (4, 3, 0, 2), (4, 3, 1, 2)]

def v1Tris30 : List (Fin 5 × Fin 5 × Fin 5) :=
  [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (0, 3, 4),
   (1, 0, 2), (1, 0, 3), (1, 0, 4), (1, 2, 3), (1, 2, 4), (1, 3, 4),
   (2, 0, 1), (2, 0, 3), (2, 0, 4), (2, 1, 3), (2, 1, 4), (2, 3, 4),
   (3, 0, 1), (3, 0, 2), (3, 0, 4), (3, 1, 2), (3, 1, 4), (3, 2, 4),
   (4, 0, 1), (4, 0, 2), (4, 0, 3), (4, 1, 2), (4, 1, 3), (4, 2, 3)]

def triList10 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(0, 1, 2, 3, 4), (0, 1, 3, 2, 4), (0, 1, 4, 2, 3), (0, 2, 3, 1, 4), (0, 2, 4, 1, 3),
   (0, 3, 4, 1, 2), (1, 2, 3, 0, 4), (1, 2, 4, 0, 3), (1, 3, 4, 0, 2), (2, 3, 4, 0, 1)]

lemma triList10_length : triList10.length = 10 := by decide

def evalV1Pat5 (m : ℕ) (hm : 0 < m) (codes : Array ℕ) (qint : Array ℤ) (p : Pat5) : ℤ × ℤ × ℤ :=
  let s15 := (v1Splits15.map fun (v, a1, b1, a2, b2) =>
    lookupQInt codes qint (canonV1Code (v1FlagOf hm p v a1 b1, v1FlagOf hm p v a2 b2))).sum
  let s60 := (v1Pairs60.map fun (v, x, y, z) =>
    lookupQInt codes qint (canonV1Code (v1FlagOf hm p v x y, v1FlagOf hm p v x z))).sum
  let s30 := (v1Tris30.map fun (v, x, y) =>
    lookupQInt codes qint (canonV1Code (v1FlagOf hm p v x y, v1FlagOf hm p v x y))).sum
  (s15, s60, s30)

/-- Fast `ℕ`-level color-relabeling maps for `evalV3Pat5` matching `Equiv.swap` chains. -/
def swapNat (a b x : ℕ) : ℕ :=
  if x == a then b else if x == b then a else x

def mapMonoNat (c0 x : ℕ) : ℕ := swapNat 0 c0 x

def mapBiNat (ceq cdiff x : ℕ) : ℕ :=
  swapNat 1 (swapNat 0 ceq cdiff) (swapNat 0 ceq x)

def mapRainNat (c01 c02 c12 x : ℕ) : ℕ :=
  let x1 := swapNat 0 c01 x
  let c02' := swapNat 0 c01 c02
  let x2 := swapNat 1 c02' x1
  let c12' := swapNat 1 c02' (swapNat 0 c01 c12)
  swapNat 2 c12' x2

def evalV3Pat5 (m : ℕ) (_hm : 0 < m)
    (codesMono : Array ℕ) (qintMono : Array ℤ)
    (codesBi : Array ℕ) (qintBi : Array ℤ)
    (codesRain : Array ℕ) (qintRain : Array ℤ)
    (p : Pat5) : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  let step := fun (acc : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) =>
    let (u0, u1, u2, v3, v4) := t
    let c01 := p.edge u0 u1 % m
    let c02 := p.edge u0 u2 % m
    let c12 := p.edge u1 u2 % m
    if c01 == c02 && c02 == c12 then
      let mp := mapMonoNat c01
      let a0 := mp (p.edge v3 u0 % m); let a1 := mp (p.edge v3 u1 % m); let a2 := mp (p.edge v3 u2 % m)
      let b0 := mp (p.edge v4 u0 % m); let b1 := mp (p.edge v4 u1 % m); let b2 := mp (p.edge v4 u2 % m)
      let ds5 := lookupQInt codesMono qintMono (canonV3CodeN 0 m a0 a1 a2 b0 b1 b2)
      let dd4 := lookupQInt codesMono qintMono (canonV3CodeN 0 m a0 a1 a2 a0 a1 a2) +
                 lookupQInt codesMono qintMono (canonV3CodeN 0 m b0 b1 b2 b0 b1 b2)
      ((acc.1.1 + ds5, acc.1.2 + dd4), acc.2)
    else if c01 == c02 || c01 == c12 || c02 == c12 then
      let (x0, x1, x2, ceq, cdiff) :=
        if c01 == c02 then (u1, u2, u0, c01, c12)
        else if c01 == c12 then (u0, u2, u1, c01, c02)
        else (u0, u1, u2, c02, c01)
      let mp := mapBiNat ceq cdiff
      let a0 := mp (p.edge v3 x0 % m); let a1 := mp (p.edge v3 x1 % m); let a2 := mp (p.edge v3 x2 % m)
      let b0 := mp (p.edge v4 x0 % m); let b1 := mp (p.edge v4 x1 % m); let b2 := mp (p.edge v4 x2 % m)
      let ds5 := lookupQInt codesBi qintBi (canonV3CodeN 1 m a0 a1 a2 b0 b1 b2)
      let dd4 := lookupQInt codesBi qintBi (canonV3CodeN 1 m a0 a1 a2 a0 a1 a2) +
                 lookupQInt codesBi qintBi (canonV3CodeN 1 m b0 b1 b2 b0 b1 b2)
      (acc.1, (acc.2.1.1 + ds5, acc.2.1.2 + dd4), acc.2.2)
    else
      let mp := mapRainNat c01 c02 c12
      let a0 := mp (p.edge v3 u0 % m); let a1 := mp (p.edge v3 u1 % m); let a2 := mp (p.edge v3 u2 % m)
      let b0 := mp (p.edge v4 u0 % m); let b1 := mp (p.edge v4 u1 % m); let b2 := mp (p.edge v4 u2 % m)
      let ds5 := lookupQInt codesRain qintRain (canonV3CodeN 2 m a0 a1 a2 b0 b1 b2)
      let dd4 := lookupQInt codesRain qintRain (canonV3CodeN 2 m a0 a1 a2 a0 a1 a2) +
                 lookupQInt codesRain qintRain (canonV3CodeN 2 m b0 b1 b2 b0 b1 b2)
      (acc.1, acc.2.1, (acc.2.2.1 + ds5, acc.2.2.2 + dd4))
  triList10.foldl step ((0, 0), (0, 0), (0, 0))

/-! #### `v1` 15/60/30 Fiber Equivalences -/

private def ord2 (a b : Fin 5) : Fin 5 × Fin 5 := if a ≤ b then (a, b) else (b, a)

private def splitKey15Tup (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  let (a1, b1) := ord2 t.2.1 t.2.2.1
  let (a2, b2) := ord2 t.2.2.2.1 t.2.2.2.2
  if a1 ≤ a2 then (t.1, a1, b1, a2, b2) else (t.1, a2, b2, a1, b1)

private def d4Key60Tup (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  let (y, z) := ord2 t.2.2.1 t.2.2.2.1
  (t.1, t.2.1, y, z)

private def d3Key30Tup (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : Fin 5 × Fin 5 × Fin 5 :=
  let (x, y) := ord2 t.2.1 t.2.2.1
  (t.1, x, y)

private lemma v1Splits15_nodup : v1Splits15.Nodup := by decide
private lemma v1Pairs60_nodup : v1Pairs60.Nodup := by decide
private lemma v1Tris30_nodup : v1Tris30.Nodup := by decide

private lemma allPerms5Exact_nodup' : allPerms5Exact.Nodup := by decide +kernel

private lemma allPerms5Exact_mem_iff' (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :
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

private lemma perm5_nodup' (π : Equiv.Perm (Fin 5)) :
    [π 0, π 1, π 2, π 3, π 4].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide)⟩,
         ⟨π.injective.ne (by decide), π.injective.ne (by decide), π.injective.ne (by decide)⟩,
         ⟨π.injective.ne (by decide), π.injective.ne (by decide)⟩, π.injective.ne (by decide)⟩

private lemma sum_perm5_eq_list' {β : Type*} [AddCommMonoid β]
    (F : (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) → β) :
    (∑ π : Equiv.Perm (Fin 5), F (π 0, π 1, π 2, π 3, π 4)) = (allPerms5Exact.map F).sum := by
  rw [← List.sum_toFinset _ allPerms5Exact_nodup']
  refine Finset.sum_nbij (fun π : Equiv.Perm (Fin 5) => (π 0, π 1, π 2, π 3, π 4)) ?_ ?_ ?_ ?_
  · intro π _; exact List.mem_toFinset.mpr ((allPerms5Exact_mem_iff' _).mpr (perm5_nodup' π))
  · intro π₁ _ π₂ _ h
    apply Equiv.ext; intro i; fin_cases i
    · exact (Prod.mk.inj h).1
    · exact (Prod.mk.inj (Prod.mk.inj h).2).1
    · exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
    · exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).1
    · exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).2
  · intro t ht
    have hnd := (allPerms5Exact_mem_iff' t).mp (List.mem_toFinset.mp ht)
    refine ⟨vpToPerm t hnd, Finset.mem_univ _, ?_⟩
    rfl
  · intro _ _; rfl

private lemma splitKey15Tup_mem :
    allPerms5Exact.all (fun t => v1Splits15.contains (splitKey15Tup t)) = true := by decide +kernel

private lemma splitKey15Tup_card :
    v1Splits15.all (fun s => (allPerms5Exact.filter (fun t => splitKey15Tup t == s)).length == 8) = true := by decide +kernel

private lemma d4Key60Tup_mem :
    allPerms5Exact.all (fun t => v1Pairs60.contains (d4Key60Tup t)) = true := by decide +kernel

private lemma d4Key60Tup_card :
    v1Pairs60.all (fun s => (allPerms5Exact.filter (fun t => d4Key60Tup t == s)).length == 2) = true := by decide +kernel

private lemma d3Key30Tup_mem :
    allPerms5Exact.all (fun t => v1Tris30.contains (d3Key30Tup t)) = true := by decide +kernel

private lemma d3Key30Tup_card :
    v1Tris30.all (fun s => (allPerms5Exact.filter (fun t => d3Key30Tup t == s)).length == 4) = true := by decide +kernel

theorem evalV1Pat5_bridge {m : ℕ} (hm : 0 < m)
    (vCut : Fin m → Fin m → Fin m → ℤ) (hvCut : ∀ a b d, vCut a b d = vCut b a d)
    (q_v1 : V1Flag m → V1Flag m → ℤ)
    (hq_symm : ∀ x y, q_v1 x y = q_v1 y x)
    (hq_eq : ∀ x0 y0 : V1Flag m,
      (∑ φ : Equiv.Perm (Fin m), vCut (φ x0.1.1) (φ x0.1.2.1) (φ x0.1.2.2) *
          vCut (φ y0.1.1) (φ y0.1.2.1) (φ y0.1.2.2)) = q_v1 x0 y0)
    (p : Pat5) (hp : p.Valid m) :
    (v1S5Raw m vCut p = 8 * (v1Splits15.map fun (v, a1, b1, a2, b2) =>
      q_v1 (v1FlagOf hm p v a1 b1) (v1FlagOf hm p v a2 b2)).sum) ∧
    (v1D4Raw m vCut p = 2 * (v1Pairs60.map fun (v, x, y, z) =>
      q_v1 (v1FlagOf hm p v x y) (v1FlagOf hm p v x z)).sum) ∧
    (v1D3Raw m vCut p = 4 * (v1Tris30.map fun (v, x, y) =>
      q_v1 (v1FlagOf hm p v x y) (v1FlagOf hm p v x y)).sum) := by
  have hvCutNorm : ∀ (φ : Equiv.Perm (Fin m)) (x : Fin m × Fin m × Fin m),
      vCut (φ x.1) (φ x.2.1) (φ x.2.2) =
        vCut (φ (normV1 x).1.1) (φ (normV1 x).1.2.1) (φ (normV1 x).1.2.2) := by
    intro φ ⟨a, b, d⟩
    unfold normV1
    split_ifs
    · rfl
    · exact hvCut (φ a) (φ b) (φ d)
  have hS5_key : ∀ π : Equiv.Perm (Fin 5),
      v1S5One m vCut (permPat5 π p) =
        let (v, a1, b1, a2, b2) := splitKey15Tup (π 0, π 1, π 2, π 3, π 4)
        q_v1 (v1FlagOf hm p v a1 b1) (v1FlagOf hm p v a2 b2) := by
    intro π
    have hp' : (permPat5 π p).Valid m := permPat5_valid π hp
    rcases hp' with ⟨he0, he1, he2, he3, he4, _, _, _, _, he9⟩
    unfold v1S5One
    rw [dif_pos ⟨he0, he1, he4, he2, he3, he9⟩]
    have hf1 : v1FlagOf hm p (π 0) (π 1) (π 2) =
        normV1 (⟨(permPat5 π p).e0, he0⟩, ⟨(permPat5 π p).e1, he1⟩, ⟨(permPat5 π p).e4, he4⟩) := by
      unfold v1FlagOf; congr 1; apply Prod.ext
      · exact Fin.ext (edgeFin_of_valid hm hp (π 0) (π 1) (π.injective.ne (by decide)))
      · apply Prod.ext
        · exact Fin.ext (edgeFin_of_valid hm hp (π 0) (π 2) (π.injective.ne (by decide)))
        · exact Fin.ext (edgeFin_of_valid hm hp (π 1) (π 2) (π.injective.ne (by decide)))
    have hf2 : v1FlagOf hm p (π 0) (π 3) (π 4) =
        normV1 (⟨(permPat5 π p).e2, he2⟩, ⟨(permPat5 π p).e3, he3⟩, ⟨(permPat5 π p).e9, he9⟩) := by
      unfold v1FlagOf; congr 1; apply Prod.ext
      · exact Fin.ext (edgeFin_of_valid hm hp (π 0) (π 3) (π.injective.ne (by decide)))
      · apply Prod.ext
        · exact Fin.ext (edgeFin_of_valid hm hp (π 0) (π 4) (π.injective.ne (by decide)))
        · exact Fin.ext (edgeFin_of_valid hm hp (π 3) (π 4) (π.injective.ne (by decide)))
    have hsum1 : (∑ φ : Equiv.Perm (Fin m),
        vCut (φ ⟨(permPat5 π p).e0, he0⟩) (φ ⟨(permPat5 π p).e1, he1⟩) (φ ⟨(permPat5 π p).e4, he4⟩) *
        vCut (φ ⟨(permPat5 π p).e2, he2⟩) (φ ⟨(permPat5 π p).e3, he3⟩) (φ ⟨(permPat5 π p).e9, he9⟩)) =
        q_v1 (v1FlagOf hm p (π 0) (π 1) (π 2)) (v1FlagOf hm p (π 0) (π 3) (π 4)) := by
      rw [← hq_eq, hf1, hf2]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [← hvCutNorm φ _, ← hvCutNorm φ _]
    rw [hsum1]
    dsimp only [splitKey15Tup, ord2]
    have hw1 : v1FlagOf hm p (π 0) (π 2) (π 1) = v1FlagOf hm p (π 0) (π 1) (π 2) :=
      v1FlagOf_swap hm p (π 0) (π 2) (π 1)
    have hw2 : v1FlagOf hm p (π 0) (π 4) (π 3) = v1FlagOf hm p (π 0) (π 3) (π 4) :=
      v1FlagOf_swap hm p (π 0) (π 4) (π 3)
    split_ifs <;> simp only [hw1, hw2]
    all_goals first | rfl | exact hq_symm _ _
  have hD4_key : ∀ π : Equiv.Perm (Fin 5),
      v1D4One m vCut (permPat5 π p) =
        let (v, x, y, z) := d4Key60Tup (π 0, π 1, π 2, π 3, π 4)
        q_v1 (v1FlagOf hm p v x y) (v1FlagOf hm p v x z) := by
    intro π
    have hp' : (permPat5 π p).Valid m := permPat5_valid π hp
    rcases hp' with ⟨he0, he1, he2, _, he4, he5, _, _, _, _⟩
    unfold v1D4One
    rw [dif_pos ⟨he0, he1, he4, he2, he5⟩]
    have hf1 : v1FlagOf hm p (π 0) (π 1) (π 2) =
        normV1 (⟨(permPat5 π p).e0, he0⟩, ⟨(permPat5 π p).e1, he1⟩, ⟨(permPat5 π p).e4, he4⟩) := by
      unfold v1FlagOf; congr 1; apply Prod.ext
      · exact Fin.ext (edgeFin_of_valid hm hp (π 0) (π 1) (π.injective.ne (by decide)))
      · apply Prod.ext
        · exact Fin.ext (edgeFin_of_valid hm hp (π 0) (π 2) (π.injective.ne (by decide)))
        · exact Fin.ext (edgeFin_of_valid hm hp (π 1) (π 2) (π.injective.ne (by decide)))
    have hf2 : v1FlagOf hm p (π 0) (π 1) (π 3) =
        normV1 (⟨(permPat5 π p).e0, he0⟩, ⟨(permPat5 π p).e2, he2⟩, ⟨(permPat5 π p).e5, he5⟩) := by
      unfold v1FlagOf; congr 1; apply Prod.ext
      · exact Fin.ext (edgeFin_of_valid hm hp (π 0) (π 1) (π.injective.ne (by decide)))
      · apply Prod.ext
        · exact Fin.ext (edgeFin_of_valid hm hp (π 0) (π 3) (π.injective.ne (by decide)))
        · exact Fin.ext (edgeFin_of_valid hm hp (π 1) (π 3) (π.injective.ne (by decide)))
    have hsum1 : (∑ φ : Equiv.Perm (Fin m),
        vCut (φ ⟨(permPat5 π p).e0, he0⟩) (φ ⟨(permPat5 π p).e1, he1⟩) (φ ⟨(permPat5 π p).e4, he4⟩) *
        vCut (φ ⟨(permPat5 π p).e0, he0⟩) (φ ⟨(permPat5 π p).e2, he2⟩) (φ ⟨(permPat5 π p).e5, he5⟩)) =
        q_v1 (v1FlagOf hm p (π 0) (π 1) (π 2)) (v1FlagOf hm p (π 0) (π 1) (π 3)) := by
      rw [← hq_eq, hf1, hf2]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [← hvCutNorm φ _, ← hvCutNorm φ _]
    rw [hsum1]
    dsimp only [d4Key60Tup, ord2]
    split_ifs
    · rfl
    · rw [hq_symm]
  have hD3_key : ∀ π : Equiv.Perm (Fin 5),
      v1D3One m vCut (permPat5 π p) =
        let (v, x, y) := d3Key30Tup (π 0, π 1, π 2, π 3, π 4)
        q_v1 (v1FlagOf hm p v x y) (v1FlagOf hm p v x y) := by
    intro π
    have hp' : (permPat5 π p).Valid m := permPat5_valid π hp
    rcases hp' with ⟨he0, he1, _, _, he4, _, _, _, _, _⟩
    unfold v1D3One
    rw [dif_pos ⟨he0, he1, he4⟩]
    have hf1 : v1FlagOf hm p (π 0) (π 1) (π 2) =
        normV1 (⟨(permPat5 π p).e0, he0⟩, ⟨(permPat5 π p).e1, he1⟩, ⟨(permPat5 π p).e4, he4⟩) := by
      unfold v1FlagOf; congr 1; apply Prod.ext
      · exact Fin.ext (edgeFin_of_valid hm hp (π 0) (π 1) (π.injective.ne (by decide)))
      · apply Prod.ext
        · exact Fin.ext (edgeFin_of_valid hm hp (π 0) (π 2) (π.injective.ne (by decide)))
        · exact Fin.ext (edgeFin_of_valid hm hp (π 1) (π 2) (π.injective.ne (by decide)))
    have hsum1 : (∑ φ : Equiv.Perm (Fin m),
        vCut (φ ⟨(permPat5 π p).e0, he0⟩) (φ ⟨(permPat5 π p).e1, he1⟩) (φ ⟨(permPat5 π p).e4, he4⟩) ^ 2) =
        q_v1 (v1FlagOf hm p (π 0) (π 1) (π 2)) (v1FlagOf hm p (π 0) (π 1) (π 2)) := by
      rw [← hq_eq, hf1]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [← hvCutNorm φ _, sq]
    rw [hsum1]
    dsimp only [d3Key30Tup, ord2]
    split_ifs
    · rfl
    · rw [v1FlagOf_swap]
  refine ⟨?_, ?_, ?_⟩
  · unfold v1S5Raw
    simp_rw [hS5_key]
    have hsum_l : (∑ π : Equiv.Perm (Fin 5),
        let (v, a1, b1, a2, b2) := splitKey15Tup (π 0, π 1, π 2, π 3, π 4)
        q_v1 (v1FlagOf hm p v a1 b1) (v1FlagOf hm p v a2 b2)) =
        (allPerms5Exact.map fun t => let (v, a1, b1, a2, b2) := splitKey15Tup t
          q_v1 (v1FlagOf hm p v a1 b1) (v1FlagOf hm p v a2 b2)).sum :=
      sum_perm5_eq_list' (fun t => let (v, a1, b1, a2, b2) := splitKey15Tup t
        q_v1 (v1FlagOf hm p v a1 b1) (v1FlagOf hm p v a2 b2))
    rw [hsum_l]
    rw [← List.sum_toFinset _ allPerms5Exact_nodup']
    rw [← Finset.sum_fiberwise_of_maps_to (s := allPerms5Exact.toFinset) (t := v1Splits15.toFinset)
      (fun t ht => List.mem_toFinset.mpr (by
        have h := List.all_eq_true.mp splitKey15Tup_mem t (List.mem_toFinset.mp ht)
        simpa using h))]
    have hc : ∀ s ∈ v1Splits15.toFinset,
        ∑ t ∈ allPerms5Exact.toFinset with splitKey15Tup t = s,
          (let (v, a1, b1, a2, b2) := splitKey15Tup t; q_v1 (v1FlagOf hm p v a1 b1) (v1FlagOf hm p v a2 b2)) =
        8 * (let (v, a1, b1, a2, b2) := s; q_v1 (v1FlagOf hm p v a1 b1) (v1FlagOf hm p v a2 b2)) := by
      intro s hs
      have hcard : (allPerms5Exact.toFinset.filter (fun t => splitKey15Tup t = s)).card = 8 := by
        have h := List.all_eq_true.mp splitKey15Tup_card s (List.mem_toFinset.mp hs)
        rw [show allPerms5Exact.toFinset.filter (fun t => splitKey15Tup t = s) =
            (allPerms5Exact.filter (fun t => splitKey15Tup t == s)).toFinset by
              ext t; simp [beq_iff_eq],
            List.toFinset_card_of_nodup (allPerms5Exact_nodup'.filter _)]
        simpa [beq_iff_eq] using h
      rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]]
      rw [Finset.sum_const, hcard, nsmul_eq_mul]; rfl
    rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, List.sum_toFinset _ v1Splits15_nodup]
  · unfold v1D4Raw
    simp_rw [hD4_key]
    have hsum_l : (∑ π : Equiv.Perm (Fin 5),
        let (v, x, y, z) := d4Key60Tup (π 0, π 1, π 2, π 3, π 4)
        q_v1 (v1FlagOf hm p v x y) (v1FlagOf hm p v x z)) =
        (allPerms5Exact.map fun t => let (v, x, y, z) := d4Key60Tup t
          q_v1 (v1FlagOf hm p v x y) (v1FlagOf hm p v x z)).sum :=
      sum_perm5_eq_list' (fun t => let (v, x, y, z) := d4Key60Tup t
        q_v1 (v1FlagOf hm p v x y) (v1FlagOf hm p v x z))
    rw [hsum_l]
    rw [← List.sum_toFinset _ allPerms5Exact_nodup']
    rw [← Finset.sum_fiberwise_of_maps_to (s := allPerms5Exact.toFinset) (t := v1Pairs60.toFinset)
      (fun t ht => List.mem_toFinset.mpr (by
        have h := List.all_eq_true.mp d4Key60Tup_mem t (List.mem_toFinset.mp ht)
        simpa using h))]
    have hc : ∀ s ∈ v1Pairs60.toFinset,
        ∑ t ∈ allPerms5Exact.toFinset with d4Key60Tup t = s,
          (let (v, x, y, z) := d4Key60Tup t; q_v1 (v1FlagOf hm p v x y) (v1FlagOf hm p v x z)) =
        2 * (let (v, x, y, z) := s; q_v1 (v1FlagOf hm p v x y) (v1FlagOf hm p v x z)) := by
      intro s hs
      have hcard : (allPerms5Exact.toFinset.filter (fun t => d4Key60Tup t = s)).card = 2 := by
        have h := List.all_eq_true.mp d4Key60Tup_card s (List.mem_toFinset.mp hs)
        rw [show allPerms5Exact.toFinset.filter (fun t => d4Key60Tup t = s) =
            (allPerms5Exact.filter (fun t => d4Key60Tup t == s)).toFinset by
              ext t; simp [beq_iff_eq],
            List.toFinset_card_of_nodup (allPerms5Exact_nodup'.filter _)]
        simpa [beq_iff_eq] using h
      rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]]
      rw [Finset.sum_const, hcard, nsmul_eq_mul]; rfl
    rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, List.sum_toFinset _ v1Pairs60_nodup]
  · unfold v1D3Raw
    simp_rw [hD3_key]
    have hsum_l : (∑ π : Equiv.Perm (Fin 5),
        let (v, x, y) := d3Key30Tup (π 0, π 1, π 2, π 3, π 4)
        q_v1 (v1FlagOf hm p v x y) (v1FlagOf hm p v x y)) =
        (allPerms5Exact.map fun t => let (v, x, y) := d3Key30Tup t
          q_v1 (v1FlagOf hm p v x y) (v1FlagOf hm p v x y)).sum :=
      sum_perm5_eq_list' (fun t => let (v, x, y) := d3Key30Tup t
        q_v1 (v1FlagOf hm p v x y) (v1FlagOf hm p v x y))
    rw [hsum_l]
    rw [← List.sum_toFinset _ allPerms5Exact_nodup']
    rw [← Finset.sum_fiberwise_of_maps_to (s := allPerms5Exact.toFinset) (t := v1Tris30.toFinset)
      (fun t ht => List.mem_toFinset.mpr (by
        have h := List.all_eq_true.mp d3Key30Tup_mem t (List.mem_toFinset.mp ht)
        simpa using h))]
    have hc : ∀ s ∈ v1Tris30.toFinset,
        ∑ t ∈ allPerms5Exact.toFinset with d3Key30Tup t = s,
          (let (v, x, y) := d3Key30Tup t; q_v1 (v1FlagOf hm p v x y) (v1FlagOf hm p v x y)) =
        4 * (let (v, x, y) := s; q_v1 (v1FlagOf hm p v x y) (v1FlagOf hm p v x y)) := by
      intro s hs
      have hcard : (allPerms5Exact.toFinset.filter (fun t => d3Key30Tup t = s)).card = 4 := by
        have h := List.all_eq_true.mp d3Key30Tup_card s (List.mem_toFinset.mp hs)
        rw [show allPerms5Exact.toFinset.filter (fun t => d3Key30Tup t = s) =
            (allPerms5Exact.filter (fun t => d3Key30Tup t == s)).toFinset by
              ext t; simp [beq_iff_eq],
            List.toFinset_card_of_nodup (allPerms5Exact_nodup'.filter _)]
        simpa [beq_iff_eq] using h
      rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]]
      rw [Finset.sum_const, hcard, nsmul_eq_mul]; rfl
    rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, List.sum_toFinset _ v1Tris30_nodup]

/-! #### `v3` Triangle Decomposition (`perm5TriEquiv`) & `mono`/`bi`/`rain` Bridge -/

lemma swap_val_eq_swapNat {m : ℕ} (a b x : Fin m) :
    (Equiv.swap a b x).val = swapNat a.val b.val x.val := by
  simp only [Equiv.swap_apply_def, swapNat]
  split_ifs <;> simp_all [Fin.ext_iff]

def permMono {m : ℕ} (hm : 1 ≤ m) (c0 : Fin m) : Equiv.Perm (Fin m) :=
  Equiv.swap ⟨0, hm⟩ c0

def permBi {m : ℕ} (hm : 2 ≤ m) (ceq cdiff : Fin m) : Equiv.Perm (Fin m) :=
  let s0 := Equiv.swap ⟨0, by omega⟩ ceq
  Equiv.swap ⟨1, by omega⟩ (s0 cdiff) * s0

def permRain {m : ℕ} (hm : 3 ≤ m) (c01 c02 c12 : Fin m) : Equiv.Perm (Fin m) :=
  let s0 := Equiv.swap ⟨0, by omega⟩ c01
  let s1 := Equiv.swap ⟨1, by omega⟩ (s0 c02)
  Equiv.swap ⟨2, by omega⟩ (s1 (s0 c12)) * s1 * s0

lemma permMono_val {m : ℕ} (hm : 1 ≤ m) (c0 x : Fin m) :
    (permMono hm c0 x).val = mapMonoNat c0.val x.val := by
  simp [permMono, mapMonoNat, swap_val_eq_swapNat]

lemma permBi_val {m : ℕ} (hm : 2 ≤ m) (ceq cdiff x : Fin m) :
    (permBi hm ceq cdiff x).val = mapBiNat ceq.val cdiff.val x.val := by
  simp [permBi, mapBiNat, Equiv.Perm.mul_apply, swap_val_eq_swapNat]

lemma permRain_val {m : ℕ} (hm : 3 ≤ m) (c01 c02 c12 x : Fin m) :
    (permRain hm c01 c02 c12 x).val = mapRainNat c01.val c02.val c12.val x.val := by
  simp [permRain, mapRainNat, Equiv.Perm.mul_apply, swap_val_eq_swapNat]

lemma permMono_apply {m : ℕ} (hm : 1 ≤ m) (c0 : Fin m) :
    permMono hm c0 c0 = ⟨0, hm⟩ := by
  simp [permMono]

lemma permBi_apply {m : ℕ} (hm : 2 ≤ m) (ceq cdiff : Fin m) (hne : ceq ≠ cdiff) :
    permBi hm ceq cdiff ceq = ⟨0, by omega⟩ ∧ permBi hm ceq cdiff cdiff = ⟨1, by omega⟩ := by
  dsimp only [permBi]
  set s0 := Equiv.swap ⟨0, by omega⟩ ceq
  have hs0_eq : s0 ceq = ⟨0, by omega⟩ := Equiv.swap_apply_right _ _
  have hs0_ne : s0 cdiff ≠ ⟨0, by omega⟩ := by
    rw [← hs0_eq]; exact s0.injective.ne hne.symm
  have h01 : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  refine ⟨?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, hs0_eq, Equiv.swap_apply_of_ne_of_ne h01.symm hs0_ne.symm]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]

lemma permRain_apply {m : ℕ} (hm : 3 ≤ m) (c01 c02 c12 : Fin m)
    (h01 : c01 ≠ c02) (h02 : c01 ≠ c12) (h12 : c02 ≠ c12) :
    permRain hm c01 c02 c12 c01 = ⟨0, by omega⟩ ∧
    permRain hm c01 c02 c12 c02 = ⟨1, by omega⟩ ∧
    permRain hm c01 c02 c12 c12 = ⟨2, by omega⟩ := by
  dsimp only [permRain]
  set s0 := Equiv.swap ⟨0, by omega⟩ c01
  set s1 := Equiv.swap ⟨1, by omega⟩ (s0 c02)
  have hs0_01 : s0 c01 = ⟨0, by omega⟩ := Equiv.swap_apply_right _ _
  have hs0_02_ne0 : s0 c02 ≠ ⟨0, by omega⟩ := by rw [← hs0_01]; exact s0.injective.ne h01.symm
  have hs0_12_ne0 : s0 c12 ≠ ⟨0, by omega⟩ := by rw [← hs0_01]; exact s0.injective.ne h02.symm
  have hs1_02 : s1 (s0 c02) = ⟨1, by omega⟩ := Equiv.swap_apply_right _ _
  have hs1_0 : s1 ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) hs0_02_ne0.symm
  have hs1_12_ne0 : s1 (s0 c12) ≠ ⟨0, by omega⟩ := by
    rw [← hs1_0]; exact s1.injective.ne hs0_12_ne0
  have hs1_12_ne1 : s1 (s0 c12) ≠ ⟨1, by omega⟩ := by
    rw [← hs1_02]; exact s1.injective.ne (s0.injective.ne h12.symm)
  have h20 : (⟨2, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have h21 : (⟨2, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, hs0_01, hs1_0, Equiv.swap_apply_of_ne_of_ne h20.symm hs1_12_ne0.symm]
  · simp only [Equiv.Perm.mul_apply, hs1_02, Equiv.swap_apply_of_ne_of_ne h21.symm hs1_12_ne1.symm]
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]

def triMatchMono (m : ℕ) (hm : 1 ≤ m) (a b d : Fin m) (φ : Equiv.Perm (Fin m)) : Prop :=
  φ a = ⟨0, hm⟩ ∧ φ b = ⟨0, hm⟩ ∧ φ d = ⟨0, hm⟩

def triMatchBi (m : ℕ) (hm : 2 ≤ m) (a b d : Fin m) (φ : Equiv.Perm (Fin m)) : Prop :=
  φ a = ⟨1, by omega⟩ ∧ φ b = ⟨0, by omega⟩ ∧ φ d = ⟨0, by omega⟩

def triMatchRain (m : ℕ) (hm : 3 ≤ m) (a b d : Fin m) (φ : Equiv.Perm (Fin m)) : Prop :=
  φ a = ⟨0, by omega⟩ ∧ φ b = ⟨1, by omega⟩ ∧ φ d = ⟨2, by omega⟩

instance (m : ℕ) (hm : 1 ≤ m) (a b d : Fin m) (φ : Equiv.Perm (Fin m)) :
    Decidable (triMatchMono m hm a b d φ) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (m : ℕ) (hm : 2 ≤ m) (a b d : Fin m) (φ : Equiv.Perm (Fin m)) :
    Decidable (triMatchBi m hm a b d φ) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (m : ℕ) (hm : 3 ≤ m) (a b d : Fin m) (φ : Equiv.Perm (Fin m)) :
    Decidable (triMatchRain m hm a b d φ) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private def triGet (idx : Fin 10) : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  triList10[idx.val]'(by rw [triList10_length]; exact idx.isLt)

private def perm5TriFn (idx : Fin 10) (vp : Equiv.Perm (Fin 3)) (s : Equiv.Perm (Fin 2)) (x : Fin 5) : Fin 5 :=
  let (u0, u1, u2, v3, v4) := triGet idx
  let getU (i : Fin 3) : Fin 5 := match i with | 0 => u0 | 1 => u1 | 2 => u2
  let getV (j : Fin 2) : Fin 5 := match j with | 0 => v3 | 1 => v4
  match x with
  | 0 => getU (vp⁻¹ 0)
  | 1 => getU (vp⁻¹ 1)
  | 2 => getU (vp⁻¹ 2)
  | 3 => getV (s 0)
  | 4 => getV (s 1)

private lemma perm5TriFn_inj (idx : Fin 10) (vp : Equiv.Perm (Fin 3)) (s : Equiv.Perm (Fin 2)) :
    Function.Injective (perm5TriFn idx vp s) := by
  revert idx vp s; decide

private noncomputable def perm5TriMap (k : Fin 10 × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (perm5TriFn k.1 k.2.1 k.2.2) (Finite.injective_iff_bijective.mp (perm5TriFn_inj k.1 k.2.1 k.2.2))

private lemma triGet_leaves_inj :
    ∀ i1 i2 : Fin 10,
      let (_, _, _, v3a, v4a) := triGet i1
      let (_, _, _, v3b, v4b) := triGet i2
      ((v3a = v3b ∧ v4a = v4b) ∨ (v3a = v4b ∧ v4a = v3b)) → i1 = i2 := by
  decide

private lemma triGet_nodup :
    ∀ idx : Fin 10,
      let (u0, u1, u2, v3, v4) := triGet idx
      u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧ v3 ≠ v4 := by
  decide

private lemma fin2_perm_other (s : Equiv.Perm (Fin 2)) :
    (s 0 = 0 → s 1 = 1) ∧ (s 0 = 1 → s 1 = 0) := by
  revert s; decide

private lemma perm5TriFn_inj_pair :
    ∀ a b : Fin 10 × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2),
      (∀ i : Fin 5, perm5TriFn a.1 a.2.1 a.2.2 i = perm5TriFn b.1 b.2.1 b.2.2 i) → a = b := by
  rintro ⟨i1, vp1, s1⟩ ⟨i2, vp2, s2⟩ hfun
  have h3 := hfun 3
  have h4 := hfun 4
  have hi12 : i1 = i2 := by
    apply triGet_leaves_inj i1 i2
    rcases h1t : triGet i1 with ⟨u01, u11, u21, v31, v41⟩
    rcases h2t : triGet i2 with ⟨u02, u12, u22, v32, v42⟩
    unfold perm5TriFn at h3 h4
    have h1t' : triList10.get ⟨↑i1, i1.isLt⟩ = (u01, u11, u21, v31, v41) := h1t
    have h2t' : triList10.get ⟨↑i2, i2.isLt⟩ = (u02, u12, u22, v32, v42) := h2t
    rw [h1t, h2t] at h3 h4
    rw [h1t', h2t']
    dsimp only at h3 h4 ⊢
    rcases fin2_eq (s1 0) with hs1 | hs1 <;> rcases fin2_eq (s2 0) with hs2 | hs2
    · have hs1' := (fin2_perm_other s1).1 hs1
      have hs2' := (fin2_perm_other s2).1 hs2
      simp only [hs1, hs1', hs2, hs2'] at h3 h4
      exact Or.inl ⟨h3, h4⟩
    · have hs1' := (fin2_perm_other s1).1 hs1
      have hs2' := (fin2_perm_other s2).2 hs2
      simp only [hs1, hs1', hs2, hs2'] at h3 h4
      exact Or.inr ⟨h3, h4⟩
    · have hs1' := (fin2_perm_other s1).2 hs1
      have hs2' := (fin2_perm_other s2).1 hs2
      simp only [hs1, hs1', hs2, hs2'] at h3 h4
      exact Or.inr ⟨h4, h3⟩
    · have hs1' := (fin2_perm_other s1).2 hs1
      have hs2' := (fin2_perm_other s2).2 hs2
      simp only [hs1, hs1', hs2, hs2'] at h3 h4
      exact Or.inl ⟨h4, h3⟩
  subst hi12
  have hnd := triGet_nodup i1
  rcases htri : triGet i1 with ⟨u0, u1, u2, v3, v4⟩
  rw [htri] at hnd
  have hs12 : s1 = s2 := by
    unfold perm5TriFn at h3
    rw [htri] at h3
    dsimp only at h3
    have hs0 : s1 0 = s2 0 := by
      rcases fin2_eq (s1 0) with a0 | a0 <;> rcases fin2_eq (s2 0) with b0 | b0
      · rw [a0, b0]
      · rw [a0, b0] at h3; exact (hnd.2.2.2 h3).elim
      · rw [a0, b0] at h3; exact (hnd.2.2.2 h3.symm).elim
      · rw [a0, b0]
    ext j; fin_cases j
    · exact congrArg Fin.val hs0
    · rcases fin2_eq (s1 0) with a0 | a0
      · have a1 := (fin2_perm_other s1).1 a0
        have b1 := (fin2_perm_other s2).1 (hs0.symm.trans a0)
        change (s1 1).val = (s2 1).val
        rw [a1, b1]
      · have a1 := (fin2_perm_other s1).2 a0
        have b1 := (fin2_perm_other s2).2 (hs0.symm.trans a0)
        change (s1 1).val = (s2 1).val
        rw [a1, b1]
  subst hs12
  have hvp : vp1 = vp2 := by
    have hgetU_inj : ∀ x y : Fin 3,
        (match x with | 0 => u0 | 1 => u1 | 2 => u2) =
        (match y with | 0 => u0 | 1 => u1 | 2 => u2) → x = y := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all
    have hinv : ∀ i : Fin 3, vp1⁻¹ i = vp2⁻¹ i := by
      intro i; apply hgetU_inj
      fin_cases i
      · have h0 := hfun 0; unfold perm5TriFn at h0; rw [htri] at h0; exact h0
      · have h1 := hfun 1; unfold perm5TriFn at h1; rw [htri] at h1; exact h1
      · have h2 := hfun 2; unfold perm5TriFn at h2; rw [htri] at h2; exact h2
    have hinv_eq : vp1⁻¹ = vp2⁻¹ := Equiv.ext hinv
    rw [← Equiv.symm_symm vp1, ← Equiv.symm_symm vp2]
    exact congrArg Equiv.symm hinv_eq
  subst hvp; rfl

private lemma perm5TriMap_inj : Function.Injective perm5TriMap := by
  intro a b h
  have hfun : ∀ i : Fin 5, perm5TriFn a.1 a.2.1 a.2.2 i = perm5TriFn b.1 b.2.1 b.2.2 i :=
    fun i => congrArg (fun π : Equiv.Perm (Fin 5) => π i) h
  exact perm5TriFn_inj_pair a b hfun

private noncomputable def perm5TriEquiv :
    Fin 10 × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2) ≃ Equiv.Perm (Fin 5) :=
  Equiv.ofBijective perm5TriMap
    ((Fintype.bijective_iff_injective_and_card perm5TriMap).mpr ⟨perm5TriMap_inj, by decide⟩)

private lemma foldl_triList10_eq_sum {α : Type*} [AddCommMonoid α] (f : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 → α) :
    (triList10.foldl (fun acc t => acc + f t) 0) = ∑ idx : Fin 10, f (triGet idx) := by
  have hL : triList10.foldl (fun acc t => acc + f t) 0 =
      f (triGet 0) + f (triGet 1) + f (triGet 2) + f (triGet 3) + f (triGet 4) +
      f (triGet 5) + f (triGet 6) + f (triGet 7) + f (triGet 8) + f (triGet 9) := by
    simp [triList10, triGet, zero_add]
  have hR : ∑ idx : Fin 10, f (triGet idx) =
      f (triGet 0) + f (triGet 1) + f (triGet 2) + f (triGet 3) + f (triGet 4) +
      f (triGet 5) + f (triGet 6) + f (triGet 7) + f (triGet 8) + f (triGet 9) := by
    simp [Fin.sum_univ_succ, add_assoc]
  rw [hL, hR]

/-- Helper: re-index `{φ : Perm (Fin m) // ∀ i < ku, φ (ψ⁻¹ i) = i}` to `PermFix m ku`. -/
private def permFixQuotEquiv {m ku : ℕ} (_hku : ku ≤ m) (ψ : Equiv.Perm (Fin m))
    (P : Equiv.Perm (Fin m) → Prop)
    (hP : ∀ φ, P φ ↔ ∀ c : Fin m, c.val < ku → (φ * ψ⁻¹) c = c) :
    {φ : Equiv.Perm (Fin m) // P φ} ≃ PermFix m ku where
  toFun φ := ⟨φ.1 * ψ⁻¹, (hP φ.1).mp φ.2⟩
  invFun τ := ⟨τ.1 * ψ, (hP _).mpr (by
    intro c hc; simp only [mul_assoc, mul_inv_cancel, mul_one]; exact τ.2 c hc)⟩
  left_inv φ := Subtype.ext (by simp only [mul_assoc, inv_mul_cancel, mul_one])
  right_inv τ := Subtype.ext (by simp only [mul_assoc, mul_inv_cancel, mul_one])

private lemma sum_ite_permFix {m ku : ℕ} (ψ : Equiv.Perm (Fin m))
    (P : Equiv.Perm (Fin m) → Prop) [DecidablePred P]
    (hP : ∀ φ, P φ ↔ ∀ c : Fin m, c.val < ku → (φ * ψ⁻¹) c = c)
    (F : Equiv.Perm (Fin m) → ℤ) :
    (∑ φ : Equiv.Perm (Fin m), if P φ then F φ else 0) =
      ∑ τ : PermFix m ku, F (τ.1 * ψ) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij (fun (τ : PermFix m ku) => τ.1 * ψ) ?_ ?_ ?_ ?_
  · intro τ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP _).mpr ?_⟩
    intro c hc
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using τ.2 c hc
  · intro τ1 _ τ2 _ h
    exact Subtype.ext (mul_right_cancel h)
  · intro φ hφ
    rw [Finset.mem_coe, Finset.mem_filter] at hφ
    exact ⟨⟨φ * ψ⁻¹, (hP φ).mp hφ.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
      by simp only [mul_assoc, inv_mul_cancel, mul_one]⟩
  · intro _ _; rfl

private lemma sum_s2_apply0 {α : Type*} [AddCommMonoid α] (H : Fin 2 → α) :
    (∑ s : Equiv.Perm (Fin 2), H (s 0)) = H 0 + H 1 := by
  have h1 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [h1, Finset.sum_pair (by decide)]
  simp

private lemma sum_s2_v3Smul_diag {m : ℕ} (hm3 : 3 ≤ m) (useCM : Bool)
    (vp : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin m)) (f : V3Flag m)
    (vC : Fin m → Fin m → Fin m → ℤ) :
    (∑ s : Equiv.Perm (Fin 2),
      let q := v3Smul hm3 useCM s vp τ (f, f)
      vC q.1.1 q.1.2.1 q.1.2.2 * vC q.2.1 q.2.2.1 q.2.2.2) =
    2 * (let q1 := mapColor3 (if useCM then τ * extend3 hm3 (edgePerm3 vp) else τ) (permCoords3 vp f)
         vC q1.1 q1.2.1 q1.2.2 ^ 2) := by
  have hs2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))).card = 2 := by decide
  have hc : ∀ s : Equiv.Perm (Fin 2),
      (let q := v3Smul hm3 useCM s vp τ (f, f)
       vC q.1.1 q.1.2.1 q.1.2.2 * vC q.2.1 q.2.2.1 q.2.2.2) =
      (let q1 := mapColor3 (if useCM then τ * extend3 hm3 (edgePerm3 vp) else τ) (permCoords3 vp f)
       vC q1.1 q1.2.1 q1.2.2 ^ 2) := by
    intro s; unfold v3Smul; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun s _ => hc s), Finset.sum_const, hs2, nsmul_eq_mul, Nat.cast_ofNat]

private lemma foldl_v3_split (step : ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) →
      (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) → ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)))
    (f1 f2 f3 f4 f5 f6 : (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) → ℤ)
    (hstep : ∀ acc t, step acc t =
      ((acc.1.1 + f1 t, acc.1.2 + f2 t),
       (acc.2.1.1 + f3 t, acc.2.1.2 + f4 t),
       (acc.2.2.1 + f5 t, acc.2.2.2 + f6 t)))
    (l : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)) :
    ∀ init, l.foldl step init =
      ((init.1.1 + l.foldl (fun a t => a + f1 t) 0,
        init.1.2 + l.foldl (fun a t => a + f2 t) 0),
       (init.2.1.1 + l.foldl (fun a t => a + f3 t) 0,
        init.2.1.2 + l.foldl (fun a t => a + f4 t) 0),
       (init.2.2.1 + l.foldl (fun a t => a + f5 t) 0,
        init.2.2.2 + l.foldl (fun a t => a + f6 t) 0)) := by
  have hgen : ∀ (g : (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) → ℤ)
      (ll : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)) (a0 : ℤ),
      ll.foldl (fun a t => a + g t) a0 = a0 + ll.foldl (fun a t => a + g t) 0 := by
    intro g ll
    induction ll with
    | nil => intro a0; simp
    | cons x xs ih =>
      intro a0
      simp only [List.foldl_cons, zero_add]
      rw [ih (a0 + g x), ih (g x)]
      ring
  induction l with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons, zero_add, hstep]
    rw [ih]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
    · rw [hgen f1 xs (f1 x)]; ring
    · rw [hgen f2 xs (f2 x)]; ring
    · rw [hgen f3 xs (f3 x)]; ring
    · rw [hgen f4 xs (f4 x)]; ring
    · rw [hgen f5 xs (f5 x)]; ring
    · rw [hgen f6 xs (f6 x)]; ring

private lemma s3_bij_bi (vp' : Equiv.Perm (Fin 3)) (h2 : vp' 2 = 2) :
    ∃ s2 : Equiv.Perm (Fin 2), vp' = perm3Of2 s2 := by
  revert vp' h2; decide

private lemma rain_edgePerm3_inv (vp : Equiv.Perm (Fin 3)) :
    edgePerm3 vp (triEdgeIdx (vp⁻¹ 0) (vp⁻¹ 1)) = 0 ∧
    edgePerm3 vp (triEdgeIdx (vp⁻¹ 0) (vp⁻¹ 2)) = 1 ∧
    edgePerm3 vp (triEdgeIdx (vp⁻¹ 1) (vp⁻¹ 2)) = 2 := by
  revert vp; decide

private lemma tri_colors_mono {m : ℕ} (f : Fin 3 → Fin 3 → Fin m)
    (hsym : ∀ a b, f a b = f b a) (vp : Equiv.Perm (Fin 3))
    (h1 : f (vp⁻¹ 0) (vp⁻¹ 1) = f (vp⁻¹ 0) (vp⁻¹ 2))
    (h2 : f (vp⁻¹ 0) (vp⁻¹ 2) = f (vp⁻¹ 1) (vp⁻¹ 2)) :
    f 0 1 = f 0 2 ∧ f 0 2 = f 1 2 := by
  have hi0 := vp⁻¹.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have hi1 := vp⁻¹.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have hi2 := vp⁻¹.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  rcases fin3_eq (vp⁻¹ 0) with h0 | h0 | h0 <;>
  rcases fin3_eq (vp⁻¹ 1) with h1' | h1' | h1' <;>
  rcases fin3_eq (vp⁻¹ 2) with h2' | h2' | h2' <;>
  simp only [h0, h1', h2'] at hi0 hi1 hi2 h1 h2
  all_goals try contradiction
  all_goals try simp only [hsym 1 0, hsym 2 0, hsym 2 1] at h1 h2
  all_goals first
    | exact ⟨h1, h2⟩
    | exact ⟨h1.symm, h2⟩
    | exact ⟨h1, h2.symm⟩
    | exact ⟨h1.symm, h2.symm⟩
    | exact ⟨h2, h1⟩
    | exact ⟨h2.symm, h1⟩
    | exact ⟨h2, h1.symm⟩
    | exact ⟨h2.symm, h1.symm⟩
    | exact ⟨h1.trans h2, h2⟩
    | exact ⟨h1.trans h2.symm, h2.symm⟩
    | exact ⟨h1.symm.trans h2, h2⟩
    | exact ⟨h1.symm.trans h2.symm, h2.symm⟩
    | exact ⟨h1, h1.symm.trans h2⟩
    | exact ⟨h1, h1.symm.trans h2.symm⟩
    | exact ⟨h1.symm, h1.trans h2⟩
    | exact ⟨h1.symm, h1.trans h2.symm⟩
    | exact ⟨h1.trans h2, h2.symm⟩
    | exact ⟨h2, h2.symm.trans h1.symm⟩
    | exact ⟨(h1.trans h2).symm, h1⟩

private lemma tri_colors_bi_iff {m : ℕ} (f : Fin 3 → Fin 3 → Fin m)
    (hsym : ∀ a b, f a b = f b a) (vp : Equiv.Perm (Fin 3))
    (h1 : f (vp⁻¹ 0) (vp⁻¹ 1) ≠ f (vp⁻¹ 0) (vp⁻¹ 2))
    (h2 : f (vp⁻¹ 0) (vp⁻¹ 2) = f (vp⁻¹ 1) (vp⁻¹ 2)) :
    ¬ (f 0 1 = f 0 2 ∧ f 0 2 = f 1 2) ∧ (f 0 1 = f 0 2 ∨ f 0 1 = f 1 2 ∨ f 0 2 = f 1 2) := by
  have hi0 := vp⁻¹.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have hi1 := vp⁻¹.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have hi2 := vp⁻¹.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  rcases fin3_eq (vp⁻¹ 0) with h0 | h0 | h0 <;>
  rcases fin3_eq (vp⁻¹ 1) with h1' | h1' | h1' <;>
  rcases fin3_eq (vp⁻¹ 2) with h2' | h2' | h2' <;>
  simp only [h0, h1', h2'] at hi0 hi1 hi2 h1 h2
  all_goals try contradiction
  all_goals try simp only [hsym 1 0, hsym 2 0, hsym 2 1] at h1 h2
  all_goals
    try rw [h2] at h1 ⊢
    try simp only [true_or, or_true, and_true, true_and]
    try exact ⟨fun e => h1 e, rfl⟩
    try exact ⟨fun e => h1 e.symm, rfl⟩
    try exact ⟨fun ⟨e1, _⟩ => h1 e1, rfl⟩
    try exact ⟨fun ⟨e1, _⟩ => h1 e1.symm, rfl⟩
    try exact ⟨fun ⟨_, e2⟩ => h1 e2, rfl⟩
    try exact ⟨fun ⟨_, e2⟩ => h1 e2.symm, rfl⟩
    try exact fun e => h1 e
    try exact fun e => h1 e.symm
    try exact fun ⟨e1, _⟩ => h1 e1
    try exact fun ⟨e1, _⟩ => h1 e1.symm
    try exact fun ⟨_, e2⟩ => h1 e2
    try exact fun ⟨_, e2⟩ => h1 e2.symm

private lemma tri_colors_rain_contra {m : ℕ} (f : Fin 3 → Fin 3 → Fin m)
    (hsym : ∀ a b, f a b = f b a) (vp : Equiv.Perm (Fin 3))
    (h01 : f (vp⁻¹ 0) (vp⁻¹ 1) ≠ f (vp⁻¹ 0) (vp⁻¹ 2))
    (h02 : f (vp⁻¹ 0) (vp⁻¹ 1) ≠ f (vp⁻¹ 1) (vp⁻¹ 2))
    (h12 : f (vp⁻¹ 0) (vp⁻¹ 2) ≠ f (vp⁻¹ 1) (vp⁻¹ 2)) :
    ¬ (f 0 1 = f 0 2 ∨ f 0 1 = f 1 2 ∨ f 0 2 = f 1 2) := by
  have hi0 := vp⁻¹.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have hi1 := vp⁻¹.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have hi2 := vp⁻¹.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  rcases fin3_eq (vp⁻¹ 0) with h0 | h0 | h0 <;>
  rcases fin3_eq (vp⁻¹ 1) with h1' | h1' | h1' <;>
  rcases fin3_eq (vp⁻¹ 2) with h2' | h2' | h2' <;>
  simp only [h0, h1', h2'] at hi0 hi1 hi2 h01 h02 h12
  all_goals try contradiction
  all_goals try simp only [hsym 1 0, hsym 2 0, hsym 2 1] at h01 h02 h12
  clear hsym
  all_goals
    by_cases e01 : f 0 1 = f 0 2 <;> by_cases e02 : f 0 1 = f 1 2 <;> by_cases e12 : f 0 2 = f 1 2 <;>
    simp_all

private lemma tri_bi_neq2_contra {m : ℕ} (f : Fin 3 → Fin 3 → Fin m)
    (hsym : ∀ a b, f a b = f b a)
    (hdiff : f 0 1 ≠ f 0 2) (heq : f 0 2 = f 1 2)
    (vp' : Equiv.Perm (Fin 3)) (h2 : vp' 2 ≠ 2) :
    f (vp'⁻¹ 0) (vp'⁻¹ 2) ≠ f (vp'⁻¹ 1) (vp'⁻¹ 2) := by
  have hne : vp'⁻¹ 2 ≠ 2 := fun h => h2 (by simpa using (congrArg vp' h).symm)
  have hi0 := vp'⁻¹.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have hi1 := vp'⁻¹.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have hi2 := vp'⁻¹.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  rcases fin3_eq (vp'⁻¹ 0) with h0 | h0 | h0 <;>
  rcases fin3_eq (vp'⁻¹ 1) with h1' | h1' | h1' <;>
  rcases fin3_eq (vp'⁻¹ 2) with h2' | h2' | h2' <;>
  simp only [h0, h1', h2'] at hne hi0 hi1 hi2 ⊢
  all_goals try contradiction
  all_goals try simp only [hsym 1 0, hsym 2 0, hsym 2 1, ← heq]
  all_goals first | exact hdiff | exact hdiff.symm

private lemma sum_perm3_of_fix2 {α : Type*} [AddCommMonoid α] (H : Equiv.Perm (Fin 3) → α)
    (hzero : ∀ vp : Equiv.Perm (Fin 3), vp 2 ≠ 2 → H vp = 0) :
    (∑ vp : Equiv.Perm (Fin 3), H vp) = ∑ s : Equiv.Perm (Fin 2), H (perm3Of2 s) := by
  have h1 : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1} ∪
      {Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
    decide
  have hdisj : Disjoint ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3)))
      {Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
    decide
  have h2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [h1, Finset.sum_union hdisj, h2]
  have hz0 : H (Equiv.swap 0 2) = 0 := hzero _ (by decide)
  have hz1 : H (Equiv.swap 1 2) = 0 := hzero _ (by decide)
  have hz2 : H (Equiv.swap 0 1 * Equiv.swap 1 2) = 0 := hzero _ (by decide)
  have hz3 : H (Equiv.swap 1 2 * Equiv.swap 0 1) = 0 := hzero _ (by decide)
  have hrest : ∑ vp ∈ ({Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
      Equiv.swap 1 2 * Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))), H vp = 0 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, hz0, hz1, hz2, hz3]
    simp
  rw [hrest, add_zero, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  have hp1 : perm3Of2 1 = 1 := perm3Of2_one
  have hp2 : perm3Of2 (Equiv.swap 0 1) = Equiv.swap 0 1 := by decide
  rw [hp1, hp2]

private lemma v3_pi_val {m : ℕ} (hm : 0 < m) (p : Pat5) (idx : Fin 10)
    (vp : Equiv.Perm (Fin 3)) (s : Equiv.Perm (Fin 2)) (i j : Fin 5) (hij : i ≠ j)
    (h : (permPat5 (perm5TriEquiv (idx, vp, s)) p).edge i j < m) :
    (⟨(permPat5 (perm5TriEquiv (idx, vp, s)) p).edge i j, h⟩ : Fin m) =
      edgeFin hm p (perm5TriFn idx vp s i) (perm5TriFn idx vp s j) := by
  apply Fin.ext
  have heq : (permPat5 (perm5TriEquiv (idx, vp, s)) p).edge i j =
      p.edge (perm5TriFn idx vp s i) (perm5TriFn idx vp s j) :=
    permPat5_edge (perm5TriEquiv (idx, vp, s)) p hij
  exact heq.trans (Nat.mod_eq_of_lt (heq ▸ h)).symm

private lemma v3_tri_leaf_smul {m : ℕ} (hm3 : 3 ≤ m) (p : Pat5) (hp : p.Valid m)
    (idx : Fin 10) (u0 u1 u2 v3 v4 : Fin 5) (htri : triGet idx = (u0, u1, u2, v3, v4))
    (ρ τ : Equiv.Perm (Fin m)) (vp : Equiv.Perm (Fin 3)) (s : Equiv.Perm (Fin 2))
    (α : Equiv.Perm (Fin 3)) (getX : Fin 3 → Fin 5)
    (hgetX : ∀ i : Fin 3, getX i = (match α i with | 0 => u0 | 1 => u1 | 2 => u2))
    (f1 f2 : V3Flag m)
    (hf1 : f1 = (ρ (edgeFin (by omega) p v3 (getX 0)), ρ (edgeFin (by omega) p v3 (getX 1)), ρ (edgeFin (by omega) p v3 (getX 2))))
    (hf2 : f2 = (ρ (edgeFin (by omega) p v4 (getX 0)), ρ (edgeFin (by omega) p v4 (getX 1)), ρ (edgeFin (by omega) p v4 (getX 2))))
    (useCM : Bool) (φc : Equiv.Perm (Fin m))
    (hφc : φc = if useCM then τ * extend3 hm3 (edgePerm3 (vp * α)) else τ) :
    let vp' := vp * α
    let q := permPat5 (perm5TriEquiv (idx, vp, s)) p
    have hq := permPat5_valid (perm5TriEquiv (idx, vp, s)) hp
    let sm := v3Smul hm3 useCM s vp' τ (f1, f2)
    ((φc * ρ) ⟨q.e2, hq.2.2.1⟩, (φc * ρ) ⟨q.e5, hq.2.2.2.2.2.1⟩, (φc * ρ) ⟨q.e7, hq.2.2.2.2.2.2.2.1⟩) = sm.1 ∧
    ((φc * ρ) ⟨q.e3, hq.2.2.2.1⟩, (φc * ρ) ⟨q.e6, hq.2.2.2.2.2.2.1⟩, (φc * ρ) ⟨q.e8, hq.2.2.2.2.2.2.2.2.1⟩) = sm.2 := by
  intro vp' q hq sm
  have hm : 0 < m := by omega
  let getU (i : Fin 3) : Fin 5 := match i with | 0 => u0 | 1 => u1 | 2 => u2
  let getV (j : Fin 2) : Fin 5 := match j with | 0 => v3 | 1 => v4
  have hl3 : (⟨q.e2, hq.2.2.1⟩ : Fin m) = edgeFin hm p (getV (s 0)) (getU (vp⁻¹ 0)) ∧
      (⟨q.e5, hq.2.2.2.2.2.1⟩ : Fin m) = edgeFin hm p (getV (s 0)) (getU (vp⁻¹ 1)) ∧
      (⟨q.e7, hq.2.2.2.2.2.2.2.1⟩ : Fin m) = edgeFin hm p (getV (s 0)) (getU (vp⁻¹ 2)) :=
    ⟨(v3_pi_val hm p idx vp s 0 3 (by decide) hq.2.2.1).trans (by rw [edgeFin_symm]; simp [perm5TriFn, htri, getU, getV]),
     (v3_pi_val hm p idx vp s 1 3 (by decide) hq.2.2.2.2.2.1).trans (by rw [edgeFin_symm]; simp [perm5TriFn, htri, getU, getV]),
     (v3_pi_val hm p idx vp s 2 3 (by decide) hq.2.2.2.2.2.2.2.1).trans (by rw [edgeFin_symm]; simp [perm5TriFn, htri, getU, getV])⟩
  have hl4 : (⟨q.e3, hq.2.2.2.1⟩ : Fin m) = edgeFin hm p (getV (s 1)) (getU (vp⁻¹ 0)) ∧
      (⟨q.e6, hq.2.2.2.2.2.2.1⟩ : Fin m) = edgeFin hm p (getV (s 1)) (getU (vp⁻¹ 1)) ∧
      (⟨q.e8, hq.2.2.2.2.2.2.2.2.1⟩ : Fin m) = edgeFin hm p (getV (s 1)) (getU (vp⁻¹ 2)) :=
    ⟨(v3_pi_val hm p idx vp s 0 4 (by decide) hq.2.2.2.1).trans (by rw [edgeFin_symm]; simp [perm5TriFn, htri, getU, getV]),
     (v3_pi_val hm p idx vp s 1 4 (by decide) hq.2.2.2.2.2.2.1).trans (by rw [edgeFin_symm]; simp [perm5TriFn, htri, getU, getV]),
     (v3_pi_val hm p idx vp s 2 4 (by decide) hq.2.2.2.2.2.2.2.2.1).trans (by rw [edgeFin_symm]; simp [perm5TriFn, htri, getU, getV])⟩
  have hU_eq : ∀ k : Fin 3, getU (vp⁻¹ k) = getX ((vp * α)⁻¹ k) := by
    intro k
    have hk : vp⁻¹ k = α ((vp * α)⁻¹ k) := by simp [mul_inv_rev]
    rw [hk, hgetX]
  have hmap_j : ∀ j : Fin 2,
      let vj := getV j
      (ρ (edgeFin hm p vj (getU (vp⁻¹ 0))),
       ρ (edgeFin hm p vj (getU (vp⁻¹ 1))),
       ρ (edgeFin hm p vj (getU (vp⁻¹ 2)))) =
      permCoords3 (vp * α) (if j = 0 then f1 else f2) := by
    intro j
    have hpc : ∀ (g : Equiv.Perm (Fin 3)) (a b c : Fin m),
        permCoords3 g (a, b, c) =
          ((match g⁻¹ 0 with | 0 => a | 1 => b | 2 => c),
           (match g⁻¹ 1 with | 0 => a | 1 => b | 2 => c),
           (match g⁻¹ 2 with | 0 => a | 1 => b | 2 => c)) := fun _ _ _ _ => rfl
    have e0 := hU_eq 0; have e1 := hU_eq 1; have e2 := hU_eq 2
    generalize h0 : (vp * α)⁻¹ 0 = k0 at e0 ⊢
    generalize h1 : (vp * α)⁻¹ 1 = k1 at e1 ⊢
    generalize h2 : (vp * α)⁻¹ 2 = k2 at e2 ⊢
    rcases fin2_eq j with rfl | rfl
    · dsimp only [getV]; rw [if_pos rfl, hf1, hpc, h0, h1, h2, e0, e1, e2]
      fin_cases k0 <;> fin_cases k1 <;> fin_cases k2 <;> rfl
    · dsimp only [getV]; rw [if_neg (by decide), hf2, hpc, h0, h1, h2, e0, e1, e2]
      fin_cases k0 <;> fin_cases k1 <;> fin_cases k2 <;> rfl
  dsimp only [sm, v3Smul]
  rw [← hφc]
  have hm_s0 := hmap_j (s 0)
  have hm_s1 := hmap_j (s 1)
  have hprod1 : ((φc * ρ) (edgeFin hm p (getV (s 0)) (getU (vp⁻¹ 0))),
      (φc * ρ) (edgeFin hm p (getV (s 0)) (getU (vp⁻¹ 1))),
      (φc * ρ) (edgeFin hm p (getV (s 0)) (getU (vp⁻¹ 2)))) =
      mapColor3 φc (permCoords3 (vp * α) (if s 0 = 0 then f1 else f2)) := by
    rw [← hm_s0]; rfl
  have hprod2 : ((φc * ρ) (edgeFin hm p (getV (s 1)) (getU (vp⁻¹ 0))),
      (φc * ρ) (edgeFin hm p (getV (s 1)) (getU (vp⁻¹ 1))),
      (φc * ρ) (edgeFin hm p (getV (s 1)) (getU (vp⁻¹ 2)))) =
      mapColor3 φc (permCoords3 (vp * α) (if s 1 = 0 then f1 else f2)) := by
    rw [← hm_s1]; rfl
  have hres1 : ((φc * ρ) ⟨q.e2, hq.2.2.1⟩, (φc * ρ) ⟨q.e5, hq.2.2.2.2.2.1⟩, (φc * ρ) ⟨q.e7, hq.2.2.2.2.2.2.2.1⟩) =
      mapColor3 φc (permCoords3 (vp * α) (if s 0 = 0 then f1 else f2)) := by
    rw [hl3.1, hl3.2.1, hl3.2.2, hprod1]
  have hres2 : ((φc * ρ) ⟨q.e3, hq.2.2.2.1⟩, (φc * ρ) ⟨q.e6, hq.2.2.2.2.2.2.1⟩, (φc * ρ) ⟨q.e8, hq.2.2.2.2.2.2.2.2.1⟩) =
      mapColor3 φc (permCoords3 (vp * α) (if s 1 = 0 then f1 else f2)) := by
    rw [hl4.1, hl4.2.1, hl4.2.2, hprod2]
  rcases fin2_eq (s 0) with hs0 | hs0
  · have hs1 := (fin2_perm_other s).1 hs0
    simp only [hs0, hs1, ↓reduceIte] at hres1 hres2 ⊢
    exact ⟨hres1, hres2⟩
  · have hs1 := (fin2_perm_other s).2 hs0
    simp only [hs0, hs1, ↓reduceIte, Fin.one_eq_zero_iff] at hres1 hres2 ⊢
    exact ⟨hres1, hres2⟩

private lemma evalV3_mono_idx {m : ℕ} (hm3 : 3 ≤ m)
    (vCutMono : Fin m → Fin m → Fin m → ℤ) (q_mono : V3Flag m → V3Flag m → ℤ)
    (hq_mono_eq : ∀ x0 y0 : V3Flag m,
      (∑ g : GMono m,
        let q := v3Smul hm3 false g.1 g.2.1 g.2.2.1 (x0, y0)
        vCutMono q.1.1 q.1.2.1 q.1.2.2 * vCutMono q.2.1 q.2.2.1 q.2.2.2) = q_mono x0 y0)
    (p : Pat5) (hp : p.Valid m) (idx : Fin 10) :
    let hm : 0 < m := by omega
    let (u0, u1, u2, v3, v4) := triGet idx
    let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
    let mS5 := if c01 = c02 ∧ c02 = c12 then
      let mp := permMono (by omega) c01
      q_mono (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
             (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
      else 0
    let mD4 := if c01 = c02 ∧ c02 = c12 then
      let mp := permMono (by omega) c01
      let f1 := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
      let f2 := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
      q_mono f1 f1 + q_mono f2 f2
      else 0
    (∑ vp : Equiv.Perm (Fin 3), ∑ s : Equiv.Perm (Fin 2),
      v3S5One m (triMatchMono m (by omega)) vCutMono (permPat5 (perm5TriEquiv (idx, vp, s)) p)) = mS5 ∧
    (∑ vp : Equiv.Perm (Fin 3), ∑ s : Equiv.Perm (Fin 2),
      2 * v3D4One m (triMatchMono m (by omega)) vCutMono (permPat5 (perm5TriEquiv (idx, vp, s)) p)) = mD4 := by
  intro hm
  have hm1 : 1 ≤ m := by omega
  rcases htri : triGet idx with ⟨u0, u1, u2, v3, v4⟩
  dsimp only
  let getU (i : Fin 3) : Fin 5 := match i with | 0 => u0 | 1 => u1 | 2 => u2
  let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
  have hq_valid : ∀ vp s, (permPat5 (perm5TriEquiv (idx, vp, s)) p).Valid m := fun _ _ => permPat5_valid _ hp
  have hbase : ∀ vp s,
      let q := permPat5 (perm5TriEquiv (idx, vp, s)) p
      have hq := hq_valid vp s
      (⟨q.e0, hq.1⟩ : Fin m) = edgeFin hm p (getU (vp⁻¹ 0)) (getU (vp⁻¹ 1)) ∧
      (⟨q.e1, hq.2.1⟩ : Fin m) = edgeFin hm p (getU (vp⁻¹ 0)) (getU (vp⁻¹ 2)) ∧
      (⟨q.e4, hq.2.2.2.2.1⟩ : Fin m) = edgeFin hm p (getU (vp⁻¹ 1)) (getU (vp⁻¹ 2)) := by
    intro vp s; have hq := hq_valid vp s
    exact ⟨(v3_pi_val hm p idx vp s 0 1 (by decide) hq.1).trans (by simp [perm5TriFn, htri, getU]),
           (v3_pi_val hm p idx vp s 0 2 (by decide) hq.2.1).trans (by simp [perm5TriFn, htri, getU]),
           (v3_pi_val hm p idx vp s 1 2 (by decide) hq.2.2.2.2.1).trans (by simp [perm5TriFn, htri, getU])⟩
  by_cases hmono : c01 = c02 ∧ c02 = c12
  · rw [if_pos hmono, if_pos hmono]
    let mp := permMono hm1 c01
    let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
    let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
    have htri_eq : ∀ a b : Fin 3, a ≠ b → edgeFin hm p (getU a) (getU b) = c01 := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · rfl
      · exact hmono.1.symm
      · rw [show getU 1 = u1 from rfl, show getU 0 = u0 from rfl, edgeFin_symm]
      · exact (hab rfl).elim
      · exact (hmono.1.trans hmono.2).symm
      · rw [show getU 2 = u2 from rfl, show getU 0 = u0 from rfl, edgeFin_symm]; exact hmono.1.symm
      · rw [show getU 2 = u2 from rfl, show getU 1 = u1 from rfl, edgeFin_symm]; exact (hmono.1.trans hmono.2).symm
      · exact (hab rfl).elim
    have hmatch_iff : ∀ vp s φ,
        triMatchMono m hm1
          ⟨(permPat5 (perm5TriEquiv (idx, vp, s)) p).e0, (hq_valid vp s).1⟩
          ⟨(permPat5 (perm5TriEquiv (idx, vp, s)) p).e1, (hq_valid vp s).2.1⟩
          ⟨(permPat5 (perm5TriEquiv (idx, vp, s)) p).e4, (hq_valid vp s).2.2.2.2.1⟩ φ ↔
        ∀ c : Fin m, c.val < 1 → (φ * mp⁻¹) c = c := by
      intro vp s φ
      have hb := hbase vp s
      rw [hb.1, hb.2.1, hb.2.2,
        htri_eq _ _ (vp⁻¹.injective.ne (by decide)),
        htri_eq _ _ (vp⁻¹.injective.ne (by decide)),
        htri_eq _ _ (vp⁻¹.injective.ne (by decide))]
      simp only [triMatchMono, and_self]
      have hinv : mp⁻¹ ⟨0, hm1⟩ = c01 := by apply mp.injective; simp [mp, permMono_apply]
      constructor
      · intro hφ c hc
        have hc0 : c = ⟨0, hm1⟩ := Fin.ext (Nat.lt_one_iff.mp hc)
        subst hc0; rw [Equiv.Perm.mul_apply, hinv]; exact hφ
      · intro hτ; have h0 := hτ ⟨0, hm1⟩ (by simp); rwa [Equiv.Perm.mul_apply, hinv] at h0
    refine ⟨?_, ?_⟩
    · have hterm : ∀ vp s,
          v3S5One m (triMatchMono m hm1) vCutMono (permPat5 (perm5TriEquiv (idx, vp, s)) p) =
          ∑ τ : PermFix m 1,
            let sm := v3Smul hm3 false s vp (τ : Equiv.Perm (Fin m)) (f1, f2)
            vCutMono sm.1.1 sm.1.2.1 sm.1.2.2 * vCutMono sm.2.1 sm.2.2.1 sm.2.2.2 := by
        intro vp s; have hq := hq_valid vp s
        unfold v3S5One
        rw [dif_pos ⟨hq.1, hq.2.1, hq.2.2.2.2.1, hq.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1,
          hq.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1⟩]
        rw [sum_ite_permFix mp _ (hmatch_iff vp s)]
        refine Finset.sum_congr rfl fun τ _ => ?_
        have hl := v3_tri_leaf_smul hm3 p hp idx u0 u1 u2 v3 v4 htri mp τ.1 vp s 1 getU (fun _ => rfl) f1 f2 rfl rfl false τ.1 rfl
        simp only [mul_one] at hl
        have c11 := congrArg Prod.fst hl.1; have c12' := congrArg (fun x => x.2.1) hl.1; have c13 := congrArg (fun x => x.2.2) hl.1
        have c21 := congrArg Prod.fst hl.2; have c22 := congrArg (fun x => x.2.1) hl.2; have c23 := congrArg (fun x => x.2.2) hl.2
        dsimp only at c11 c12' c13 c21 c22 c23
        rw [c11, c12', c13, c21, c22, c23]
      simp_rw [hterm]
      have hR : (∑ g : GMono m,
          let sm := v3Smul hm3 false g.1 g.2.1 ↑g.2.2 (f1, f2)
          vCutMono sm.1.1 sm.1.2.1 sm.1.2.2 * vCutMono sm.2.1 sm.2.2.1 sm.2.2.2) =
          ∑ s : Equiv.Perm (Fin 2), ∑ vp : Equiv.Perm (Fin 3), ∑ τ : PermFix m 1,
            let sm := v3Smul hm3 false s vp (τ : Equiv.Perm (Fin m)) (f1, f2)
            vCutMono sm.1.1 sm.1.2.1 sm.1.2.2 * vCutMono sm.2.1 sm.2.2.1 sm.2.2.2 := by
        simp_rw [Fintype.sum_prod_type]
      rw [← hq_mono_eq f1 f2, hR]; exact Finset.sum_comm
    · have hterm : ∀ vp s,
          2 * v3D4One m (triMatchMono m hm1) vCutMono (permPat5 (perm5TriEquiv (idx, vp, s)) p) =
          2 * ∑ τ : PermFix m 1,
            let q1 := mapColor3 (τ : Equiv.Perm (Fin m)) (permCoords3 vp (if s 0 = 0 then f1 else f2))
            vCutMono q1.1 q1.2.1 q1.2.2 ^ 2 := by
        intro vp s; have hq := hq_valid vp s
        unfold v3D4One
        rw [dif_pos ⟨hq.1, hq.2.1, hq.2.2.2.2.1, hq.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1⟩]
        rw [sum_ite_permFix mp _ (hmatch_iff vp s)]
        congr 1; refine Finset.sum_congr rfl fun τ _ => ?_
        have hl := v3_tri_leaf_smul hm3 p hp idx u0 u1 u2 v3 v4 htri mp τ.1 vp s 1 getU (fun _ => rfl) f1 f2 rfl rfl false τ.1 rfl
        simp only [mul_one] at hl
        have c11 := congrArg Prod.fst hl.1; have c12' := congrArg (fun x => x.2.1) hl.1; have c13 := congrArg (fun x => x.2.2) hl.1
        dsimp only at c11 c12' c13
        rcases fin2_eq (s 0) with hs0 | hs0
        · have heq : (v3Smul hm3 false s vp τ.1 (f1, f2)).1 = mapColor3 τ.1 (permCoords3 vp f1) := by
            unfold v3Smul; simp [hs0]
          rw [c11, c12', c13]; rw [heq]; simp [hs0]
        · have heq : (v3Smul hm3 false s vp τ.1 (f1, f2)).1 = mapColor3 τ.1 (permCoords3 vp f2) := by
            unfold v3Smul; simp [hs0]
          rw [c11, c12', c13]; rw [heq]; simp [hs0]
      simp_rw [hterm]
      refine Eq.trans (Finset.sum_congr rfl fun vp _ => sum_s2_apply0 (fun j : Fin 2 =>
        2 * ∑ τ : PermFix m 1, let q1 := mapColor3 (τ : Equiv.Perm (Fin m)) (permCoords3 vp (if j = 0 then f1 else f2))
          vCutMono q1.1 q1.2.1 q1.2.2 ^ 2)) ?_
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Finset.sum_add_distrib]
      rw [← hq_mono_eq f1 f1, ← hq_mono_eq f2 f2]
      have hpair : ∀ f : V3Flag m,
          (∑ g : GMono m,
            let q := v3Smul hm3 false g.1 g.2.1 ↑g.2.2 (f, f)
            vCutMono q.1.1 q.1.2.1 q.1.2.2 * vCutMono q.2.1 q.2.2.1 q.2.2.2) =
          ∑ vp : Equiv.Perm (Fin 3), 2 * ∑ τ : PermFix m 1,
            let q1 := mapColor3 (τ : Equiv.Perm (Fin m)) (permCoords3 vp f)
            vCutMono q1.1 q1.2.1 q1.2.2 ^ 2 := by
        intro f
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun vp _ => ?_
        rw [Finset.sum_comm]
        simp_rw [sum_s2_v3Smul_diag hm3 false vp _ f vCutMono]
        simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.mul_sum]
      rw [hpair f1, hpair f2]
  · rw [if_neg hmono, if_neg hmono]
    let fU : Fin 3 → Fin 3 → Fin m := fun a b => edgeFin hm p (getU a) (getU b)
    have hfU_symm : ∀ a b, fU a b = fU b a := fun a b => edgeFin_symm hm p (getU a) (getU b)
    have hfalse : ∀ vp s φ,
        ¬ triMatchMono m hm1
          ⟨(permPat5 (perm5TriEquiv (idx, vp, s)) p).e0, (hq_valid vp s).1⟩
          ⟨(permPat5 (perm5TriEquiv (idx, vp, s)) p).e1, (hq_valid vp s).2.1⟩
          ⟨(permPat5 (perm5TriEquiv (idx, vp, s)) p).e4, (hq_valid vp s).2.2.2.2.1⟩ φ := by
      intro vp s φ htm; have hb := hbase vp s; rw [hb.1, hb.2.1, hb.2.2] at htm
      rcases htm with ⟨h0, h1, h2⟩
      exact hmono (tri_colors_mono fU hfU_symm vp (φ.injective (h0.trans h1.symm)) (φ.injective (h1.trans h2.symm)))
    refine ⟨Finset.sum_eq_zero fun vp _ => Finset.sum_eq_zero fun s _ => ?_,
            Finset.sum_eq_zero fun vp _ => Finset.sum_eq_zero fun s _ => ?_⟩
    · unfold v3S5One; split_ifs with h
      · exact Finset.sum_eq_zero fun φ _ => if_neg (hfalse vp s φ)
      · rfl
    · unfold v3D4One; split_ifs with h
      · simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
        exact Finset.sum_eq_zero fun φ _ => if_neg (hfalse vp s φ)
      · rfl

private lemma evalV3_bi_idx {m : ℕ} (hm3 : 3 ≤ m)
    (vCutBi : Fin m → Fin m → Fin m → ℤ) (q_bi : V3Flag m → V3Flag m → ℤ)
    (hq_bi_eq : ∀ x0 y0 : V3Flag m,
      (∑ g : GBi m,
        let q := v3Smul hm3 false g.1 (perm3Of2 g.2.1) g.2.2.1 (x0, y0)
        vCutBi q.1.1 q.1.2.1 q.1.2.2 * vCutBi q.2.1 q.2.2.1 q.2.2.2) = q_bi x0 y0)
    (p : Pat5) (hp : p.Valid m) (idx : Fin 10) :
    let hm : 0 < m := by omega
    let (u0, u1, u2, v3, v4) := triGet idx
    let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
    let bS5 := if ¬ (c01 = c02 ∧ c02 = c12) ∧ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
      let (x0, x1, x2, ceq, cdiff) :=
        if c01 = c02 then (u1, u2, u0, c01, c12)
        else if c01 = c12 then (u0, u2, u1, c01, c02)
        else (u0, u1, u2, c02, c01)
      let mp := permBi (by omega) ceq cdiff
      q_bi (mp (edgeFin hm p v3 x0), mp (edgeFin hm p v3 x1), mp (edgeFin hm p v3 x2))
           (mp (edgeFin hm p v4 x0), mp (edgeFin hm p v4 x1), mp (edgeFin hm p v4 x2))
      else 0
    let bD4 := if ¬ (c01 = c02 ∧ c02 = c12) ∧ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
      let (x0, x1, x2, ceq, cdiff) :=
        if c01 = c02 then (u1, u2, u0, c01, c12)
        else if c01 = c12 then (u0, u2, u1, c01, c02)
        else (u0, u1, u2, c02, c01)
      let mp := permBi (by omega) ceq cdiff
      let f1 := (mp (edgeFin hm p v3 x0), mp (edgeFin hm p v3 x1), mp (edgeFin hm p v3 x2))
      let f2 := (mp (edgeFin hm p v4 x0), mp (edgeFin hm p v4 x1), mp (edgeFin hm p v4 x2))
      q_bi f1 f1 + q_bi f2 f2
      else 0
    (∑ vp : Equiv.Perm (Fin 3), ∑ s : Equiv.Perm (Fin 2),
      v3S5One m (triMatchBi m (by omega)) vCutBi (permPat5 (perm5TriEquiv (idx, vp, s)) p)) = bS5 ∧
    (∑ vp : Equiv.Perm (Fin 3), ∑ s : Equiv.Perm (Fin 2),
      2 * v3D4One m (triMatchBi m (by omega)) vCutBi (permPat5 (perm5TriEquiv (idx, vp, s)) p)) = bD4 := by
  intro hm
  have hm2 : 2 ≤ m := by omega
  rcases htri : triGet idx with ⟨u0, u1, u2, v3, v4⟩
  dsimp only
  let getU (i : Fin 3) : Fin 5 := match i with | 0 => u0 | 1 => u1 | 2 => u2
  let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
  have hq_valid : ∀ vp s, (permPat5 (perm5TriEquiv (idx, vp, s)) p).Valid m := fun _ _ => permPat5_valid _ hp
  have hbase : ∀ vp s,
      let q := permPat5 (perm5TriEquiv (idx, vp, s)) p
      have hq := hq_valid vp s
      (⟨q.e0, hq.1⟩ : Fin m) = edgeFin hm p (getU (vp⁻¹ 0)) (getU (vp⁻¹ 1)) ∧
      (⟨q.e1, hq.2.1⟩ : Fin m) = edgeFin hm p (getU (vp⁻¹ 0)) (getU (vp⁻¹ 2)) ∧
      (⟨q.e4, hq.2.2.2.2.1⟩ : Fin m) = edgeFin hm p (getU (vp⁻¹ 1)) (getU (vp⁻¹ 2)) := by
    intro vp s; have hq := hq_valid vp s
    exact ⟨(v3_pi_val hm p idx vp s 0 1 (by decide) hq.1).trans (by simp [perm5TriFn, htri, getU]),
           (v3_pi_val hm p idx vp s 0 2 (by decide) hq.2.1).trans (by simp [perm5TriFn, htri, getU]),
           (v3_pi_val hm p idx vp s 1 2 (by decide) hq.2.2.2.2.1).trans (by simp [perm5TriFn, htri, getU])⟩
  by_cases hbi : ¬ (c01 = c02 ∧ c02 = c12) ∧ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12)
  · rw [if_pos hbi, if_pos hbi]
    let α : Equiv.Perm (Fin 3) :=
      if c01 = c02 then Equiv.swap 0 1 * Equiv.swap 1 2
      else if c01 = c12 then Equiv.swap 1 2
      else 1
    let t5 :=
      if c01 = c02 then (u1, u2, u0, c01, c12)
      else if c01 = c12 then (u0, u2, u1, c01, c02)
      else (u0, u1, u2, c02, c01)
    let x0 := t5.1; let x1 := t5.2.1; let x2 := t5.2.2.1
    let ceq := t5.2.2.2.1; let cdiff := t5.2.2.2.2
    let getX (i : Fin 3) : Fin 5 := match i with | 0 => x0 | 1 => x1 | 2 => x2
    have hgetX : ∀ i : Fin 3, getX i = getU (α i) := by
      intro i
      by_cases h1 : c01 = c02
      · dsimp only [getX, α, t5, x0, x1, x2]; rw [if_pos h1, if_pos h1]
        fin_cases i <;> rfl
      · by_cases h2 : c01 = c12
        · dsimp only [getX, α, t5, x0, x1, x2]
          rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]
          fin_cases i <;> rfl
        · dsimp only [getX, α, t5, x0, x1, x2]
          rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2]
          fin_cases i <;> rfl
    have hne : ceq ≠ cdiff := by
      by_cases h1 : c01 = c02
      · dsimp only [ceq, cdiff, t5]; rw [if_pos h1]
        intro heq; exact hbi.1 ⟨h1, h1.symm.trans heq⟩
      · by_cases h2 : c01 = c12
        · dsimp only [ceq, cdiff, t5]; rw [if_neg h1, if_pos h2]; exact h1
        · dsimp only [ceq, cdiff, t5]; rw [if_neg h1, if_neg h2]
          intro heq; exact h2 (heq.symm.trans ((hbi.2.resolve_left h1).resolve_left h2))
    have hx_edges : edgeFin hm p x0 x1 = cdiff ∧ edgeFin hm p x0 x2 = ceq ∧ edgeFin hm p x1 x2 = ceq := by
      by_cases h1 : c01 = c02
      · dsimp only [x0, x1, x2, ceq, cdiff, t5]
        rw [if_pos h1]
        exact ⟨rfl, edgeFin_symm hm p u1 u0, (edgeFin_symm hm p u2 u0).trans h1.symm⟩
      · by_cases h2 : c01 = c12
        · dsimp only [x0, x1, x2, ceq, cdiff, t5]
          rw [if_neg h1, if_pos h2]
          exact ⟨rfl, rfl, (edgeFin_symm hm p u2 u1).trans h2.symm⟩
        · have h3 : c02 = c12 := (hbi.2.resolve_left h1).resolve_left h2
          dsimp only [x0, x1, x2, ceq, cdiff, t5]
          rw [if_neg h1, if_neg h2]
          exact ⟨rfl, rfl, h3.symm⟩
    let fX : Fin 3 → Fin 3 → Fin m := fun a b => edgeFin hm p (getX a) (getX b)
    have hfX_symm : ∀ a b, fX a b = fX b a := fun a b => edgeFin_symm hm p (getX a) (getX b)
    have hfX_diff : fX 0 1 ≠ fX 0 2 := by rw [show fX 0 1 = cdiff from hx_edges.1, show fX 0 2 = ceq from hx_edges.2.1]; exact hne.symm
    have hfX_eq : fX 0 2 = fX 1 2 := by rw [show fX 0 2 = ceq from hx_edges.2.1, show fX 1 2 = ceq from hx_edges.2.2]
    let mp := permBi hm2 ceq cdiff
    let f1 : V3Flag m := (mp (edgeFin hm p v3 x0), mp (edgeFin hm p v3 x1), mp (edgeFin hm p v3 x2))
    let f2 : V3Flag m := (mp (edgeFin hm p v4 x0), mp (edgeFin hm p v4 x1), mp (edgeFin hm p v4 x2))
    have hvp'_neq2 : ∀ vp' : Equiv.Perm (Fin 3), vp' 2 ≠ 2 → ∀ s φ,
        ¬ triMatchBi m hm2
          ⟨(permPat5 (perm5TriEquiv (idx, vp' * α⁻¹, s)) p).e0, (hq_valid (vp' * α⁻¹) s).1⟩
          ⟨(permPat5 (perm5TriEquiv (idx, vp' * α⁻¹, s)) p).e1, (hq_valid (vp' * α⁻¹) s).2.1⟩
          ⟨(permPat5 (perm5TriEquiv (idx, vp' * α⁻¹, s)) p).e4, (hq_valid (vp' * α⁻¹) s).2.2.2.2.1⟩ φ := by
      intro vp' h2 s φ htm
      have hb := hbase (vp' * α⁻¹) s; rw [hb.1, hb.2.1, hb.2.2] at htm
      have hU_eq : ∀ k : Fin 3, getU ((vp' * α⁻¹)⁻¹ k) = getX (vp'⁻¹ k) := by
        intro k; rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, hgetX]
      rw [hU_eq 0, hU_eq 1, hU_eq 2] at htm
      exact tri_bi_neq2_contra fX hfX_symm hfX_diff hfX_eq vp' h2 (φ.injective (htm.2.1.trans htm.2.2.symm))
    have hmatch_iff : ∀ (s2 : Equiv.Perm (Fin 2)) s φ,
        triMatchBi m hm2
          ⟨(permPat5 (perm5TriEquiv (idx, perm3Of2 s2 * α⁻¹, s)) p).e0, (hq_valid (perm3Of2 s2 * α⁻¹) s).1⟩
          ⟨(permPat5 (perm5TriEquiv (idx, perm3Of2 s2 * α⁻¹, s)) p).e1, (hq_valid (perm3Of2 s2 * α⁻¹) s).2.1⟩
          ⟨(permPat5 (perm5TriEquiv (idx, perm3Of2 s2 * α⁻¹, s)) p).e4, (hq_valid (perm3Of2 s2 * α⁻¹) s).2.2.2.2.1⟩ φ ↔
        ∀ c : Fin m, c.val < 2 → (φ * mp⁻¹) c = c := by
      intro s2 s φ
      have hb := hbase (perm3Of2 s2 * α⁻¹) s
      have hU_eq : ∀ k : Fin 3, getU ((perm3Of2 s2 * α⁻¹)⁻¹ k) = getX ((perm3Of2 s2)⁻¹ k) := by
        intro k; rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, hgetX]
      have hs2_cases : s2 = 1 ∨ s2 = Equiv.swap 0 1 := by
        have h := mem_s2Perms s2; simp only [s2Perms, List.mem_cons, List.not_mem_nil, or_false] at h; exact h
      have h_e0' : edgeFin hm p (getX ((perm3Of2 s2)⁻¹ 0)) (getX ((perm3Of2 s2)⁻¹ 1)) = cdiff := by
        rcases hs2_cases with rfl | rfl
        · simp [perm3Of2_one, getX, hx_edges.1]
        · simp [perm3Of2, getX, edgeFin_symm hm p x1 x0, hx_edges.1]
      have h_e1' : edgeFin hm p (getX ((perm3Of2 s2)⁻¹ 0)) (getX ((perm3Of2 s2)⁻¹ 2)) = ceq := by
        rcases hs2_cases with rfl | rfl
        · simp [perm3Of2_one, getX, hx_edges.2.1]
        · have hi0 : (perm3Of2 (Equiv.swap 0 1))⁻¹ 0 = 1 := by decide
          have hi2 : (perm3Of2 (Equiv.swap 0 1))⁻¹ 2 = 2 := by decide
          simp [hi0, hi2, getX, hx_edges.2.2]
      have h_e4' : edgeFin hm p (getX ((perm3Of2 s2)⁻¹ 1)) (getX ((perm3Of2 s2)⁻¹ 2)) = ceq := by
        rcases hs2_cases with rfl | rfl
        · simp [perm3Of2_one, getX, hx_edges.2.2]
        · have hi1 : (perm3Of2 (Equiv.swap 0 1))⁻¹ 1 = 0 := by decide
          have hi2 : (perm3Of2 (Equiv.swap 0 1))⁻¹ 2 = 2 := by decide
          simp [hi1, hi2, getX, hx_edges.2.1]
      rw [hb.1, hb.2.1, hb.2.2, hU_eq 0, hU_eq 1, hU_eq 2, h_e0', h_e1', h_e4']
      simp only [triMatchBi, and_self]
      have hmp := permBi_apply hm2 ceq cdiff hne
      have hinv0 : mp⁻¹ ⟨0, by omega⟩ = ceq := by apply mp.injective; simp [mp, hmp.1]
      have hinv1 : mp⁻¹ ⟨1, by omega⟩ = cdiff := by apply mp.injective; simp [mp, hmp.2]
      constructor
      · rintro ⟨hcd, hcd'⟩ c hc
        have hc_lt : c.val < 2 := hc
        by_cases h0 : c.val = 0
        · have hc0 : c = ⟨0, by omega⟩ := Fin.ext h0
          rw [hc0, Equiv.Perm.mul_apply, hinv0]; exact hcd'
        · have hcval : c.val = 1 := by omega
          have hc1 : c = ⟨1, by omega⟩ := Fin.ext hcval
          rw [hc1, Equiv.Perm.mul_apply, hinv1]; exact hcd
      · intro hτ
        refine ⟨?_, ?_⟩
        · have h1 := hτ ⟨1, by omega⟩ (by simp); rwa [Equiv.Perm.mul_apply, hinv1] at h1
        · have h0 := hτ ⟨0, by omega⟩ (by simp); rwa [Equiv.Perm.mul_apply, hinv0] at h0
    have hf1_eq : f1 = (mp (edgeFin hm p v3 (getX 0)), mp (edgeFin hm p v3 (getX 1)), mp (edgeFin hm p v3 (getX 2))) := rfl
    have hf2_eq : f2 = (mp (edgeFin hm p v4 (getX 0)), mp (edgeFin hm p v4 (getX 1)), mp (edgeFin hm p v4 (getX 2))) := rfl
    refine ⟨?_, ?_⟩
    · rw [← Fintype.sum_equiv (Equiv.mulRight α⁻¹)
          (fun vp' => ∑ s : Equiv.Perm (Fin 2), v3S5One m (triMatchBi m hm2) vCutBi
            (permPat5 (perm5TriEquiv (idx, vp' * α⁻¹, s)) p))
          (fun vp => ∑ s : Equiv.Perm (Fin 2), v3S5One m (triMatchBi m hm2) vCutBi
            (permPat5 (perm5TriEquiv (idx, vp, s)) p))
          (fun _ => rfl)]
      rw [sum_perm3_of_fix2]
      · have hterm : ∀ s2 s,
            v3S5One m (triMatchBi m hm2) vCutBi (permPat5 (perm5TriEquiv (idx, perm3Of2 s2 * α⁻¹, s)) p) =
            ∑ τ : PermFix m 2,
              let sm := v3Smul hm3 false s (perm3Of2 s2) (τ : Equiv.Perm (Fin m)) (f1, f2)
              vCutBi sm.1.1 sm.1.2.1 sm.1.2.2 * vCutBi sm.2.1 sm.2.2.1 sm.2.2.2 := by
          intro s2 s; have hq := hq_valid (perm3Of2 s2 * α⁻¹) s
          unfold v3S5One
          rw [dif_pos ⟨hq.1, hq.2.1, hq.2.2.2.2.1, hq.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1,
            hq.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1⟩]
          rw [sum_ite_permFix mp _ (hmatch_iff s2 s)]
          refine Finset.sum_congr rfl fun τ _ => ?_
          have hl := v3_tri_leaf_smul hm3 p hp idx u0 u1 u2 v3 v4 htri mp τ.1 (perm3Of2 s2 * α⁻¹) s α getX hgetX f1 f2 hf1_eq hf2_eq false τ.1 rfl
          simp only [mul_assoc, inv_mul_cancel, mul_one] at hl
          have c11 := congrArg Prod.fst hl.1; have c12' := congrArg (fun x => x.2.1) hl.1; have c13 := congrArg (fun x => x.2.2) hl.1
          have c21 := congrArg Prod.fst hl.2; have c22 := congrArg (fun x => x.2.1) hl.2; have c23 := congrArg (fun x => x.2.2) hl.2
          dsimp only at c11 c12' c13 c21 c22 c23
          rw [c11, c12', c13, c21, c22, c23]
        simp_rw [hterm]
        have hR : (∑ g : GBi m,
            let sm := v3Smul hm3 false g.1 (perm3Of2 g.2.1) ↑g.2.2 (f1, f2)
            vCutBi sm.1.1 sm.1.2.1 sm.1.2.2 * vCutBi sm.2.1 sm.2.2.1 sm.2.2.2) =
            ∑ s : Equiv.Perm (Fin 2), ∑ s2 : Equiv.Perm (Fin 2), ∑ τ : PermFix m 2,
              let sm := v3Smul hm3 false s (perm3Of2 s2) (τ : Equiv.Perm (Fin m)) (f1, f2)
              vCutBi sm.1.1 sm.1.2.1 sm.1.2.2 * vCutBi sm.2.1 sm.2.2.1 sm.2.2.2 := by
          simp_rw [Fintype.sum_prod_type]
        rw [← hq_bi_eq f1 f2, hR]; exact Finset.sum_comm
      · intro vp' h2; refine Finset.sum_eq_zero fun s _ => ?_
        unfold v3S5One; split_ifs with h
        · exact Finset.sum_eq_zero fun φ _ => if_neg (hvp'_neq2 vp' h2 s φ)
        · rfl
    · rw [← Fintype.sum_equiv (Equiv.mulRight α⁻¹)
          (fun vp' => ∑ s : Equiv.Perm (Fin 2), 2 * v3D4One m (triMatchBi m hm2) vCutBi
            (permPat5 (perm5TriEquiv (idx, vp' * α⁻¹, s)) p))
          (fun vp => ∑ s : Equiv.Perm (Fin 2), 2 * v3D4One m (triMatchBi m hm2) vCutBi
            (permPat5 (perm5TriEquiv (idx, vp, s)) p))
          (fun _ => rfl)]
      rw [sum_perm3_of_fix2]
      · have hterm : ∀ s2 s,
            2 * v3D4One m (triMatchBi m hm2) vCutBi (permPat5 (perm5TriEquiv (idx, perm3Of2 s2 * α⁻¹, s)) p) =
            2 * ∑ τ : PermFix m 2,
              let q1 := mapColor3 (τ : Equiv.Perm (Fin m)) (permCoords3 (perm3Of2 s2) (if s 0 = 0 then f1 else f2))
              vCutBi q1.1 q1.2.1 q1.2.2 ^ 2 := by
          intro s2 s; have hq := hq_valid (perm3Of2 s2 * α⁻¹) s
          unfold v3D4One
          rw [dif_pos ⟨hq.1, hq.2.1, hq.2.2.2.2.1, hq.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1⟩]
          rw [sum_ite_permFix mp _ (hmatch_iff s2 s)]
          congr 1; refine Finset.sum_congr rfl fun τ _ => ?_
          have hl := v3_tri_leaf_smul hm3 p hp idx u0 u1 u2 v3 v4 htri mp τ.1 (perm3Of2 s2 * α⁻¹) s α getX hgetX f1 f2 hf1_eq hf2_eq false τ.1 rfl
          simp only [mul_assoc, inv_mul_cancel, mul_one] at hl
          have c11 := congrArg Prod.fst hl.1; have c12' := congrArg (fun x => x.2.1) hl.1; have c13 := congrArg (fun x => x.2.2) hl.1
          dsimp only at c11 c12' c13
          rcases fin2_eq (s 0) with hs0 | hs0
          · have heq : (v3Smul hm3 false s (perm3Of2 s2) τ.1 (f1, f2)).1 = mapColor3 τ.1 (permCoords3 (perm3Of2 s2) f1) := by
              unfold v3Smul; simp [hs0]
            rw [c11, c12', c13]; rw [heq]; simp [hs0]
          · have heq : (v3Smul hm3 false s (perm3Of2 s2) τ.1 (f1, f2)).1 = mapColor3 τ.1 (permCoords3 (perm3Of2 s2) f2) := by
              unfold v3Smul; simp [hs0]
            rw [c11, c12', c13]; rw [heq]; simp [hs0]
        simp_rw [hterm]
        refine Eq.trans (Finset.sum_congr rfl fun s2 _ => sum_s2_apply0 (fun j : Fin 2 =>
          2 * ∑ τ : PermFix m 2, let q1 := mapColor3 (τ : Equiv.Perm (Fin m)) (permCoords3 (perm3Of2 s2) (if j = 0 then f1 else f2))
            vCutBi q1.1 q1.2.1 q1.2.2 ^ 2)) ?_
        simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Finset.sum_add_distrib]
        rw [← hq_bi_eq f1 f1, ← hq_bi_eq f2 f2]
        have hpair : ∀ f : V3Flag m,
            (∑ g : GBi m,
              let q := v3Smul hm3 false g.1 (perm3Of2 g.2.1) ↑g.2.2 (f, f)
              vCutBi q.1.1 q.1.2.1 q.1.2.2 * vCutBi q.2.1 q.2.2.1 q.2.2.2) =
            ∑ s2 : Equiv.Perm (Fin 2), 2 * ∑ τ : PermFix m 2,
              let q1 := mapColor3 (τ : Equiv.Perm (Fin m)) (permCoords3 (perm3Of2 s2) f)
              vCutBi q1.1 q1.2.1 q1.2.2 ^ 2 := by
          intro f
          simp_rw [Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s2 _ => ?_
          rw [Finset.sum_comm]
          simp_rw [sum_s2_v3Smul_diag hm3 false (perm3Of2 s2) _ f vCutBi]
          simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.mul_sum]
        rw [hpair f1, hpair f2]
      · intro vp' h2; refine Finset.sum_eq_zero fun s _ => ?_
        unfold v3D4One; split_ifs with h
        · simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
          exact Finset.sum_eq_zero fun φ _ => if_neg (hvp'_neq2 vp' h2 s φ)
        · rfl
  · rw [if_neg hbi, if_neg hbi]
    let fU : Fin 3 → Fin 3 → Fin m := fun a b => edgeFin hm p (getU a) (getU b)
    have hfU_symm : ∀ a b, fU a b = fU b a := fun a b => edgeFin_symm hm p (getU a) (getU b)
    have hfalse : ∀ vp s φ,
        ¬ triMatchBi m hm2
          ⟨(permPat5 (perm5TriEquiv (idx, vp, s)) p).e0, (hq_valid vp s).1⟩
          ⟨(permPat5 (perm5TriEquiv (idx, vp, s)) p).e1, (hq_valid vp s).2.1⟩
          ⟨(permPat5 (perm5TriEquiv (idx, vp, s)) p).e4, (hq_valid vp s).2.2.2.2.1⟩ φ := by
      intro vp s φ htm; have hb := hbase vp s; rw [hb.1, hb.2.1, hb.2.2] at htm
      rcases htm with ⟨h0, h1, h2⟩
      have h01' : φ (fU (vp⁻¹ 0) (vp⁻¹ 1)) ≠ φ (fU (vp⁻¹ 0) (vp⁻¹ 2)) := by
        rw [h0, h1]; simp [Fin.ext_iff]
      have hne' : fU (vp⁻¹ 0) (vp⁻¹ 1) ≠ fU (vp⁻¹ 0) (vp⁻¹ 2) := fun heq => h01' (congrArg φ heq)
      have heq' : fU (vp⁻¹ 0) (vp⁻¹ 2) = fU (vp⁻¹ 1) (vp⁻¹ 2) := φ.injective (h1.trans h2.symm)
      exact hbi (tri_colors_bi_iff fU hfU_symm vp hne' heq')
    refine ⟨Finset.sum_eq_zero fun vp _ => Finset.sum_eq_zero fun s _ => ?_,
            Finset.sum_eq_zero fun vp _ => Finset.sum_eq_zero fun s _ => ?_⟩
    · unfold v3S5One; split_ifs with h
      · exact Finset.sum_eq_zero fun φ _ => if_neg (hfalse vp s φ)
      · rfl
    · unfold v3D4One; split_ifs with h
      · simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
        exact Finset.sum_eq_zero fun φ _ => if_neg (hfalse vp s φ)
      · rfl

private lemma evalV3_rain_idx {m : ℕ} (hm3 : 3 ≤ m)
    (vCutRain : Fin m → Fin m → Fin m → ℤ) (q_rain : V3Flag m → V3Flag m → ℤ)
    (hq_rain_eq : ∀ x0 y0 : V3Flag m,
      (∑ g : GRain m,
        let q := v3Smul hm3 true g.1 g.2.1 g.2.2.1 (x0, y0)
        vCutRain q.1.1 q.1.2.1 q.1.2.2 * vCutRain q.2.1 q.2.2.1 q.2.2.2) = q_rain x0 y0)
    (p : Pat5) (hp : p.Valid m) (idx : Fin 10) :
    let hm : 0 < m := by omega
    let (u0, u1, u2, v3, v4) := triGet idx
    let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
    let rS5 := if ¬ (c01 = c02 ∧ c02 = c12) ∧ ¬ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
      let mp := permRain hm3 c01 c02 c12
      q_rain (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
             (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
      else 0
    let rD4 := if ¬ (c01 = c02 ∧ c02 = c12) ∧ ¬ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
      let mp := permRain hm3 c01 c02 c12
      let f1 := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
      let f2 := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
      q_rain f1 f1 + q_rain f2 f2
      else 0
    (∑ vp : Equiv.Perm (Fin 3), ∑ s : Equiv.Perm (Fin 2),
      v3S5One m (triMatchRain m hm3) vCutRain (permPat5 (perm5TriEquiv (idx, vp, s)) p)) = rS5 ∧
    (∑ vp : Equiv.Perm (Fin 3), ∑ s : Equiv.Perm (Fin 2),
      2 * v3D4One m (triMatchRain m hm3) vCutRain (permPat5 (perm5TriEquiv (idx, vp, s)) p)) = rD4 := by
  intro hm
  rcases htri : triGet idx with ⟨u0, u1, u2, v3, v4⟩
  dsimp only
  let getU (i : Fin 3) : Fin 5 := match i with | 0 => u0 | 1 => u1 | 2 => u2
  let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
  have hq_valid : ∀ vp s, (permPat5 (perm5TriEquiv (idx, vp, s)) p).Valid m := fun _ _ => permPat5_valid _ hp
  have hbase : ∀ vp s,
      let q := permPat5 (perm5TriEquiv (idx, vp, s)) p
      have hq := hq_valid vp s
      (⟨q.e0, hq.1⟩ : Fin m) = edgeFin hm p (getU (vp⁻¹ 0)) (getU (vp⁻¹ 1)) ∧
      (⟨q.e1, hq.2.1⟩ : Fin m) = edgeFin hm p (getU (vp⁻¹ 0)) (getU (vp⁻¹ 2)) ∧
      (⟨q.e4, hq.2.2.2.2.1⟩ : Fin m) = edgeFin hm p (getU (vp⁻¹ 1)) (getU (vp⁻¹ 2)) := by
    intro vp s; have hq := hq_valid vp s
    exact ⟨(v3_pi_val hm p idx vp s 0 1 (by decide) hq.1).trans (by simp [perm5TriFn, htri, getU]),
           (v3_pi_val hm p idx vp s 0 2 (by decide) hq.2.1).trans (by simp [perm5TriFn, htri, getU]),
           (v3_pi_val hm p idx vp s 1 2 (by decide) hq.2.2.2.2.1).trans (by simp [perm5TriFn, htri, getU])⟩
  by_cases hrain : ¬ (c01 = c02 ∧ c02 = c12) ∧ ¬ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12)
  · rw [if_pos hrain, if_pos hrain]
    have h01 : c01 ≠ c02 := fun h => hrain.2 (Or.inl h)
    have h02 : c01 ≠ c12 := fun h => hrain.2 (Or.inr (Or.inl h))
    have h12 : c02 ≠ c12 := fun h => hrain.2 (Or.inr (Or.inr h))
    let mp := permRain hm3 c01 c02 c12
    let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
    let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
    have hmp_app := permRain_apply hm3 c01 c02 c12 h01 h02 h12
    have htri_mp : ∀ a b : Fin 3, a ≠ b →
        mp (edgeFin hm p (getU a) (getU b)) = ⟨(triEdgeIdx a b).val, lt_of_lt_of_le (Fin.isLt _) hm3⟩ := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · exact hmp_app.1
      · exact hmp_app.2.1
      · rw [show getU 1 = u1 from rfl, show getU 0 = u0 from rfl, edgeFin_symm]; exact hmp_app.1
      · exact (hab rfl).elim
      · exact hmp_app.2.2
      · rw [show getU 2 = u2 from rfl, show getU 0 = u0 from rfl, edgeFin_symm]; exact hmp_app.2.1
      · rw [show getU 2 = u2 from rfl, show getU 1 = u1 from rfl, edgeFin_symm]; exact hmp_app.2.2
      · exact (hab rfl).elim
    have hext_app : ∀ (vp : Equiv.Perm (Fin 3)) (a b : Fin 3) (hab : a ≠ b) (k : Fin 3),
        edgePerm3 vp (triEdgeIdx a b) = k →
        extend3 hm3 (edgePerm3 vp) (mp (edgeFin hm p (getU a) (getU b))) = ⟨k.val, lt_of_lt_of_le k.isLt hm3⟩ := by
      intro vp a b hab k hk
      rw [htri_mp a b hab]
      simp [extend3, hk]
    have hmatch_iff : ∀ vp s φ,
        triMatchRain m hm3
          ⟨(permPat5 (perm5TriEquiv (idx, vp, s)) p).e0, (hq_valid vp s).1⟩
          ⟨(permPat5 (perm5TriEquiv (idx, vp, s)) p).e1, (hq_valid vp s).2.1⟩
          ⟨(permPat5 (perm5TriEquiv (idx, vp, s)) p).e4, (hq_valid vp s).2.2.2.2.1⟩ φ ↔
        ∀ c : Fin m, c.val < 3 → (φ * (extend3 hm3 (edgePerm3 vp) * mp)⁻¹) c = c := by
      intro vp s φ
      have hb := hbase vp s; rw [hb.1, hb.2.1, hb.2.2]
      let ψ := extend3 hm3 (edgePerm3 vp) * mp
      have hrep := rain_edgePerm3_inv vp
      have hψ0 : ψ (edgeFin hm p (getU (vp⁻¹ 0)) (getU (vp⁻¹ 1))) = ⟨0, by omega⟩ :=
        hext_app vp _ _ (vp⁻¹.injective.ne (by decide)) 0 hrep.1
      have hψ1 : ψ (edgeFin hm p (getU (vp⁻¹ 0)) (getU (vp⁻¹ 2))) = ⟨1, by omega⟩ :=
        hext_app vp _ _ (vp⁻¹.injective.ne (by decide)) 1 hrep.2.1
      have hψ2 : ψ (edgeFin hm p (getU (vp⁻¹ 1)) (getU (vp⁻¹ 2))) = ⟨2, by omega⟩ :=
        hext_app vp _ _ (vp⁻¹.injective.ne (by decide)) 2 hrep.2.2
      have hi0 : ψ⁻¹ ⟨0, by omega⟩ = edgeFin hm p (getU (vp⁻¹ 0)) (getU (vp⁻¹ 1)) := by apply ψ.injective; simpa using hψ0.symm
      have hi1 : ψ⁻¹ ⟨1, by omega⟩ = edgeFin hm p (getU (vp⁻¹ 0)) (getU (vp⁻¹ 2)) := by apply ψ.injective; simpa using hψ1.symm
      have hi2 : ψ⁻¹ ⟨2, by omega⟩ = edgeFin hm p (getU (vp⁻¹ 1)) (getU (vp⁻¹ 2)) := by apply ψ.injective; simpa using hψ2.symm
      constructor
      · intro htm c hc
        have hc_lt : c.val < 3 := hc
        by_cases h0 : c.val = 0
        · have hc0 : c = ⟨0, by omega⟩ := Fin.ext h0
          rw [hc0, Equiv.Perm.mul_apply, hi0]; exact htm.1
        · by_cases h1 : c.val = 1
          · have hc1 : c = ⟨1, by omega⟩ := Fin.ext h1
            rw [hc1, Equiv.Perm.mul_apply, hi1]; exact htm.2.1
          · have hcval : c.val = 2 := by omega
            have hc2 : c = ⟨2, by omega⟩ := Fin.ext hcval
            rw [hc2, Equiv.Perm.mul_apply, hi2]; exact htm.2.2
      · intro hτ; refine ⟨?_, ?_, ?_⟩
        · have h := hτ ⟨0, by omega⟩ (by simp); rwa [Equiv.Perm.mul_apply, hi0] at h
        · have h := hτ ⟨1, by omega⟩ (by simp); rwa [Equiv.Perm.mul_apply, hi1] at h
        · have h := hτ ⟨2, by omega⟩ (by simp); rwa [Equiv.Perm.mul_apply, hi2] at h
    refine ⟨?_, ?_⟩
    · have hterm : ∀ vp s,
          v3S5One m (triMatchRain m hm3) vCutRain (permPat5 (perm5TriEquiv (idx, vp, s)) p) =
          ∑ τ : PermFix m 3,
            let sm := v3Smul hm3 true s vp (τ : Equiv.Perm (Fin m)) (f1, f2)
            vCutRain sm.1.1 sm.1.2.1 sm.1.2.2 * vCutRain sm.2.1 sm.2.2.1 sm.2.2.2 := by
        intro vp s; have hq := hq_valid vp s
        unfold v3S5One
        rw [dif_pos ⟨hq.1, hq.2.1, hq.2.2.2.2.1, hq.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1,
          hq.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1⟩]
        rw [sum_ite_permFix (extend3 hm3 (edgePerm3 vp) * mp) _ (hmatch_iff vp s)]
        refine Finset.sum_congr rfl fun τ _ => ?_
        have hl := v3_tri_leaf_smul hm3 p hp idx u0 u1 u2 v3 v4 htri mp τ.1 vp s 1 getU (fun _ => rfl) f1 f2 rfl rfl true
          (τ.1 * extend3 hm3 (edgePerm3 vp)) rfl
        simp only [mul_one] at hl
        have h1' := congrArg Prod.fst hl.1; have h12 := congrArg (fun x => x.2.1) hl.1; have h13 := congrArg (fun x => x.2.2) hl.1
        have h2' := congrArg Prod.fst hl.2; have h22 := congrArg (fun x => x.2.1) hl.2; have h23 := congrArg (fun x => x.2.2) hl.2
        dsimp only at h1' h12 h13 h2' h22 h23
        simp only [mul_assoc] at h1' h12 h13 h2' h22 h23 ⊢
        rw [h1', h12, h13, h2', h22, h23]
      simp_rw [hterm]
      have hR : (∑ g : GRain m,
          let sm := v3Smul hm3 true g.1 g.2.1 ↑g.2.2 (f1, f2)
          vCutRain sm.1.1 sm.1.2.1 sm.1.2.2 * vCutRain sm.2.1 sm.2.2.1 sm.2.2.2) =
          ∑ s : Equiv.Perm (Fin 2), ∑ vp : Equiv.Perm (Fin 3), ∑ τ : PermFix m 3,
            let sm := v3Smul hm3 true s vp (τ : Equiv.Perm (Fin m)) (f1, f2)
            vCutRain sm.1.1 sm.1.2.1 sm.1.2.2 * vCutRain sm.2.1 sm.2.2.1 sm.2.2.2 := by
        simp_rw [Fintype.sum_prod_type]
      rw [← hq_rain_eq f1 f2, hR]; exact Finset.sum_comm
    · have hterm : ∀ vp s,
          2 * v3D4One m (triMatchRain m hm3) vCutRain (permPat5 (perm5TriEquiv (idx, vp, s)) p) =
          2 * ∑ τ : PermFix m 3,
            let q1 := mapColor3 ((τ : Equiv.Perm (Fin m)) * extend3 hm3 (edgePerm3 vp)) (permCoords3 vp (if s 0 = 0 then f1 else f2))
            vCutRain q1.1 q1.2.1 q1.2.2 ^ 2 := by
        intro vp s; have hq := hq_valid vp s
        unfold v3D4One
        rw [dif_pos ⟨hq.1, hq.2.1, hq.2.2.2.2.1, hq.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1⟩]
        rw [sum_ite_permFix (extend3 hm3 (edgePerm3 vp) * mp) _ (hmatch_iff vp s)]
        congr 1; refine Finset.sum_congr rfl fun τ _ => ?_
        have hl := v3_tri_leaf_smul hm3 p hp idx u0 u1 u2 v3 v4 htri mp τ.1 vp s 1 getU (fun _ => rfl) f1 f2 rfl rfl true
          (τ.1 * extend3 hm3 (edgePerm3 vp)) rfl
        simp only [mul_one] at hl
        have c11 := congrArg Prod.fst hl.1; have c12' := congrArg (fun x => x.2.1) hl.1; have c13 := congrArg (fun x => x.2.2) hl.1
        dsimp only at c11 c12' c13
        simp only [mul_assoc] at c11 c12' c13 ⊢
        rcases fin2_eq (s 0) with hs0 | hs0
        · have heq : (v3Smul hm3 true s vp τ.1 (f1, f2)).1 =
              mapColor3 (τ.1 * extend3 hm3 (edgePerm3 vp)) (permCoords3 vp f1) := by unfold v3Smul; simp [hs0]
          rw [c11, c12', c13]; rw [heq]; simp [hs0]
        · have heq : (v3Smul hm3 true s vp τ.1 (f1, f2)).1 =
              mapColor3 (τ.1 * extend3 hm3 (edgePerm3 vp)) (permCoords3 vp f2) := by unfold v3Smul; simp [hs0]
          rw [c11, c12', c13]; rw [heq]; simp [hs0]
      simp_rw [hterm]
      refine Eq.trans (Finset.sum_congr rfl fun vp _ => sum_s2_apply0 (fun j : Fin 2 =>
        2 * ∑ τ : PermFix m 3, let q1 := mapColor3 ((τ : Equiv.Perm (Fin m)) * extend3 hm3 (edgePerm3 vp)) (permCoords3 vp (if j = 0 then f1 else f2))
          vCutRain q1.1 q1.2.1 q1.2.2 ^ 2)) ?_
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Finset.sum_add_distrib]
      rw [← hq_rain_eq f1 f1, ← hq_rain_eq f2 f2]
      have hpair : ∀ f : V3Flag m,
          (∑ g : GRain m,
            let q := v3Smul hm3 true g.1 g.2.1 ↑g.2.2 (f, f)
            vCutRain q.1.1 q.1.2.1 q.1.2.2 * vCutRain q.2.1 q.2.2.1 q.2.2.2) =
          ∑ vp : Equiv.Perm (Fin 3), 2 * ∑ τ : PermFix m 3,
            let q1 := mapColor3 ((τ : Equiv.Perm (Fin m)) * extend3 hm3 (edgePerm3 vp)) (permCoords3 vp f)
            vCutRain q1.1 q1.2.1 q1.2.2 ^ 2 := by
        intro f
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun vp _ => ?_
        rw [Finset.sum_comm]
        simp_rw [sum_s2_v3Smul_diag hm3 true vp _ f vCutRain]
        simp only [↓reduceIte, ← Finset.mul_sum]
      rw [hpair f1, hpair f2]
  · rw [if_neg hrain, if_neg hrain]
    have hor : c01 = c02 ∨ c01 = c12 ∨ c02 = c12 := by
      by_contra hnot; exact hrain ⟨fun ⟨h1, _⟩ => hnot (Or.inl h1), hnot⟩
    let fU : Fin 3 → Fin 3 → Fin m := fun a b => edgeFin hm p (getU a) (getU b)
    have hfU_symm : ∀ a b, fU a b = fU b a := fun a b => edgeFin_symm hm p (getU a) (getU b)
    have hfalse : ∀ vp s φ,
        ¬ triMatchRain m hm3
          ⟨(permPat5 (perm5TriEquiv (idx, vp, s)) p).e0, (hq_valid vp s).1⟩
          ⟨(permPat5 (perm5TriEquiv (idx, vp, s)) p).e1, (hq_valid vp s).2.1⟩
          ⟨(permPat5 (perm5TriEquiv (idx, vp, s)) p).e4, (hq_valid vp s).2.2.2.2.1⟩ φ := by
      intro vp s φ htm; have hb := hbase vp s; rw [hb.1, hb.2.1, hb.2.2] at htm
      rcases htm with ⟨h0, h1, h2⟩
      have h01' : fU (vp⁻¹ 0) (vp⁻¹ 1) ≠ fU (vp⁻¹ 0) (vp⁻¹ 2) := fun heq => by
        have h01eq : (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ := h0.symm.trans ((congrArg φ heq).trans h1)
        have hval := congrArg Fin.val h01eq
        simp at hval
      have h02' : fU (vp⁻¹ 0) (vp⁻¹ 1) ≠ fU (vp⁻¹ 1) (vp⁻¹ 2) := fun heq => by
        have h02eq : (⟨0, by omega⟩ : Fin m) = ⟨2, by omega⟩ := h0.symm.trans ((congrArg φ heq).trans h2)
        have hval := congrArg Fin.val h02eq
        simp at hval
      have h12' : fU (vp⁻¹ 0) (vp⁻¹ 2) ≠ fU (vp⁻¹ 1) (vp⁻¹ 2) := fun heq => by
        have h12eq : (⟨1, by omega⟩ : Fin m) = ⟨2, by omega⟩ := h1.symm.trans ((congrArg φ heq).trans h2)
        have hval := congrArg Fin.val h12eq
        simp at hval
      exact tri_colors_rain_contra fU hfU_symm vp h01' h02' h12' hor
    refine ⟨Finset.sum_eq_zero fun vp _ => Finset.sum_eq_zero fun s _ => ?_,
            Finset.sum_eq_zero fun vp _ => Finset.sum_eq_zero fun s _ => ?_⟩
    · unfold v3S5One; split_ifs with h
      · exact Finset.sum_eq_zero fun φ _ => if_neg (hfalse vp s φ)
      · rfl
    · unfold v3D4One; split_ifs with h
      · simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
        exact Finset.sum_eq_zero fun φ _ => if_neg (hfalse vp s φ)
      · rfl

theorem evalV3Pat5_bridge {m : ℕ} (hm3 : 3 ≤ m)
    (vCutMono vCutBi vCutRain : Fin m → Fin m → Fin m → ℤ)
    (q_mono : V3Flag m → V3Flag m → ℤ)
    (_hq_mono_symm : ∀ x y, q_mono x y = q_mono y x)
    (hq_mono_eq : ∀ x0 y0 : V3Flag m,
      (∑ g : GMono m,
        let q := v3Smul hm3 false g.1 g.2.1 g.2.2.1 (x0, y0)
        vCutMono q.1.1 q.1.2.1 q.1.2.2 * vCutMono q.2.1 q.2.2.1 q.2.2.2) = q_mono x0 y0)
    (q_bi : V3Flag m → V3Flag m → ℤ)
    (_hq_bi_symm : ∀ x y, q_bi x y = q_bi y x)
    (hq_bi_eq : ∀ x0 y0 : V3Flag m,
      (∑ g : GBi m,
        let q := v3Smul hm3 false g.1 (perm3Of2 g.2.1) g.2.2.1 (x0, y0)
        vCutBi q.1.1 q.1.2.1 q.1.2.2 * vCutBi q.2.1 q.2.2.1 q.2.2.2) = q_bi x0 y0)
    (q_rain : V3Flag m → V3Flag m → ℤ)
    (_hq_rain_symm : ∀ x y, q_rain x y = q_rain y x)
    (hq_rain_eq : ∀ x0 y0 : V3Flag m,
      (∑ g : GRain m,
        let q := v3Smul hm3 true g.1 g.2.1 g.2.2.1 (x0, y0)
        vCutRain q.1.1 q.1.2.1 q.1.2.2 * vCutRain q.2.1 q.2.2.1 q.2.2.2) = q_rain x0 y0)
    (p : Pat5) (hp : p.Valid m) :
    let hm : 0 < m := by omega
    let evalRes := (triList10.foldl (fun (acc : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) t =>
      let (u0, u1, u2, v3, v4) := t
      let c01 := edgeFin hm p u0 u1
      let c02 := edgeFin hm p u0 u2
      let c12 := edgeFin hm p u1 u2
      if c01 = c02 ∧ c02 = c12 then
        let mp := permMono (by omega) c01
        let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
        let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
        ((acc.1.1 + q_mono f1 f2, acc.1.2 + (q_mono f1 f1 + q_mono f2 f2)), acc.2)
      else if c01 = c02 ∨ c01 = c12 ∨ c02 = c12 then
        let (x0, x1, x2, ceq, cdiff) :=
          if c01 = c02 then (u1, u2, u0, c01, c12)
          else if c01 = c12 then (u0, u2, u1, c01, c02)
          else (u0, u1, u2, c02, c01)
        let mp := permBi (by omega) ceq cdiff
        let f1 : V3Flag m := (mp (edgeFin hm p v3 x0), mp (edgeFin hm p v3 x1), mp (edgeFin hm p v3 x2))
        let f2 : V3Flag m := (mp (edgeFin hm p v4 x0), mp (edgeFin hm p v4 x1), mp (edgeFin hm p v4 x2))
        (acc.1, (acc.2.1.1 + q_bi f1 f2, acc.2.1.2 + (q_bi f1 f1 + q_bi f2 f2)), acc.2.2)
      else
        let mp := permRain hm3 c01 c02 c12
        let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
        let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
        (acc.1, acc.2.1, (acc.2.2.1 + q_rain f1 f2, acc.2.2.2 + (q_rain f1 f1 + q_rain f2 f2))))
      ((0, 0), (0, 0), (0, 0)))
    (v3S5Raw m (triMatchMono m (by omega)) vCutMono p = evalRes.1.1 ∧
     2 * v3D4Raw m (triMatchMono m (by omega)) vCutMono p = evalRes.1.2 ∧
     v3S5Raw m (triMatchBi m (by omega)) vCutBi p = evalRes.2.1.1 ∧
     2 * v3D4Raw m (triMatchBi m (by omega)) vCutBi p = evalRes.2.1.2 ∧
     v3S5Raw m (triMatchRain m hm3) vCutRain p = evalRes.2.2.1 ∧
     2 * v3D4Raw m (triMatchRain m hm3) vCutRain p = evalRes.2.2.2) := by
  intro hm evalRes
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  let mS5 (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : ℤ :=
    let (u0, u1, u2, v3, v4) := t
    let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
    if c01 = c02 ∧ c02 = c12 then
      let mp := permMono hm1 c01
      q_mono (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
             (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
    else 0
  let mD4 (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : ℤ :=
    let (u0, u1, u2, v3, v4) := t
    let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
    if c01 = c02 ∧ c02 = c12 then
      let mp := permMono hm1 c01
      let f1 := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
      let f2 := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
      q_mono f1 f1 + q_mono f2 f2
    else 0
  let bS5 (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : ℤ :=
    let (u0, u1, u2, v3, v4) := t
    let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
    if ¬ (c01 = c02 ∧ c02 = c12) ∧ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
      let (x0, x1, x2, ceq, cdiff) :=
        if c01 = c02 then (u1, u2, u0, c01, c12)
        else if c01 = c12 then (u0, u2, u1, c01, c02)
        else (u0, u1, u2, c02, c01)
      let mp := permBi hm2 ceq cdiff
      q_bi (mp (edgeFin hm p v3 x0), mp (edgeFin hm p v3 x1), mp (edgeFin hm p v3 x2))
           (mp (edgeFin hm p v4 x0), mp (edgeFin hm p v4 x1), mp (edgeFin hm p v4 x2))
    else 0
  let bD4 (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : ℤ :=
    let (u0, u1, u2, v3, v4) := t
    let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
    if ¬ (c01 = c02 ∧ c02 = c12) ∧ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
      let (x0, x1, x2, ceq, cdiff) :=
        if c01 = c02 then (u1, u2, u0, c01, c12)
        else if c01 = c12 then (u0, u2, u1, c01, c02)
        else (u0, u1, u2, c02, c01)
      let mp := permBi hm2 ceq cdiff
      let f1 := (mp (edgeFin hm p v3 x0), mp (edgeFin hm p v3 x1), mp (edgeFin hm p v3 x2))
      let f2 := (mp (edgeFin hm p v4 x0), mp (edgeFin hm p v4 x1), mp (edgeFin hm p v4 x2))
      q_bi f1 f1 + q_bi f2 f2
    else 0
  let rS5 (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : ℤ :=
    let (u0, u1, u2, v3, v4) := t
    let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
    if ¬ (c01 = c02 ∧ c02 = c12) ∧ ¬ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
      let mp := permRain hm3 c01 c02 c12
      q_rain (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
             (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
    else 0
  let rD4 (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : ℤ :=
    let (u0, u1, u2, v3, v4) := t
    let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
    if ¬ (c01 = c02 ∧ c02 = c12) ∧ ¬ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
      let mp := permRain hm3 c01 c02 c12
      let f1 := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
      let f2 := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
      q_rain f1 f1 + q_rain f2 f2
    else 0
  have heval_split : evalRes =
      ((∑ idx : Fin 10, mS5 (triGet idx), ∑ idx : Fin 10, mD4 (triGet idx)),
       (∑ idx : Fin 10, bS5 (triGet idx), ∑ idx : Fin 10, bD4 (triGet idx)),
       (∑ idx : Fin 10, rS5 (triGet idx), ∑ idx : Fin 10, rD4 (triGet idx))) := by
    let fstep : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) → Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 → (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
      fun acc t =>
        let (u0, u1, u2, v3, v4) := t
        let c01 := edgeFin hm p u0 u1
        let c02 := edgeFin hm p u0 u2
        let c12 := edgeFin hm p u1 u2
        if c01 = c02 ∧ c02 = c12 then
          let mp := permMono (by omega) c01
          let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
          let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
          ((acc.1.1 + q_mono f1 f2, acc.1.2 + (q_mono f1 f1 + q_mono f2 f2)), acc.2)
        else if c01 = c02 ∨ c01 = c12 ∨ c02 = c12 then
          let (x0, x1, x2, ceq, cdiff) :=
            if c01 = c02 then (u1, u2, u0, c01, c12)
            else if c01 = c12 then (u0, u2, u1, c01, c02)
            else (u0, u1, u2, c02, c01)
          let mp := permBi (by omega) ceq cdiff
          let f1 : V3Flag m := (mp (edgeFin hm p v3 x0), mp (edgeFin hm p v3 x1), mp (edgeFin hm p v3 x2))
          let f2 : V3Flag m := (mp (edgeFin hm p v4 x0), mp (edgeFin hm p v4 x1), mp (edgeFin hm p v4 x2))
          (acc.1, (acc.2.1.1 + q_bi f1 f2, acc.2.1.2 + (q_bi f1 f1 + q_bi f2 f2)), acc.2.2)
        else
          let mp := permRain hm3 c01 c02 c12
          let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
          let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
          (acc.1, acc.2.1, (acc.2.2.1 + q_rain f1 f2, acc.2.2.2 + (q_rain f1 f1 + q_rain f2 f2)))
    have hst := foldl_v3_split fstep mS5 mD4 bS5 bD4 rS5 rD4 (fun acc t => by
      rcases t with ⟨u0, u1, u2, v3, v4⟩
      dsimp only [fstep, mS5, mD4, bS5, bD4, rS5, rD4]
      by_cases h1 : edgeFin hm p u0 u1 = edgeFin hm p u0 u2 ∧ edgeFin hm p u0 u2 = edgeFin hm p u1 u2
      · simp [h1]
      · by_cases h2 : edgeFin hm p u0 u1 = edgeFin hm p u0 u2 ∨
                      edgeFin hm p u0 u1 = edgeFin hm p u1 u2 ∨
                      edgeFin hm p u0 u2 = edgeFin hm p u1 u2
        · simp [h1, h2]
        · simp [h1, h2]) triList10 ((0, 0), (0, 0), (0, 0))
    dsimp only [evalRes]
    change triList10.foldl fstep ((0, 0), (0, 0), (0, 0)) = _
    rw [hst]
    simp only [zero_add, foldl_triList10_eq_sum]
  rw [heval_split]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold v3S5Raw
    rw [← Fintype.sum_equiv perm5TriEquiv
      (fun k => v3S5One m (triMatchMono m hm1) vCutMono (permPat5 (perm5TriEquiv k) p))
      (fun π => v3S5One m (triMatchMono m hm1) vCutMono (permPat5 π p))
      (fun _ => rfl)]
    simp_rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun idx _ => (evalV3_mono_idx hm3 vCutMono q_mono hq_mono_eq p hp idx).1
  · unfold v3D4Raw
    rw [Finset.mul_sum, ← Fintype.sum_equiv perm5TriEquiv
      (fun k => 2 * v3D4One m (triMatchMono m hm1) vCutMono (permPat5 (perm5TriEquiv k) p))
      (fun π => 2 * v3D4One m (triMatchMono m hm1) vCutMono (permPat5 π p))
      (fun _ => rfl)]
    simp_rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun idx _ => (evalV3_mono_idx hm3 vCutMono q_mono hq_mono_eq p hp idx).2
  · unfold v3S5Raw
    rw [← Fintype.sum_equiv perm5TriEquiv
      (fun k => v3S5One m (triMatchBi m hm2) vCutBi (permPat5 (perm5TriEquiv k) p))
      (fun π => v3S5One m (triMatchBi m hm2) vCutBi (permPat5 π p))
      (fun _ => rfl)]
    simp_rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun idx _ => (evalV3_bi_idx hm3 vCutBi q_bi hq_bi_eq p hp idx).1
  · unfold v3D4Raw
    rw [Finset.mul_sum, ← Fintype.sum_equiv perm5TriEquiv
      (fun k => 2 * v3D4One m (triMatchBi m hm2) vCutBi (permPat5 (perm5TriEquiv k) p))
      (fun π => 2 * v3D4One m (triMatchBi m hm2) vCutBi (permPat5 π p))
      (fun _ => rfl)]
    simp_rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun idx _ => (evalV3_bi_idx hm3 vCutBi q_bi hq_bi_eq p hp idx).2
  · unfold v3S5Raw
    rw [← Fintype.sum_equiv perm5TriEquiv
      (fun k => v3S5One m (triMatchRain m hm3) vCutRain (permPat5 (perm5TriEquiv k) p))
      (fun π => v3S5One m (triMatchRain m hm3) vCutRain (permPat5 π p))
      (fun _ => rfl)]
    simp_rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun idx _ => (evalV3_rain_idx hm3 vCutRain q_rain hq_rain_eq p hp idx).1
  · unfold v3D4Raw
    rw [Finset.mul_sum, ← Fintype.sum_equiv perm5TriEquiv
      (fun k => 2 * v3D4One m (triMatchRain m hm3) vCutRain (permPat5 (perm5TriEquiv k) p))
      (fun π => 2 * v3D4One m (triMatchRain m hm3) vCutRain (permPat5 π p))
      (fun _ => rfl)]
    simp_rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun idx _ => (evalV3_rain_idx hm3 vCutRain q_rain hq_rain_eq p hp idx).2

theorem evalV3Pat5_eq {m : ℕ} (hm3 : 3 ≤ m)
    (codesMono : Array ℕ) (qintMono : Array ℤ)
    (codesBi : Array ℕ) (qintBi : Array ℤ)
    (codesRain : Array ℕ) (qintRain : Array ℤ)
    (p : Pat5) :
    let hm : 0 < m := by omega
    let q_mono : V3Flag m → V3Flag m → ℤ := fun x y => lookupQInt codesMono qintMono (canonV3Code 0 (x, y))
    let q_bi : V3Flag m → V3Flag m → ℤ := fun x y => lookupQInt codesBi qintBi (canonV3Code 1 (x, y))
    let q_rain : V3Flag m → V3Flag m → ℤ := fun x y => lookupQInt codesRain qintRain (canonV3Code 2 (x, y))
    evalV3Pat5 m hm codesMono qintMono codesBi qintBi codesRain qintRain p =
    (triList10.foldl (fun (acc : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) t =>
      let (u0, u1, u2, v3, v4) := t
      let c01 := edgeFin hm p u0 u1
      let c02 := edgeFin hm p u0 u2
      let c12 := edgeFin hm p u1 u2
      if c01 = c02 ∧ c02 = c12 then
        let mp := permMono (by omega) c01
        let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
        let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
        ((acc.1.1 + q_mono f1 f2, acc.1.2 + (q_mono f1 f1 + q_mono f2 f2)), acc.2)
      else if c01 = c02 ∨ c01 = c12 ∨ c02 = c12 then
        let (x0, x1, x2, ceq, cdiff) :=
          if c01 = c02 then (u1, u2, u0, c01, c12)
          else if c01 = c12 then (u0, u2, u1, c01, c02)
          else (u0, u1, u2, c02, c01)
        let mp := permBi (by omega) ceq cdiff
        let f1 : V3Flag m := (mp (edgeFin hm p v3 x0), mp (edgeFin hm p v3 x1), mp (edgeFin hm p v3 x2))
        let f2 : V3Flag m := (mp (edgeFin hm p v4 x0), mp (edgeFin hm p v4 x1), mp (edgeFin hm p v4 x2))
        (acc.1, (acc.2.1.1 + q_bi f1 f2, acc.2.1.2 + (q_bi f1 f1 + q_bi f2 f2)), acc.2.2)
      else
        let mp := permRain hm3 c01 c02 c12
        let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
        let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
        (acc.1, acc.2.1, (acc.2.2.1 + q_rain f1 f2, acc.2.2.2 + (q_rain f1 f1 + q_rain f2 f2))))
      ((0, 0), (0, 0), (0, 0))) := by
  intro hm q_mono q_bi q_rain
  unfold evalV3Pat5
  refine congrArg (fun fn => List.foldl fn ((0, 0), (0, 0), (0, 0)) triList10) ?_
  funext acc t
  rcases t with ⟨u0, u1, u2, v3, v4⟩
  dsimp only [edgeFin]
  have hbeq : ∀ a b : ℕ, (a == b) = decide (a = b) := fun a b => Bool.eq_iff_iff.mpr (by simp)
  simp only [hbeq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff, or_assoc]
  split_ifs
  all_goals first | contradiction | simp only [q_mono, q_bi, q_rain, canonV3Code, permMono_val, permBi_val, permRain_val]

/-! ### Section 5c: Orbit Invariance, Shard-Weighted Evaluation, and `K5MinusP4Mono` Certificate Bridge -/

private lemma monoCount10_recolor {m : ℕ} (p : Pat5) (hp : p.Valid m) (σ : Equiv.Perm (Fin m)) :
    monoCount10 (p.map (permFun σ)) = monoCount10 p := by
  have heq : ∀ a b : ℕ, a < m → b < m → (permFun σ a == permFun σ b) = (a == b) := by
    intro a b ha hb
    simp only [permFun, ha, hb, ↓reduceDIte]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    exact ⟨fun h => congrArg Fin.val (σ.injective (Fin.ext h)), fun h => congrArg Fin.val (congrArg σ (Fin.ext h))⟩
  unfold monoCount10 Pat5.map
  dsimp only
  rcases hp with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rw [heq _ _ h0 h1, heq _ _ h0 h4, heq _ _ h0 h2, heq _ _ h0 h5,
      heq _ _ h0 h3, heq _ _ h0 h6, heq _ _ h1 h2, heq _ _ h1 h7,
      heq _ _ h1 h3, heq _ _ h1 h8, heq _ _ h2 h3, heq _ _ h2 h9,
      heq _ _ h4 h5, heq _ _ h4 h7, heq _ _ h4 h6, heq _ _ h4 h8,
      heq _ _ h5 h6, heq _ _ h5 h9, heq _ _ h7 h8, heq _ _ h7 h9]

private def triList10_3 : List (Fin 5 × Fin 5 × Fin 5) :=
  [(0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,4), (0,3,4), (1,2,3), (1,2,4), (1,3,4), (2,3,4)]

private def triList60 : List (Fin 5 × Fin 5 × Fin 5) :=
  triList10_3.flatMap fun (a, b, c) =>
    [(a,b,c), (a,c,b), (b,a,c), (b,c,a), (c,a,b), (c,b,a)]

private lemma triList60_nodup : triList60.Nodup := by decide +kernel

private lemma mem_triList60_iff (t : Fin 5 × Fin 5 × Fin 5) :
    t ∈ triList60 ↔ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  revert t; decide +kernel

private def monoTriNat (p : Pat5) (i j k : Fin 5) : ℕ :=
  if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ p.edge i j = p.edge i k ∧ p.edge i j = p.edge j k then 1 else 0

private lemma monoTriNat_perm6 (p : Pat5) (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    monoTriNat p a b c + monoTriNat p a c b + monoTriNat p b a c +
    monoTriNat p b c a + monoTriNat p c a b + monoTriNat p c b a =
    6 * (if p.edge a b = p.edge a c ∧ p.edge a b = p.edge b c then 1 else 0) := by
  have he : ∀ x y : Fin 5, p.edge x y = p.edge y x := p.edge_symm
  unfold monoTriNat
  simp only [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, ne_eq, not_false_eq_true, true_and]
  rw [he c b, he b a, he c a]
  by_cases h0 : p.edge a b = p.edge a c ∧ p.edge a b = p.edge b c
  · rcases h0 with ⟨h1, h2⟩
    have h3 : p.edge a c = p.edge b c := h1.symm.trans h2
    rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1.symm, h3⟩, if_pos ⟨h2, h1⟩,
        if_pos ⟨h2.symm, h3.symm⟩, if_pos ⟨h3, h1.symm⟩, if_pos ⟨h3.symm, h2.symm⟩]
  · have h1 : ¬ (p.edge a c = p.edge a b ∧ p.edge a c = p.edge b c) := fun ⟨x, y⟩ => h0 ⟨x.symm, x.symm.trans y⟩
    have h2 : ¬ (p.edge a b = p.edge b c ∧ p.edge a b = p.edge a c) := fun ⟨x, y⟩ => h0 ⟨y, x⟩
    have h3 : ¬ (p.edge b c = p.edge a b ∧ p.edge b c = p.edge a c) := fun ⟨x, y⟩ => h0 ⟨x.symm.trans y, x.symm⟩
    have h4 : ¬ (p.edge a c = p.edge b c ∧ p.edge a c = p.edge a b) := fun ⟨y, x⟩ => h0 ⟨x.symm, x.symm.trans y⟩
    have h5 : ¬ (p.edge b c = p.edge a c ∧ p.edge b c = p.edge a b) := fun ⟨x, y⟩ => h0 ⟨y.symm.trans x, y.symm⟩
    rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]

private lemma sum_triList60_eq (p : Pat5) :
    (triList60.map fun t => monoTriNat p t.1 t.2.1 t.2.2).sum = 6 * monoCount10 p := by
  have h1 : ∀ a b c : Fin 5, (a, b, c) ∈ triList10_3 →
      monoTriNat p a b c + (monoTriNat p a c b + (monoTriNat p b a c +
      (monoTriNat p b c a + (monoTriNat p c a b + monoTriNat p c b a)))) =
      6 * (if p.edge a b = p.edge a c ∧ p.edge a b = p.edge b c then 1 else 0) := by
    intro a b c ht
    have hnd : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      revert ht
      simp only [triList10_3, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h | h | h | h | h | h) <;>
        (rcases Prod.ext_iff.mp h with ⟨rfl, h'⟩; rcases Prod.ext_iff.mp h' with ⟨rfl, rfl⟩; decide)
    have hp6 := monoTriNat_perm6 p a b c hnd.1 hnd.2.1 hnd.2.2
    omega
  simp only [triList60, triList10_3, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  rw [h1 0 1 2 (by decide), h1 0 1 3 (by decide), h1 0 1 4 (by decide),
      h1 0 2 3 (by decide), h1 0 2 4 (by decide), h1 0 3 4 (by decide),
      h1 1 2 3 (by decide), h1 1 2 4 (by decide), h1 1 3 4 (by decide),
      h1 2 3 4 (by decide)]
  unfold monoCount10
  have hbeq : ∀ a b : ℕ, ((a == b) = true) ↔ a = b := fun a b => beq_iff_eq
  have h012 : (if p.edge 0 1 = p.edge 0 2 ∧ p.edge 0 1 = p.edge 1 2 then (1 : ℕ) else 0) =
      if (p.e0 == p.e1) && (p.e0 == p.e4) then 1 else 0 := by simp [Pat5.edge]
  have h013 : (if p.edge 0 1 = p.edge 0 3 ∧ p.edge 0 1 = p.edge 1 3 then (1 : ℕ) else 0) =
      if (p.e0 == p.e2) && (p.e0 == p.e5) then 1 else 0 := by simp [Pat5.edge]
  have h014 : (if p.edge 0 1 = p.edge 0 4 ∧ p.edge 0 1 = p.edge 1 4 then (1 : ℕ) else 0) =
      if (p.e0 == p.e3) && (p.e0 == p.e6) then 1 else 0 := by simp [Pat5.edge]
  have h023 : (if p.edge 0 2 = p.edge 0 3 ∧ p.edge 0 2 = p.edge 2 3 then (1 : ℕ) else 0) =
      if (p.e1 == p.e2) && (p.e1 == p.e7) then 1 else 0 := by simp [Pat5.edge]
  have h024 : (if p.edge 0 2 = p.edge 0 4 ∧ p.edge 0 2 = p.edge 2 4 then (1 : ℕ) else 0) =
      if (p.e1 == p.e3) && (p.e1 == p.e8) then 1 else 0 := by simp [Pat5.edge]
  have h034 : (if p.edge 0 3 = p.edge 0 4 ∧ p.edge 0 3 = p.edge 3 4 then (1 : ℕ) else 0) =
      if (p.e2 == p.e3) && (p.e2 == p.e9) then 1 else 0 := by simp [Pat5.edge]
  have h123 : (if p.edge 1 2 = p.edge 1 3 ∧ p.edge 1 2 = p.edge 2 3 then (1 : ℕ) else 0) =
      if (p.e4 == p.e5) && (p.e4 == p.e7) then 1 else 0 := by simp [Pat5.edge]
  have h124 : (if p.edge 1 2 = p.edge 1 4 ∧ p.edge 1 2 = p.edge 2 4 then (1 : ℕ) else 0) =
      if (p.e4 == p.e6) && (p.e4 == p.e8) then 1 else 0 := by simp [Pat5.edge]
  have h134 : (if p.edge 1 3 = p.edge 1 4 ∧ p.edge 1 3 = p.edge 3 4 then (1 : ℕ) else 0) =
      if (p.e5 == p.e6) && (p.e5 == p.e9) then 1 else 0 := by simp [Pat5.edge]
  have h234 : (if p.edge 2 3 = p.edge 2 4 ∧ p.edge 2 3 = p.edge 3 4 then (1 : ℕ) else 0) =
      if (p.e7 == p.e8) && (p.e7 == p.e9) then 1 else 0 := by simp [Pat5.edge]
  rw [h012, h013, h014, h023, h024, h034, h123, h124, h134, h234]
  ring

private lemma list_sum_map_toFinset {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup) (f : α → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simp [hnd.1]), ih hnd.2]

private lemma monoCount10_perm (p : Pat5) (π : Equiv.Perm (Fin 5)) :
    monoCount10 (permPat5 π p) = monoCount10 p := by
  have hsum : ∀ q : Pat5, 6 * monoCount10 q = ∑ t : Fin 5 × Fin 5 × Fin 5, monoTriNat q t.1 t.2.1 t.2.2 := by
    intro q
    rw [← sum_triList60_eq q, list_sum_map_toFinset triList60 triList60_nodup]
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnt => ?_
    rw [List.mem_toFinset, mem_triList60_iff] at hnt
    unfold monoTriNat
    rw [if_neg (fun h => hnt ⟨h.1, h.2.1, h.2.2.1⟩)]
  have h6 : 6 * monoCount10 (permPat5 π p) = 6 * monoCount10 p := by
    rw [hsum (permPat5 π p), hsum p]
    let e : Fin 5 × Fin 5 × Fin 5 ≃ Fin 5 × Fin 5 × Fin 5 :=
      ⟨fun t => (π t.1, π t.2.1, π t.2.2), fun t => (π⁻¹ t.1, π⁻¹ t.2.1, π⁻¹ t.2.2),
       fun ⟨a, b, c⟩ => by simp, fun ⟨a, b, c⟩ => by simp⟩
    rw [← Fintype.sum_equiv e
      (fun t => monoTriNat (permPat5 π p) t.1 t.2.1 t.2.2)
      (fun t => monoTriNat p t.1 t.2.1 t.2.2) ?_]
    intro ⟨a, b, c⟩
    change monoTriNat (permPat5 π p) a b c = monoTriNat p (π a) (π b) (π c)
    unfold monoTriNat
    by_cases hne : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · have hne' : π a ≠ π b ∧ π a ≠ π c ∧ π b ≠ π c :=
        ⟨π.injective.ne hne.1, π.injective.ne hne.2.1, π.injective.ne hne.2.2⟩
      rw [permPat5_edge π p hne.1, permPat5_edge π p hne.2.1, permPat5_edge π p hne.2.2]
      by_cases hc : p.edge (π a) (π b) = p.edge (π a) (π c) ∧ p.edge (π a) (π b) = p.edge (π b) (π c)
      · rw [if_pos ⟨hne.1, hne.2.1, hne.2.2, hc⟩, if_pos ⟨hne'.1, hne'.2.1, hne'.2.2, hc⟩]
      · rw [if_neg (fun h => hc ⟨h.2.2.2.1, h.2.2.2.2⟩), if_neg (fun h => hc ⟨h.2.2.2.1, h.2.2.2.2⟩)]
    · have hne' : ¬ (π a ≠ π b ∧ π a ≠ π c ∧ π b ≠ π c) := fun h =>
        hne ⟨π.injective.ne_iff.mp h.1, π.injective.ne_iff.mp h.2.1, π.injective.ne_iff.mp h.2.2⟩
      rw [if_neg (fun h => hne ⟨h.1, h.2.1, h.2.2.1⟩), if_neg (fun h => hne' ⟨h.1, h.2.1, h.2.2.1⟩)]
  omega

private lemma pat5_recolor_lt {m : ℕ} {e : ℕ} (h : e < m) (σ : Equiv.Perm (Fin m)) :
    permFun σ e < m := by
  simp only [permFun, h, ↓reduceDIte]
  exact Fin.isLt _

private lemma pat5_recolor_fin {m : ℕ} {e : ℕ} (h : e < m) (σ : Equiv.Perm (Fin m)) (h' : permFun σ e < m) :
    (⟨permFun σ e, h'⟩ : Fin m) = σ ⟨e, h⟩ := by
  apply Fin.ext
  simp only [permFun, h, ↓reduceDIte]

private lemma v1S5Raw_perm (m : ℕ) (vCut : Fin m → Fin m → Fin m → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v1S5Raw m vCut (permPat5 τ p) = v1S5Raw m vCut p := by
  unfold v1S5Raw
  simp_rw [permPat5_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v1S5One m vCut (permPat5 π p))

private lemma v1D4Raw_perm (m : ℕ) (vCut : Fin m → Fin m → Fin m → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v1D4Raw m vCut (permPat5 τ p) = v1D4Raw m vCut p := by
  unfold v1D4Raw
  simp_rw [permPat5_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v1D4One m vCut (permPat5 π p))

private lemma v1D3Raw_perm (m : ℕ) (vCut : Fin m → Fin m → Fin m → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v1D3Raw m vCut (permPat5 τ p) = v1D3Raw m vCut p := by
  unfold v1D3Raw
  simp_rw [permPat5_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v1D3One m vCut (permPat5 π p))

private lemma v3S5Raw_perm (m : ℕ) (triMatch : Fin m → Fin m → Fin m → Equiv.Perm (Fin m) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)]
    (vCut : Fin m → Fin m → Fin m → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v3S5Raw m triMatch vCut (permPat5 τ p) = v3S5Raw m triMatch vCut p := by
  unfold v3S5Raw
  simp_rw [permPat5_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v3S5One m triMatch vCut (permPat5 π p))

private lemma v3D4Raw_perm (m : ℕ) (triMatch : Fin m → Fin m → Fin m → Equiv.Perm (Fin m) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)]
    (vCut : Fin m → Fin m → Fin m → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v3D4Raw m triMatch vCut (permPat5 τ p) = v3D4Raw m triMatch vCut p := by
  unfold v3D4Raw
  simp_rw [permPat5_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v3D4One m triMatch vCut (permPat5 π p))

private lemma pat5_map_permFun_valid {m : ℕ} {p : Pat5} (hp : p.Valid m) (σ : Equiv.Perm (Fin m)) :
    (p.map (permFun σ)).Valid m := by
  rcases hp with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨pat5_recolor_lt h0 σ, pat5_recolor_lt h1 σ, pat5_recolor_lt h2 σ, pat5_recolor_lt h3 σ,
         pat5_recolor_lt h4 σ, pat5_recolor_lt h5 σ, pat5_recolor_lt h6 σ, pat5_recolor_lt h7 σ,
         pat5_recolor_lt h8 σ, pat5_recolor_lt h9 σ⟩

private lemma v1S5Raw_recolor {m : ℕ} (vCut : Fin m → Fin m → Fin m → ℤ)
    (σ : Equiv.Perm (Fin m)) (p : Pat5) (hp : p.Valid m) :
    v1S5Raw m vCut (p.map (permFun σ)) = v1S5Raw m vCut p := by
  unfold v1S5Raw
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [permPat5_map]
  have hq := permPat5_valid π hp
  have hqr := pat5_map_permFun_valid hq σ
  unfold v1S5One
  rw [dif_pos ⟨hqr.1, hqr.2.1, hqr.2.2.2.2.1, hqr.2.2.1, hqr.2.2.2.1, hqr.2.2.2.2.2.2.2.2.2⟩,
      dif_pos ⟨hq.1, hq.2.1, hq.2.2.2.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.2.2.2.2.2⟩]
  have hcomp : ∀ φ : Equiv.Perm (Fin m),
      vCut (φ ⟨((permPat5 π p).map (permFun σ)).e0, hqr.1⟩)
           (φ ⟨((permPat5 π p).map (permFun σ)).e1, hqr.2.1⟩)
           (φ ⟨((permPat5 π p).map (permFun σ)).e4, hqr.2.2.2.2.1⟩) *
      vCut (φ ⟨((permPat5 π p).map (permFun σ)).e2, hqr.2.2.1⟩)
           (φ ⟨((permPat5 π p).map (permFun σ)).e3, hqr.2.2.2.1⟩)
           (φ ⟨((permPat5 π p).map (permFun σ)).e9, hqr.2.2.2.2.2.2.2.2.2⟩) =
      vCut ((φ * σ) ⟨(permPat5 π p).e0, hq.1⟩)
           ((φ * σ) ⟨(permPat5 π p).e1, hq.2.1⟩)
           ((φ * σ) ⟨(permPat5 π p).e4, hq.2.2.2.2.1⟩) *
      vCut ((φ * σ) ⟨(permPat5 π p).e2, hq.2.2.1⟩)
           ((φ * σ) ⟨(permPat5 π p).e3, hq.2.2.2.1⟩)
           ((φ * σ) ⟨(permPat5 π p).e9, hq.2.2.2.2.2.2.2.2.2⟩) := by
    intro φ
    simp only [Pat5.map, Equiv.Perm.mul_apply,
      pat5_recolor_fin hq.1 σ hqr.1, pat5_recolor_fin hq.2.1 σ hqr.2.1,
      pat5_recolor_fin hq.2.2.2.2.1 σ hqr.2.2.2.2.1, pat5_recolor_fin hq.2.2.1 σ hqr.2.2.1,
      pat5_recolor_fin hq.2.2.2.1 σ hqr.2.2.2.1, pat5_recolor_fin hq.2.2.2.2.2.2.2.2.2 σ hqr.2.2.2.2.2.2.2.2.2]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ hcomp

private lemma v1D4Raw_recolor {m : ℕ} (vCut : Fin m → Fin m → Fin m → ℤ)
    (σ : Equiv.Perm (Fin m)) (p : Pat5) (hp : p.Valid m) :
    v1D4Raw m vCut (p.map (permFun σ)) = v1D4Raw m vCut p := by
  unfold v1D4Raw
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [permPat5_map]
  have hq := permPat5_valid π hp
  have hqr := pat5_map_permFun_valid hq σ
  unfold v1D4One
  rw [dif_pos ⟨hqr.1, hqr.2.1, hqr.2.2.2.2.1, hqr.2.2.1, hqr.2.2.2.2.2.1⟩,
      dif_pos ⟨hq.1, hq.2.1, hq.2.2.2.2.1, hq.2.2.1, hq.2.2.2.2.2.1⟩]
  have hcomp : ∀ φ : Equiv.Perm (Fin m),
      vCut (φ ⟨((permPat5 π p).map (permFun σ)).e0, hqr.1⟩)
           (φ ⟨((permPat5 π p).map (permFun σ)).e1, hqr.2.1⟩)
           (φ ⟨((permPat5 π p).map (permFun σ)).e4, hqr.2.2.2.2.1⟩) *
      vCut (φ ⟨((permPat5 π p).map (permFun σ)).e0, hqr.1⟩)
           (φ ⟨((permPat5 π p).map (permFun σ)).e2, hqr.2.2.1⟩)
           (φ ⟨((permPat5 π p).map (permFun σ)).e5, hqr.2.2.2.2.2.1⟩) =
      vCut ((φ * σ) ⟨(permPat5 π p).e0, hq.1⟩)
           ((φ * σ) ⟨(permPat5 π p).e1, hq.2.1⟩)
           ((φ * σ) ⟨(permPat5 π p).e4, hq.2.2.2.2.1⟩) *
      vCut ((φ * σ) ⟨(permPat5 π p).e0, hq.1⟩)
           ((φ * σ) ⟨(permPat5 π p).e2, hq.2.2.1⟩)
           ((φ * σ) ⟨(permPat5 π p).e5, hq.2.2.2.2.2.1⟩) := by
    intro φ
    simp only [Pat5.map, Equiv.Perm.mul_apply,
      pat5_recolor_fin hq.1 σ hqr.1, pat5_recolor_fin hq.2.1 σ hqr.2.1,
      pat5_recolor_fin hq.2.2.2.2.1 σ hqr.2.2.2.2.1, pat5_recolor_fin hq.2.2.1 σ hqr.2.2.1,
      pat5_recolor_fin hq.2.2.2.2.2.1 σ hqr.2.2.2.2.2.1]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ hcomp

private lemma v1D3Raw_recolor {m : ℕ} (vCut : Fin m → Fin m → Fin m → ℤ)
    (σ : Equiv.Perm (Fin m)) (p : Pat5) (hp : p.Valid m) :
    v1D3Raw m vCut (p.map (permFun σ)) = v1D3Raw m vCut p := by
  unfold v1D3Raw
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [permPat5_map]
  have hq := permPat5_valid π hp
  have hqr := pat5_map_permFun_valid hq σ
  unfold v1D3One
  rw [dif_pos ⟨hqr.1, hqr.2.1, hqr.2.2.2.2.1⟩, dif_pos ⟨hq.1, hq.2.1, hq.2.2.2.2.1⟩]
  have hcomp : ∀ φ : Equiv.Perm (Fin m),
      (vCut (φ ⟨((permPat5 π p).map (permFun σ)).e0, hqr.1⟩)
            (φ ⟨((permPat5 π p).map (permFun σ)).e1, hqr.2.1⟩)
            (φ ⟨((permPat5 π p).map (permFun σ)).e4, hqr.2.2.2.2.1⟩)) ^ 2 =
      (vCut ((φ * σ) ⟨(permPat5 π p).e0, hq.1⟩)
            ((φ * σ) ⟨(permPat5 π p).e1, hq.2.1⟩)
            ((φ * σ) ⟨(permPat5 π p).e4, hq.2.2.2.2.1⟩)) ^ 2 := by
    intro φ
    simp only [Pat5.map, Equiv.Perm.mul_apply,
      pat5_recolor_fin hq.1 σ hqr.1, pat5_recolor_fin hq.2.1 σ hqr.2.1,
      pat5_recolor_fin hq.2.2.2.2.1 σ hqr.2.2.2.2.1]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ hcomp

private lemma v3S5Raw_recolor {m : ℕ} (triMatch : Fin m → Fin m → Fin m → Equiv.Perm (Fin m) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)]
    (σ : Equiv.Perm (Fin m)) (htri : ∀ a b d φ, triMatch (σ a) (σ b) (σ d) φ ↔ triMatch a b d (φ * σ))
    (vCut : Fin m → Fin m → Fin m → ℤ) (p : Pat5) (hp : p.Valid m) :
    v3S5Raw m triMatch vCut (p.map (permFun σ)) = v3S5Raw m triMatch vCut p := by
  unfold v3S5Raw
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [permPat5_map]
  have hq := permPat5_valid π hp
  have hqr := pat5_map_permFun_valid hq σ
  unfold v3S5One
  rw [dif_pos ⟨hqr.1, hqr.2.1, hqr.2.2.2.2.1, hqr.2.2.1, hqr.2.2.2.2.2.1, hqr.2.2.2.2.2.2.2.1,
        hqr.2.2.2.1, hqr.2.2.2.2.2.2.1, hqr.2.2.2.2.2.2.2.2.1⟩,
      dif_pos ⟨hq.1, hq.2.1, hq.2.2.2.2.1, hq.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1,
        hq.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1⟩]
  have hcomp : ∀ φ : Equiv.Perm (Fin m),
      (if triMatch ⟨((permPat5 π p).map (permFun σ)).e0, hqr.1⟩
                   ⟨((permPat5 π p).map (permFun σ)).e1, hqr.2.1⟩
                   ⟨((permPat5 π p).map (permFun σ)).e4, hqr.2.2.2.2.1⟩ φ then
        vCut (φ ⟨((permPat5 π p).map (permFun σ)).e2, hqr.2.2.1⟩)
             (φ ⟨((permPat5 π p).map (permFun σ)).e5, hqr.2.2.2.2.2.1⟩)
             (φ ⟨((permPat5 π p).map (permFun σ)).e7, hqr.2.2.2.2.2.2.2.1⟩) *
        vCut (φ ⟨((permPat5 π p).map (permFun σ)).e3, hqr.2.2.2.1⟩)
             (φ ⟨((permPat5 π p).map (permFun σ)).e6, hqr.2.2.2.2.2.2.1⟩)
             (φ ⟨((permPat5 π p).map (permFun σ)).e8, hqr.2.2.2.2.2.2.2.2.1⟩)
      else 0) =
      (if triMatch ⟨(permPat5 π p).e0, hq.1⟩ ⟨(permPat5 π p).e1, hq.2.1⟩ ⟨(permPat5 π p).e4, hq.2.2.2.2.1⟩ (φ * σ) then
        vCut ((φ * σ) ⟨(permPat5 π p).e2, hq.2.2.1⟩) ((φ * σ) ⟨(permPat5 π p).e5, hq.2.2.2.2.2.1⟩) ((φ * σ) ⟨(permPat5 π p).e7, hq.2.2.2.2.2.2.2.1⟩) *
        vCut ((φ * σ) ⟨(permPat5 π p).e3, hq.2.2.2.1⟩) ((φ * σ) ⟨(permPat5 π p).e6, hq.2.2.2.2.2.2.1⟩) ((φ * σ) ⟨(permPat5 π p).e8, hq.2.2.2.2.2.2.2.2.1⟩)
      else 0) := by
    intro φ
    simp only [Pat5.map, Equiv.Perm.mul_apply,
      pat5_recolor_fin hq.1 σ hqr.1, pat5_recolor_fin hq.2.1 σ hqr.2.1,
      pat5_recolor_fin hq.2.2.2.2.1 σ hqr.2.2.2.2.1, pat5_recolor_fin hq.2.2.1 σ hqr.2.2.1,
      pat5_recolor_fin hq.2.2.2.2.2.1 σ hqr.2.2.2.2.2.1, pat5_recolor_fin hq.2.2.2.2.2.2.2.1 σ hqr.2.2.2.2.2.2.2.1,
      pat5_recolor_fin hq.2.2.2.1 σ hqr.2.2.2.1, pat5_recolor_fin hq.2.2.2.2.2.2.1 σ hqr.2.2.2.2.2.2.1,
      pat5_recolor_fin hq.2.2.2.2.2.2.2.2.1 σ hqr.2.2.2.2.2.2.2.2.1, htri]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ hcomp

private lemma v3D4Raw_recolor {m : ℕ} (triMatch : Fin m → Fin m → Fin m → Equiv.Perm (Fin m) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)]
    (σ : Equiv.Perm (Fin m)) (htri : ∀ a b d φ, triMatch (σ a) (σ b) (σ d) φ ↔ triMatch a b d (φ * σ))
    (vCut : Fin m → Fin m → Fin m → ℤ) (p : Pat5) (hp : p.Valid m) :
    v3D4Raw m triMatch vCut (p.map (permFun σ)) = v3D4Raw m triMatch vCut p := by
  unfold v3D4Raw
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [permPat5_map]
  have hq := permPat5_valid π hp
  have hqr := pat5_map_permFun_valid hq σ
  unfold v3D4One
  rw [dif_pos ⟨hqr.1, hqr.2.1, hqr.2.2.2.2.1, hqr.2.2.1, hqr.2.2.2.2.2.1, hqr.2.2.2.2.2.2.2.1⟩,
      dif_pos ⟨hq.1, hq.2.1, hq.2.2.2.2.1, hq.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1⟩]
  have hcomp : ∀ φ : Equiv.Perm (Fin m),
      (if triMatch ⟨((permPat5 π p).map (permFun σ)).e0, hqr.1⟩
                   ⟨((permPat5 π p).map (permFun σ)).e1, hqr.2.1⟩
                   ⟨((permPat5 π p).map (permFun σ)).e4, hqr.2.2.2.2.1⟩ φ then
        (vCut (φ ⟨((permPat5 π p).map (permFun σ)).e2, hqr.2.2.1⟩)
              (φ ⟨((permPat5 π p).map (permFun σ)).e5, hqr.2.2.2.2.2.1⟩)
              (φ ⟨((permPat5 π p).map (permFun σ)).e7, hqr.2.2.2.2.2.2.2.1⟩)) ^ 2
      else 0) =
      (if triMatch ⟨(permPat5 π p).e0, hq.1⟩ ⟨(permPat5 π p).e1, hq.2.1⟩ ⟨(permPat5 π p).e4, hq.2.2.2.2.1⟩ (φ * σ) then
        (vCut ((φ * σ) ⟨(permPat5 π p).e2, hq.2.2.1⟩) ((φ * σ) ⟨(permPat5 π p).e5, hq.2.2.2.2.2.1⟩) ((φ * σ) ⟨(permPat5 π p).e7, hq.2.2.2.2.2.2.2.1⟩)) ^ 2
      else 0) := by
    intro φ
    simp only [Pat5.map, Equiv.Perm.mul_apply,
      pat5_recolor_fin hq.1 σ hqr.1, pat5_recolor_fin hq.2.1 σ hqr.2.1,
      pat5_recolor_fin hq.2.2.2.2.1 σ hqr.2.2.2.2.1, pat5_recolor_fin hq.2.2.1 σ hqr.2.2.1,
      pat5_recolor_fin hq.2.2.2.2.2.1 σ hqr.2.2.2.2.2.1, pat5_recolor_fin hq.2.2.2.2.2.2.2.1 σ hqr.2.2.2.2.2.2.2.1,
      htri]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ hcomp

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℤ) (f : α → ℤ) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private lemma list_sum_map_sum_range {α : Type*} (l : List α) (N : ℕ) (f : ℕ → α → ℤ) :
    (l.map (fun x => ∑ k ∈ Finset.range N, f k x)).sum =
      ∑ k ∈ Finset.range N, (l.map (f k)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private lemma v1Flags_mem {m : ℕ} : ∀ x : V1Flag m, x ∈ (v1FlagsArr m).toList := by
  intro x; simp only [v1FlagsArr]; exact mem_v1FlagsList x

private lemma v1Flags_nodup (m : ℕ) : (v1FlagsArr m).toList.Nodup := by
  simp only [v1FlagsArr]; exact v1FlagsList_nodup m

private lemma v3Flags_mem {m : ℕ} : ∀ x : V3Flag m, x ∈ (v3FlagsArr m).toList := by
  intro x; simp only [v3FlagsArr]; exact mem_v3FlagsList x

private lemma v3Flags_nodup (m : ℕ) : (v3FlagsArr m).toList.Nodup := by
  simp only [v3FlagsArr]; exact v3FlagsList_nodup m

/-- Canonical `V1` eigenvector cut function `Fin m → Fin m → Fin m → ℤ` extracted from `vs`. -/
noncomputable def v1CutFn (m : ℕ) (vs : Array (Array ℤ)) (k : ℕ) (a b d : Fin m) : ℤ :=
  let e := finArrayEquiv (v1FlagsArr m) v1Flags_mem (v1Flags_nodup m)
  (vs[k]!)[(e.symm (normV1 (a, b, d))).val]!

lemma v1CutFn_symm (m : ℕ) (vs : Array (Array ℤ)) (k : ℕ) (a b d : Fin m) :
    v1CutFn m vs k a b d = v1CutFn m vs k b a d := by
  unfold v1CutFn; rw [normV1_symm]

/-- Canonical `V3` eigenvector cut function `Fin m → Fin m → Fin m → ℤ` extracted from `vs`. -/
noncomputable def v3CutFn (m : ℕ) (vs : Array (Array ℤ)) (k : ℕ) (a b d : Fin m) : ℤ :=
  let e := finArrayEquiv (v3FlagsArr m) v3Flags_mem (v3Flags_nodup m)
  (vs[k]!)[(e.symm (a, b, d)).val]!

private lemma canonV1Code_symm {m : ℕ} (x y : V1Flag m) : canonV1Code (x, y) = canonV1Code (y, x) := by
  unfold canonV1Code; exact canonV1CodeN_swapPair _ _ _ _ _ _ _

private lemma canonV3Code_symm {m : ℕ} (hm3 : 3 ≤ m) (b : Fin 3) (x y : V3Flag m) :
    canonV3Code b (x, y) = canonV3Code b (y, x) := by
  fin_cases b <;> dsimp
  · have hs := canonMono_smul hm3 (Equiv.swap 0 1, 1, 1) (x, y)
    change canonV3Code 0 (v3Smul hm3 false (Equiv.swap 0 1) 1 1 (x, y)) = _ at hs
    have hsm : v3Smul hm3 false (Equiv.swap 0 1) 1 1 (x, y) = (y, x) := by
      unfold v3Smul; simp [permCoords3_one, mapColor3_one]
    rw [hsm] at hs; exact hs.symm
  · have hs := canonBi_smul hm3 (Equiv.swap 0 1, 1, 1) (x, y)
    change canonV3Code 1 (v3Smul hm3 false (Equiv.swap 0 1) (perm3Of2 1) 1 (x, y)) = _ at hs
    have hsm : v3Smul hm3 false (Equiv.swap 0 1) (perm3Of2 1) 1 (x, y) = (y, x) := by
      unfold v3Smul; simp [perm3Of2_one, permCoords3_one, mapColor3_one]
    rw [hsm] at hs; exact hs.symm
  · have hs := canonRain_smul hm3 (Equiv.swap 0 1, 1, 1) (x, y)
    change canonV3Code 2 (v3Smul hm3 true (Equiv.swap 0 1) 1 1 (x, y)) = _ at hs
    have hsm : v3Smul hm3 true (Equiv.swap 0 1) 1 1 (x, y) = (y, x) := by
      unfold v3Smul; simp [edgePerm3_one, extend3_one, permCoords3_one, mapColor3_one]
    rw [hsm] at hs; exact hs.symm

/-- Generic shard-weighted `V1` evaluation soundness theorem (reusable for any `m`). -/
theorem v1_shards_eval_sound (m : ℕ) [NeZero m] (hm : 0 < m)
    (ws : Array ℤ) (vs : Array (Array ℤ))
    (codes : Array ℕ) (hsort : checkSorted codes = true)
    (L_all : ℕ) (sizes : Array ℕ) (qnum qint : Array ℤ)
    (hsz : codes.size = sizes.size) (hscale : checkQIntScale L_all sizes qnum qint = true)
    (ranges : List (ℕ × ℕ)) (hranges : checkRangesCover 0 (v1FlagsArr m).size ranges = true)
    (cnts : List (Array ℕ)) (qsums : List (Array ℤ))
    (htot : checkShardsTotal cnts qsums sizes qnum = true)
    (hlen : cnts.length = ranges.length ∧ qsums.length = ranges.length)
    (hshards : ∀ idx, idx < ranges.length →
      checkShardAcc (fun x y => canonV1Code (x, y)) (v1FlagsArr m) ws vs codes ranges[idx]!.1 ranges[idx]!.2 cnts[idx]! qsums[idx]! = true)
    (p : Pat5) (hp : p.Valid m) :
    let ev := evalV1Pat5 m hm codes qint p
    ((L_all : ℤ) * (2 * ∑ k ∈ Finset.range ws.size, ws[k]! * v1S5Raw m (v1CutFn m vs k) p) =
      (Fintype.card (GV1 m) : ℤ) * (8 * ev.1)) ∧
    ((L_all : ℤ) * (2 * ∑ k ∈ Finset.range ws.size, ws[k]! * v1D4Raw m (v1CutFn m vs k) p) =
      (Fintype.card (GV1 m) : ℤ) * (2 * ev.2.1)) ∧
    ((L_all : ℤ) * (2 * ∑ k ∈ Finset.range ws.size, ws[k]! * v1D3Raw m (v1CutFn m vs k) p) =
      (Fintype.card (GV1 m) : ℤ) * (4 * ev.2.2)) := by
  have hmat := orbitMatrix_shards_sound (G := GV1 m) (α := V1Flag m)
    (v1FlagsArr m) v1Flags_mem (v1Flags_nodup m)
    (fun x y => canonV1Code (x, y)) canonV1Code_symm
    (fun g xy => canonV1Code_smul g xy) (fun p q => canonV1Code_trans p q)
    ws vs codes hsort L_all sizes qnum qint hsz hscale ranges hranges cnts qsums htot hlen hshards
  dsimp only at hmat
  let e := finArrayEquiv (v1FlagsArr m) v1Flags_mem (v1Flags_nodup m)
  let vCut0 : ℕ → V1Flag m → ℤ := fun k x => (vs[k]!)[(e.symm x).val]!
  have hv_norm : ∀ k (x : Fin m × Fin m × Fin m), v1CutFn m vs k x.1 x.2.1 x.2.2 = vCut0 k (normV1 x) := fun _ _ => rfl
  have hq_mat : ∀ x0 y0 : V1Flag m,
      (L_all : ℤ) * (2 * ∑ k ∈ Finset.range ws.size, ws[k]! *
        ∑ φ : Equiv.Perm (Fin m),
          v1CutFn m vs k (φ x0.1.1) (φ x0.1.2.1) (φ x0.1.2.2) *
          v1CutFn m vs k (φ y0.1.1) (φ y0.1.2.1) (φ y0.1.2.2)) =
      (Fintype.card (GV1 m) : ℤ) * lookupQInt codes qint (canonV1Code (x0, y0)) := by
    intro x0 y0
    have hm_xy := hmat x0 y0
    have hsum_g : ∀ k, (∑ g : GV1 m, vCut0 k (g • (x0, y0)).1 * vCut0 k (g • (x0, y0)).2) =
        2 * ∑ φ : Equiv.Perm (Fin m),
          v1CutFn m vs k (φ x0.1.1) (φ x0.1.2.1) (φ x0.1.2.2) *
          v1CutFn m vs k (φ y0.1.1) (φ y0.1.2.1) (φ y0.1.2.2) := by
      intro k
      rw [Fintype.sum_prod_type]
      calc (∑ s : Equiv.Perm (Fin 2), ∑ φ : Equiv.Perm (Fin m), vCut0 k ((s, φ) • (x0, y0)).1 * vCut0 k ((s, φ) • (x0, y0)).2)
          = ∑ s : Equiv.Perm (Fin 2), ∑ φ : Equiv.Perm (Fin m),
              v1CutFn m vs k (φ x0.1.1) (φ x0.1.2.1) (φ x0.1.2.2) *
              v1CutFn m vs k (φ y0.1.1) (φ y0.1.2.1) (φ y0.1.2.2) := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun φ _ => ?_
            rcases fin2_eq (s 0) with hs | hs
            · have hsm : ((s, φ) : GV1 m) • (x0, y0) =
                  (normV1 (φ x0.1.1, φ x0.1.2.1, φ x0.1.2.2),
                   normV1 (φ y0.1.1, φ y0.1.2.1, φ y0.1.2.2)) := by
                change (if s 0 = 0 then _ else _) = _; simp [hs]
              rw [hsm, ← hv_norm, ← hv_norm]
            · have hsm : ((s, φ) : GV1 m) • (x0, y0) =
                  (normV1 (φ y0.1.1, φ y0.1.2.1, φ y0.1.2.2),
                   normV1 (φ x0.1.1, φ x0.1.2.1, φ x0.1.2.2)) := by
                change (if s 0 = 0 then _ else _) = _; simp [hs]
              rw [hsm, ← hv_norm, ← hv_norm, Int.mul_comm]
        _ = 2 * ∑ φ : Equiv.Perm (Fin m),
              v1CutFn m vs k (φ x0.1.1) (φ x0.1.2.1) (φ x0.1.2.2) *
              v1CutFn m vs k (φ y0.1.1) (φ y0.1.2.1) (φ y0.1.2.2) := by
            have hs2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
            rw [hs2, Finset.sum_pair (by decide), two_mul]
    rw [← hm_xy]
    congr 1
    rw [Finset.mul_sum]
    have hswap : (∑ g : GV1 m, ∑ k ∈ Finset.range ws.size, ws[k]! * vCut0 k (g • (x0, y0)).1 * vCut0 k (g • (x0, y0)).2) =
        ∑ k ∈ Finset.range ws.size, ws[k]! * ∑ g : GV1 m, vCut0 k (g • (x0, y0)).1 * vCut0 k (g • (x0, y0)).2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => by ring
    rw [hswap]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsum_g k]; ring
  have hbridge : ∀ k,
      let qk : V1Flag m → V1Flag m → ℤ := fun x0 y0 =>
        ∑ φ : Equiv.Perm (Fin m),
          v1CutFn m vs k (φ x0.1.1) (φ x0.1.2.1) (φ x0.1.2.2) *
          v1CutFn m vs k (φ y0.1.1) (φ y0.1.2.1) (φ y0.1.2.2)
      v1S5Raw m (v1CutFn m vs k) p = 8 * (v1Splits15.map fun (v, a1, b1, a2, b2) =>
        qk (v1FlagOf hm p v a1 b1) (v1FlagOf hm p v a2 b2)).sum ∧
      v1D4Raw m (v1CutFn m vs k) p = 2 * (v1Pairs60.map fun (v, x, y, z) =>
        qk (v1FlagOf hm p v x y) (v1FlagOf hm p v x z)).sum ∧
      v1D3Raw m (v1CutFn m vs k) p = 4 * (v1Tris30.map fun (v, x, y) =>
        qk (v1FlagOf hm p v x y) (v1FlagOf hm p v x y)).sum := by
    intro k
    exact evalV1Pat5_bridge hm (v1CutFn m vs k) (v1CutFn_symm m vs k)
      _ (fun x y => Finset.sum_congr rfl fun φ _ => Int.mul_comm _ _)
      (fun _ _ => rfl) p hp
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [(hbridge _).1]
    calc (L_all : ℤ) * (2 * ∑ k ∈ Finset.range ws.size, ws[k]! * (8 * (v1Splits15.map fun (v, a1, b1, a2, b2) =>
            ∑ φ : Equiv.Perm (Fin m),
              v1CutFn m vs k (φ (v1FlagOf hm p v a1 b1).1.1) (φ (v1FlagOf hm p v a1 b1).1.2.1) (φ (v1FlagOf hm p v a1 b1).1.2.2) *
              v1CutFn m vs k (φ (v1FlagOf hm p v a2 b2).1.1) (φ (v1FlagOf hm p v a2 b2).1.2.1) (φ (v1FlagOf hm p v a2 b2).1.2.2)).sum))
        = 8 * (v1Splits15.map fun (v, a1, b1, a2, b2) =>
            (L_all : ℤ) * (2 * ∑ k ∈ Finset.range ws.size, ws[k]! * ∑ φ : Equiv.Perm (Fin m),
              v1CutFn m vs k (φ (v1FlagOf hm p v a1 b1).1.1) (φ (v1FlagOf hm p v a1 b1).1.2.1) (φ (v1FlagOf hm p v a1 b1).1.2.2) *
              v1CutFn m vs k (φ (v1FlagOf hm p v a2 b2).1.1) (φ (v1FlagOf hm p v a2 b2).1.2.1) (φ (v1FlagOf hm p v a2 b2).1.2.2))).sum := by
          have hmul8 : ∀ k, ws[k]! * (8 * (v1Splits15.map fun (v, a1, b1, a2, b2) =>
              ∑ φ : Equiv.Perm (Fin m),
                v1CutFn m vs k (φ (v1FlagOf hm p v a1 b1).1.1) (φ (v1FlagOf hm p v a1 b1).1.2.1) (φ (v1FlagOf hm p v a1 b1).1.2.2) *
                v1CutFn m vs k (φ (v1FlagOf hm p v a2 b2).1.1) (φ (v1FlagOf hm p v a2 b2).1.2.1) (φ (v1FlagOf hm p v a2 b2).1.2.2)).sum) =
              8 * (v1Splits15.map fun (v, a1, b1, a2, b2) => ws[k]! * ∑ φ : Equiv.Perm (Fin m),
                v1CutFn m vs k (φ (v1FlagOf hm p v a1 b1).1.1) (φ (v1FlagOf hm p v a1 b1).1.2.1) (φ (v1FlagOf hm p v a1 b1).1.2.2) *
                v1CutFn m vs k (φ (v1FlagOf hm p v a2 b2).1.1) (φ (v1FlagOf hm p v a2 b2).1.2.1) (φ (v1FlagOf hm p v a2 b2).1.2.2)).sum := by
            intro k; rw [list_sum_map_mul_left]; ring
          simp_rw [hmul8]
          rw [← Finset.mul_sum, mul_left_comm (2 : ℤ) 8, ← mul_assoc (L_all : ℤ) 8, mul_comm (L_all : ℤ) 8, mul_assoc 8]
          rw [← list_sum_map_sum_range, ← list_sum_map_mul_left, ← list_sum_map_mul_left]
      _ = 8 * (v1Splits15.map fun (v, a1, b1, a2, b2) =>
            (Fintype.card (GV1 m) : ℤ) * lookupQInt codes qint (canonV1Code (v1FlagOf hm p v a1 b1, v1FlagOf hm p v a2 b2))).sum := by
          congr 2; apply List.map_congr_left; intro ⟨v, a1, b1, a2, b2⟩ _; exact hq_mat _ _
      _ = (Fintype.card (GV1 m) : ℤ) * (8 * (evalV1Pat5 m hm codes qint p).1) := by
          rw [list_sum_map_mul_left]; unfold evalV1Pat5; ring
  · simp_rw [(hbridge _).2.1]
    calc (L_all : ℤ) * (2 * ∑ k ∈ Finset.range ws.size, ws[k]! * (2 * (v1Pairs60.map fun (v, x, y, z) =>
            ∑ φ : Equiv.Perm (Fin m),
              v1CutFn m vs k (φ (v1FlagOf hm p v x y).1.1) (φ (v1FlagOf hm p v x y).1.2.1) (φ (v1FlagOf hm p v x y).1.2.2) *
              v1CutFn m vs k (φ (v1FlagOf hm p v x z).1.1) (φ (v1FlagOf hm p v x z).1.2.1) (φ (v1FlagOf hm p v x z).1.2.2)).sum))
        = 2 * (v1Pairs60.map fun (v, x, y, z) =>
            (L_all : ℤ) * (2 * ∑ k ∈ Finset.range ws.size, ws[k]! * ∑ φ : Equiv.Perm (Fin m),
              v1CutFn m vs k (φ (v1FlagOf hm p v x y).1.1) (φ (v1FlagOf hm p v x y).1.2.1) (φ (v1FlagOf hm p v x y).1.2.2) *
              v1CutFn m vs k (φ (v1FlagOf hm p v x z).1.1) (φ (v1FlagOf hm p v x z).1.2.1) (φ (v1FlagOf hm p v x z).1.2.2))).sum := by
          have hmul2 : ∀ k, ws[k]! * (2 * (v1Pairs60.map fun (v, x, y, z) =>
              ∑ φ : Equiv.Perm (Fin m),
                v1CutFn m vs k (φ (v1FlagOf hm p v x y).1.1) (φ (v1FlagOf hm p v x y).1.2.1) (φ (v1FlagOf hm p v x y).1.2.2) *
                v1CutFn m vs k (φ (v1FlagOf hm p v x z).1.1) (φ (v1FlagOf hm p v x z).1.2.1) (φ (v1FlagOf hm p v x z).1.2.2)).sum) =
              2 * (v1Pairs60.map fun (v, x, y, z) => ws[k]! * ∑ φ : Equiv.Perm (Fin m),
                v1CutFn m vs k (φ (v1FlagOf hm p v x y).1.1) (φ (v1FlagOf hm p v x y).1.2.1) (φ (v1FlagOf hm p v x y).1.2.2) *
                v1CutFn m vs k (φ (v1FlagOf hm p v x z).1.1) (φ (v1FlagOf hm p v x z).1.2.1) (φ (v1FlagOf hm p v x z).1.2.2)).sum := by
            intro k; rw [list_sum_map_mul_left]; ring
          simp_rw [hmul2]
          rw [← Finset.mul_sum, mul_left_comm (2 : ℤ) 2, ← mul_assoc (L_all : ℤ) 2, mul_comm (L_all : ℤ) 2, mul_assoc 2]
          rw [← list_sum_map_sum_range, ← list_sum_map_mul_left, ← list_sum_map_mul_left]
      _ = 2 * (v1Pairs60.map fun (v, x, y, z) =>
            (Fintype.card (GV1 m) : ℤ) * lookupQInt codes qint (canonV1Code (v1FlagOf hm p v x y, v1FlagOf hm p v x z))).sum := by
          congr 2; apply List.map_congr_left; intro ⟨v, x, y, z⟩ _; exact hq_mat _ _
      _ = (Fintype.card (GV1 m) : ℤ) * (2 * (evalV1Pat5 m hm codes qint p).2.1) := by
          rw [list_sum_map_mul_left]; unfold evalV1Pat5; ring
  · simp_rw [(hbridge _).2.2]
    calc (L_all : ℤ) * (2 * ∑ k ∈ Finset.range ws.size, ws[k]! * (4 * (v1Tris30.map fun (v, x, y) =>
            ∑ φ : Equiv.Perm (Fin m),
              v1CutFn m vs k (φ (v1FlagOf hm p v x y).1.1) (φ (v1FlagOf hm p v x y).1.2.1) (φ (v1FlagOf hm p v x y).1.2.2) *
              v1CutFn m vs k (φ (v1FlagOf hm p v x y).1.1) (φ (v1FlagOf hm p v x y).1.2.1) (φ (v1FlagOf hm p v x y).1.2.2)).sum))
        = 4 * (v1Tris30.map fun (v, x, y) =>
            (L_all : ℤ) * (2 * ∑ k ∈ Finset.range ws.size, ws[k]! * ∑ φ : Equiv.Perm (Fin m),
              v1CutFn m vs k (φ (v1FlagOf hm p v x y).1.1) (φ (v1FlagOf hm p v x y).1.2.1) (φ (v1FlagOf hm p v x y).1.2.2) *
              v1CutFn m vs k (φ (v1FlagOf hm p v x y).1.1) (φ (v1FlagOf hm p v x y).1.2.1) (φ (v1FlagOf hm p v x y).1.2.2))).sum := by
          have hmul4 : ∀ k, ws[k]! * (4 * (v1Tris30.map fun (v, x, y) =>
              ∑ φ : Equiv.Perm (Fin m),
                v1CutFn m vs k (φ (v1FlagOf hm p v x y).1.1) (φ (v1FlagOf hm p v x y).1.2.1) (φ (v1FlagOf hm p v x y).1.2.2) *
                v1CutFn m vs k (φ (v1FlagOf hm p v x y).1.1) (φ (v1FlagOf hm p v x y).1.2.1) (φ (v1FlagOf hm p v x y).1.2.2)).sum) =
              4 * (v1Tris30.map fun (v, x, y) => ws[k]! * ∑ φ : Equiv.Perm (Fin m),
                v1CutFn m vs k (φ (v1FlagOf hm p v x y).1.1) (φ (v1FlagOf hm p v x y).1.2.1) (φ (v1FlagOf hm p v x y).1.2.2) *
                v1CutFn m vs k (φ (v1FlagOf hm p v x y).1.1) (φ (v1FlagOf hm p v x y).1.2.1) (φ (v1FlagOf hm p v x y).1.2.2)).sum := by
            intro k; rw [list_sum_map_mul_left]; ring
          simp_rw [hmul4]
          rw [← Finset.mul_sum, mul_left_comm (2 : ℤ) 4, ← mul_assoc (L_all : ℤ) 4, mul_comm (L_all : ℤ) 4, mul_assoc 4]
          rw [← list_sum_map_sum_range, ← list_sum_map_mul_left, ← list_sum_map_mul_left]
      _ = 4 * (v1Tris30.map fun (v, x, y) =>
            (Fintype.card (GV1 m) : ℤ) * lookupQInt codes qint (canonV1Code (v1FlagOf hm p v x y, v1FlagOf hm p v x y))).sum := by
          congr 2; apply List.map_congr_left; intro ⟨v, x, y⟩ _; exact hq_mat _ _
      _ = (Fintype.card (GV1 m) : ℤ) * (4 * (evalV1Pat5 m hm codes qint p).2.2) := by
          rw [list_sum_map_mul_left]; unfold evalV1Pat5; ring

private lemma foldl_triList10_sum_form {m : ℕ} (hm3 : 3 ≤ m)
    (q_mono q_bi q_rain : V3Flag m → V3Flag m → ℤ) (p : Pat5) :
    let hm : 0 < m := by omega
    (triList10.foldl (fun (acc : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) t =>
      let (u0, u1, u2, v3, v4) := t
      let c01 := edgeFin hm p u0 u1
      let c02 := edgeFin hm p u0 u2
      let c12 := edgeFin hm p u1 u2
      if c01 = c02 ∧ c02 = c12 then
        let mp := permMono (by omega) c01
        let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
        let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
        ((acc.1.1 + q_mono f1 f2, acc.1.2 + (q_mono f1 f1 + q_mono f2 f2)), acc.2)
      else if c01 = c02 ∨ c01 = c12 ∨ c02 = c12 then
        let (x0, x1, x2, ceq, cdiff) :=
          if c01 = c02 then (u1, u2, u0, c01, c12)
          else if c01 = c12 then (u0, u2, u1, c01, c02)
          else (u0, u1, u2, c02, c01)
        let mp := permBi (by omega) ceq cdiff
        let f1 : V3Flag m := (mp (edgeFin hm p v3 x0), mp (edgeFin hm p v3 x1), mp (edgeFin hm p v3 x2))
        let f2 : V3Flag m := (mp (edgeFin hm p v4 x0), mp (edgeFin hm p v4 x1), mp (edgeFin hm p v4 x2))
        (acc.1, (acc.2.1.1 + q_bi f1 f2, acc.2.1.2 + (q_bi f1 f1 + q_bi f2 f2)), acc.2.2)
      else
        let mp := permRain hm3 c01 c02 c12
        let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
        let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
        (acc.1, acc.2.1, (acc.2.2.1 + q_rain f1 f2, acc.2.2.2 + (q_rain f1 f1 + q_rain f2 f2))))
      ((0, 0), (0, 0), (0, 0))) =
    ((∑ idx : Fin 10,
        let (u0, u1, u2, v3, v4) := triGet idx
        let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
        if c01 = c02 ∧ c02 = c12 then
          let mp := permMono (by omega) c01
          q_mono (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
                 (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
        else 0,
      ∑ idx : Fin 10,
        let (u0, u1, u2, v3, v4) := triGet idx
        let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
        if c01 = c02 ∧ c02 = c12 then
          let mp := permMono (by omega) c01
          let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
          let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
          q_mono f1 f1 + q_mono f2 f2
        else 0),
     (∑ idx : Fin 10,
        let (u0, u1, u2, v3, v4) := triGet idx
        let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
        if ¬ (c01 = c02 ∧ c02 = c12) ∧ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
          let (x0, x1, x2, ceq, cdiff) :=
            if c01 = c02 then (u1, u2, u0, c01, c12)
            else if c01 = c12 then (u0, u2, u1, c01, c02)
            else (u0, u1, u2, c02, c01)
          let mp := permBi (by omega) ceq cdiff
          q_bi (mp (edgeFin hm p v3 x0), mp (edgeFin hm p v3 x1), mp (edgeFin hm p v3 x2))
               (mp (edgeFin hm p v4 x0), mp (edgeFin hm p v4 x1), mp (edgeFin hm p v4 x2))
        else 0,
      ∑ idx : Fin 10,
        let (u0, u1, u2, v3, v4) := triGet idx
        let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
        if ¬ (c01 = c02 ∧ c02 = c12) ∧ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
          let (x0, x1, x2, ceq, cdiff) :=
            if c01 = c02 then (u1, u2, u0, c01, c12)
            else if c01 = c12 then (u0, u2, u1, c01, c02)
            else (u0, u1, u2, c02, c01)
          let mp := permBi (by omega) ceq cdiff
          let f1 : V3Flag m := (mp (edgeFin hm p v3 x0), mp (edgeFin hm p v3 x1), mp (edgeFin hm p v3 x2))
          let f2 : V3Flag m := (mp (edgeFin hm p v4 x0), mp (edgeFin hm p v4 x1), mp (edgeFin hm p v4 x2))
          q_bi f1 f1 + q_bi f2 f2
        else 0),
     (∑ idx : Fin 10,
        let (u0, u1, u2, v3, v4) := triGet idx
        let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
        if ¬ (c01 = c02 ∧ c02 = c12) ∧ ¬ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
          let mp := permRain hm3 c01 c02 c12
          q_rain (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
                 (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
        else 0,
      ∑ idx : Fin 10,
        let (u0, u1, u2, v3, v4) := triGet idx
        let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
        if ¬ (c01 = c02 ∧ c02 = c12) ∧ ¬ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
          let mp := permRain hm3 c01 c02 c12
          let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
          let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
          q_rain f1 f1 + q_rain f2 f2
        else 0)) := by
  intro hm
  let fstep : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) → Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 → (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
    fun acc t =>
      let (u0, u1, u2, v3, v4) := t
      let c01 := edgeFin hm p u0 u1
      let c02 := edgeFin hm p u0 u2
      let c12 := edgeFin hm p u1 u2
      if c01 = c02 ∧ c02 = c12 then
        let mp := permMono (by omega) c01
        let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
        let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
        ((acc.1.1 + q_mono f1 f2, acc.1.2 + (q_mono f1 f1 + q_mono f2 f2)), acc.2)
      else if c01 = c02 ∨ c01 = c12 ∨ c02 = c12 then
        let (x0, x1, x2, ceq, cdiff) :=
          if c01 = c02 then (u1, u2, u0, c01, c12)
          else if c01 = c12 then (u0, u2, u1, c01, c02)
          else (u0, u1, u2, c02, c01)
        let mp := permBi (by omega) ceq cdiff
        let f1 : V3Flag m := (mp (edgeFin hm p v3 x0), mp (edgeFin hm p v3 x1), mp (edgeFin hm p v3 x2))
        let f2 : V3Flag m := (mp (edgeFin hm p v4 x0), mp (edgeFin hm p v4 x1), mp (edgeFin hm p v4 x2))
        (acc.1, (acc.2.1.1 + q_bi f1 f2, acc.2.1.2 + (q_bi f1 f1 + q_bi f2 f2)), acc.2.2)
      else
        let mp := permRain hm3 c01 c02 c12
        let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
        let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
        (acc.1, acc.2.1, (acc.2.2.1 + q_rain f1 f2, acc.2.2.2 + (q_rain f1 f1 + q_rain f2 f2)))
  have hst := foldl_v3_split fstep
    (fun t => let (u0, u1, u2, v3, v4) := t; let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
      if c01 = c02 ∧ c02 = c12 then let mp := permMono (by omega) c01
        q_mono (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
               (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2)) else 0)
    (fun t => let (u0, u1, u2, v3, v4) := t; let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
      if c01 = c02 ∧ c02 = c12 then let mp := permMono (by omega) c01
        let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
        let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
        q_mono f1 f1 + q_mono f2 f2 else 0)
    (fun t => let (u0, u1, u2, v3, v4) := t; let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
      if ¬ (c01 = c02 ∧ c02 = c12) ∧ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
        let (x0, x1, x2, ceq, cdiff) := if c01 = c02 then (u1, u2, u0, c01, c12) else if c01 = c12 then (u0, u2, u1, c01, c02) else (u0, u1, u2, c02, c01)
        let mp := permBi (by omega) ceq cdiff
        q_bi (mp (edgeFin hm p v3 x0), mp (edgeFin hm p v3 x1), mp (edgeFin hm p v3 x2))
             (mp (edgeFin hm p v4 x0), mp (edgeFin hm p v4 x1), mp (edgeFin hm p v4 x2)) else 0)
    (fun t => let (u0, u1, u2, v3, v4) := t; let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
      if ¬ (c01 = c02 ∧ c02 = c12) ∧ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
        let (x0, x1, x2, ceq, cdiff) := if c01 = c02 then (u1, u2, u0, c01, c12) else if c01 = c12 then (u0, u2, u1, c01, c02) else (u0, u1, u2, c02, c01)
        let mp := permBi (by omega) ceq cdiff
        let f1 : V3Flag m := (mp (edgeFin hm p v3 x0), mp (edgeFin hm p v3 x1), mp (edgeFin hm p v3 x2))
        let f2 : V3Flag m := (mp (edgeFin hm p v4 x0), mp (edgeFin hm p v4 x1), mp (edgeFin hm p v4 x2))
        q_bi f1 f1 + q_bi f2 f2 else 0)
    (fun t => let (u0, u1, u2, v3, v4) := t; let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
      if ¬ (c01 = c02 ∧ c02 = c12) ∧ ¬ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then let mp := permRain hm3 c01 c02 c12
        q_rain (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
               (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2)) else 0)
    (fun t => let (u0, u1, u2, v3, v4) := t; let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
      if ¬ (c01 = c02 ∧ c02 = c12) ∧ ¬ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then let mp := permRain hm3 c01 c02 c12
        let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
        let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
        q_rain f1 f1 + q_rain f2 f2 else 0)
    (fun acc t => by
      rcases t with ⟨u0, u1, u2, v3, v4⟩
      dsimp only [fstep]
      by_cases h1 : edgeFin hm p u0 u1 = edgeFin hm p u0 u2 ∧ edgeFin hm p u0 u2 = edgeFin hm p u1 u2
      · simp [h1]
      · by_cases h2 : edgeFin hm p u0 u1 = edgeFin hm p u0 u2 ∨
                      edgeFin hm p u0 u1 = edgeFin hm p u1 u2 ∨
                      edgeFin hm p u0 u2 = edgeFin hm p u1 u2
        · simp [h1, h2]
        · simp [h1, h2]) triList10 ((0, 0), (0, 0), (0, 0))
  change triList10.foldl fstep ((0, 0), (0, 0), (0, 0)) = _
  rw [hst]
  simp only [zero_add, foldl_triList10_eq_sum]

private noncomputable def qkMono (m : ℕ) (hm3 : 3 ≤ m) (vs : Array (Array ℤ)) (k : ℕ) (x0 y0 : V3Flag m) : ℤ :=
  ∑ g : GMono m,
    let q := v3Smul hm3 false g.1 g.2.1 g.2.2.1 (x0, y0)
    v3CutFn m vs k q.1.1 q.1.2.1 q.1.2.2 * v3CutFn m vs k q.2.1 q.2.2.1 q.2.2.2

private lemma qkMono_symm (m : ℕ) (hm3 : 3 ≤ m) (vs : Array (Array ℤ)) (k : ℕ) (x y : V3Flag m) :
    qkMono m hm3 vs k x y = qkMono m hm3 vs k y x := by
  unfold qkMono
  simp_rw [Fintype.sum_prod_type]
  refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap (0 : Fin 2) 1)) _ _ fun s => ?_
  refine Finset.sum_congr rfl fun vp _ => Finset.sum_congr rfl fun τ _ => ?_
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases fin2_eq (s 0) with hs | hs
  · have hs' : ((Equiv.mulLeft (Equiv.swap (0 : Fin 2) 1)) s) 0 = 1 := by
      change (Equiv.swap (0 : Fin 2) 1 * s) 0 = 1
      simp [Equiv.Perm.mul_apply, hs]
    simp only [v3Smul, hs, hs', ↓reduceIte, h10]
  · have hs' : ((Equiv.mulLeft (Equiv.swap (0 : Fin 2) 1)) s) 0 = 0 := by
      change (Equiv.swap (0 : Fin 2) 1 * s) 0 = 0
      simp [Equiv.Perm.mul_apply, hs]
    simp only [v3Smul, hs, hs', ↓reduceIte, h10]

private noncomputable def qkBi (m : ℕ) (hm3 : 3 ≤ m) (vs : Array (Array ℤ)) (k : ℕ) (x0 y0 : V3Flag m) : ℤ :=
  ∑ g : GBi m,
    let q := v3Smul hm3 false g.1 (perm3Of2 g.2.1) g.2.2.1 (x0, y0)
    v3CutFn m vs k q.1.1 q.1.2.1 q.1.2.2 * v3CutFn m vs k q.2.1 q.2.2.1 q.2.2.2

private lemma qkBi_symm (m : ℕ) (hm3 : 3 ≤ m) (vs : Array (Array ℤ)) (k : ℕ) (x y : V3Flag m) :
    qkBi m hm3 vs k x y = qkBi m hm3 vs k y x := by
  unfold qkBi
  simp_rw [Fintype.sum_prod_type]
  refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap (0 : Fin 2) 1)) _ _ fun s => ?_
  refine Finset.sum_congr rfl fun vp _ => Finset.sum_congr rfl fun τ _ => ?_
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases fin2_eq (s 0) with hs | hs
  · have hs' : ((Equiv.mulLeft (Equiv.swap (0 : Fin 2) 1)) s) 0 = 1 := by
      change (Equiv.swap (0 : Fin 2) 1 * s) 0 = 1
      simp [Equiv.Perm.mul_apply, hs]
    simp only [v3Smul, hs, hs', ↓reduceIte, h10]
  · have hs' : ((Equiv.mulLeft (Equiv.swap (0 : Fin 2) 1)) s) 0 = 0 := by
      change (Equiv.swap (0 : Fin 2) 1 * s) 0 = 0
      simp [Equiv.Perm.mul_apply, hs]
    simp only [v3Smul, hs, hs', ↓reduceIte, h10]

private noncomputable def qkRain (m : ℕ) (hm3 : 3 ≤ m) (vs : Array (Array ℤ)) (k : ℕ) (x0 y0 : V3Flag m) : ℤ :=
  ∑ g : GRain m,
    let q := v3Smul hm3 true g.1 g.2.1 g.2.2.1 (x0, y0)
    v3CutFn m vs k q.1.1 q.1.2.1 q.1.2.2 * v3CutFn m vs k q.2.1 q.2.2.1 q.2.2.2

private lemma qkRain_symm (m : ℕ) (hm3 : 3 ≤ m) (vs : Array (Array ℤ)) (k : ℕ) (x y : V3Flag m) :
    qkRain m hm3 vs k x y = qkRain m hm3 vs k y x := by
  unfold qkRain
  simp_rw [Fintype.sum_prod_type]
  refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap (0 : Fin 2) 1)) _ _ fun s => ?_
  refine Finset.sum_congr rfl fun vp _ => Finset.sum_congr rfl fun τ _ => ?_
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases fin2_eq (s 0) with hs | hs
  · have hs' : ((Equiv.mulLeft (Equiv.swap (0 : Fin 2) 1)) s) 0 = 1 := by
      change (Equiv.swap (0 : Fin 2) 1 * s) 0 = 1
      simp [Equiv.Perm.mul_apply, hs]
    simp only [v3Smul, hs, hs', ↓reduceIte, h10]
  · have hs' : ((Equiv.mulLeft (Equiv.swap (0 : Fin 2) 1)) s) 0 = 0 := by
      change (Equiv.swap (0 : Fin 2) 1 * s) 0 = 0
      simp [Equiv.Perm.mul_apply, hs]
    simp only [v3Smul, hs, hs', ↓reduceIte, h10]

set_option maxHeartbeats 800000 in
private lemma evalV3Pat5_sum_eq {m : ℕ} (hm3 : 3 ≤ m)
    (codesM : Array ℕ) (qintM : Array ℤ)
    (codesB : Array ℕ) (qintB : Array ℤ)
    (codesR : Array ℕ) (qintR : Array ℤ) (p : Pat5) :
    let hm : 0 < m := by omega
    evalV3Pat5 m hm codesM qintM codesB qintB codesR qintR p =
      ((∑ idx : Fin 10, let (u0, u1, u2, v3, v4) := triGet idx
          let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
          if c01 = c02 ∧ c02 = c12 then let mp := permMono (by omega) c01
            let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
            let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
            lookupQInt codesM qintM (canonV3Code 0 (f1, f2)) else 0,
        ∑ idx : Fin 10, let (u0, u1, u2, v3, v4) := triGet idx
          let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
          if c01 = c02 ∧ c02 = c12 then let mp := permMono (by omega) c01
            let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
            let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
            lookupQInt codesM qintM (canonV3Code 0 (f1, f1)) + lookupQInt codesM qintM (canonV3Code 0 (f2, f2)) else 0),
       (∑ idx : Fin 10, let (u0, u1, u2, v3, v4) := triGet idx
          let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
          if ¬ (c01 = c02 ∧ c02 = c12) ∧ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
            let (x0, x1, x2, ceq, cdiff) := if c01 = c02 then (u1, u2, u0, c01, c12) else if c01 = c12 then (u0, u2, u1, c01, c02) else (u0, u1, u2, c02, c01)
            let mp := permBi (by omega) ceq cdiff
            let f1 : V3Flag m := (mp (edgeFin hm p v3 x0), mp (edgeFin hm p v3 x1), mp (edgeFin hm p v3 x2))
            let f2 : V3Flag m := (mp (edgeFin hm p v4 x0), mp (edgeFin hm p v4 x1), mp (edgeFin hm p v4 x2))
            lookupQInt codesB qintB (canonV3Code 1 (f1, f2)) else 0,
        ∑ idx : Fin 10, let (u0, u1, u2, v3, v4) := triGet idx
          let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
          if ¬ (c01 = c02 ∧ c02 = c12) ∧ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
            let (x0, x1, x2, ceq, cdiff) := if c01 = c02 then (u1, u2, u0, c01, c12) else if c01 = c12 then (u0, u2, u1, c01, c02) else (u0, u1, u2, c02, c01)
            let mp := permBi (by omega) ceq cdiff
            let f1 : V3Flag m := (mp (edgeFin hm p v3 x0), mp (edgeFin hm p v3 x1), mp (edgeFin hm p v3 x2))
            let f2 : V3Flag m := (mp (edgeFin hm p v4 x0), mp (edgeFin hm p v4 x1), mp (edgeFin hm p v4 x2))
            lookupQInt codesB qintB (canonV3Code 1 (f1, f1)) + lookupQInt codesB qintB (canonV3Code 1 (f2, f2)) else 0),
       (∑ idx : Fin 10, let (u0, u1, u2, v3, v4) := triGet idx
          let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
          if ¬ (c01 = c02 ∧ c02 = c12) ∧ ¬ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
            let mp := permRain hm3 c01 c02 c12
            let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
            let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
            lookupQInt codesR qintR (canonV3Code 2 (f1, f2)) else 0,
        ∑ idx : Fin 10, let (u0, u1, u2, v3, v4) := triGet idx
          let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
          if ¬ (c01 = c02 ∧ c02 = c12) ∧ ¬ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
            let mp := permRain hm3 c01 c02 c12
            let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
            let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
            lookupQInt codesR qintR (canonV3Code 2 (f1, f1)) + lookupQInt codesR qintR (canonV3Code 2 (f2, f2)) else 0)) := by
  intro hm
  have hev := evalV3Pat5_eq hm3 codesM qintM codesB qintB codesR qintR p
  dsimp only at hev
  erw [foldl_triList10_sum_form hm3
    (fun f1 f2 => lookupQInt codesM qintM (canonV3Code 0 (f1, f2)))
    (fun f1 f2 => lookupQInt codesB qintB (canonV3Code 1 (f1, f2)))
    (fun f1 f2 => lookupQInt codesR qintR (canonV3Code 2 (f1, f2))) p] at hev
  exact hev

set_option maxHeartbeats 1600000 in
/-- Generic shard-weighted `mono` evaluation soundness theorem (reusable for any `m ≥ 3`). -/
theorem mono_shards_eval_sound (m : ℕ) [NeZero m] (hm3 : 3 ≤ m)
    (ws : Array ℤ) (vs : Array (Array ℤ))
    (codes : Array ℕ) (hsort : checkSorted codes = true)
    (L_all : ℕ) (sizes : Array ℕ) (qnum qint : Array ℤ)
    (hsz : codes.size = sizes.size) (hscale : checkQIntScale L_all sizes qnum qint = true)
    (ranges : List (ℕ × ℕ)) (hranges : checkRangesCover 0 (v3FlagsArr m).size ranges = true)
    (cnts : List (Array ℕ)) (qsums : List (Array ℤ))
    (htot : checkShardsTotal cnts qsums sizes qnum = true)
    (hlen : cnts.length = ranges.length ∧ qsums.length = ranges.length)
    (hshards : ∀ idx, idx < ranges.length →
      checkShardAcc (fun x y => canonV3Code 0 (x, y)) (v3FlagsArr m) ws vs codes ranges[idx]!.1 ranges[idx]!.2 cnts[idx]! qsums[idx]! = true)
    (codesB : Array ℕ) (qintB : Array ℤ) (codesR : Array ℕ) (qintR : Array ℤ)
    (p : Pat5) (hp : p.Valid m) :
    let hm : 0 < m := by omega
    let hm1 : 1 ≤ m := by omega
    let ev := evalV3Pat5 m hm codes qint codesB qintB codesR qintR p
    ((L_all : ℤ) * (∑ k ∈ Finset.range ws.size, ws[k]! * v3S5Raw m (triMatchMono m hm1) (v3CutFn m vs k) p) =
      (Fintype.card (GMono m) : ℤ) * ev.1.1) ∧
    ((L_all : ℤ) * (∑ k ∈ Finset.range ws.size, ws[k]! * (2 * v3D4Raw m (triMatchMono m hm1) (v3CutFn m vs k) p)) =
      (Fintype.card (GMono m) : ℤ) * ev.1.2) := by
  intro hm hm1 ev
  let : MulAction (GMono m) (V3Flag m × V3Flag m) := instMulActionGMono m hm3
  have hmat := orbitMatrix_shards_sound (G := GMono m) (α := V3Flag m)
    (v3FlagsArr m) v3Flags_mem (v3Flags_nodup m)
    (fun x y => canonV3Code 0 (x, y)) (canonV3Code_symm hm3 0)
    (fun g xy => canonMono_smul hm3 g xy) (fun p q => canonMono_trans hm3 p q)
    ws vs codes hsort L_all sizes qnum qint hsz hscale ranges hranges cnts qsums htot hlen hshards
  dsimp only at hmat
  have hq_mat : ∀ x0 y0 : V3Flag m,
      (L_all : ℤ) * ∑ k ∈ Finset.range ws.size, ws[k]! * qkMono m hm3 vs k x0 y0 =
      (Fintype.card (GMono m) : ℤ) * lookupQInt codes qint (canonV3Code 0 (x0, y0)) := by
    intro x0 y0
    have hcut_g : ∀ k (g : GMono m),
        (let q := v3Smul hm3 false g.1 g.2.1 g.2.2.1 (x0, y0)
         v3CutFn m vs k q.1.1 q.1.2.1 q.1.2.2 * v3CutFn m vs k q.2.1 q.2.2.1 q.2.2.2) =
        (vs[k]!)[((finArrayEquiv (v3FlagsArr m) v3Flags_mem (v3Flags_nodup m)).symm (g • (x0, y0)).1).val]! *
        (vs[k]!)[((finArrayEquiv (v3FlagsArr m) v3Flags_mem (v3Flags_nodup m)).symm (g • (x0, y0)).2).val]! :=
      fun _ _ => rfl
    simp_rw [qkMono, hcut_g]
    have hm_xy := hmat x0 y0
    rw [← hm_xy]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => (mul_assoc _ _ _).symm
  have hbridge : ∀ k,
      v3S5Raw m (triMatchMono m hm1) (v3CutFn m vs k) p =
        (∑ idx : Fin 10, let (u0, u1, u2, v3, v4) := triGet idx
          let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
          if c01 = c02 ∧ c02 = c12 then let mp := permMono hm1 c01
            qkMono m hm3 vs k
               (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
               (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2)) else 0) ∧
      2 * v3D4Raw m (triMatchMono m hm1) (v3CutFn m vs k) p =
        (∑ idx : Fin 10, let (u0, u1, u2, v3, v4) := triGet idx
          let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
          if c01 = c02 ∧ c02 = c12 then let mp := permMono hm1 c01
            let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
            let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
            qkMono m hm3 vs k f1 f1 + qkMono m hm3 vs k f2 f2 else 0) := by
    intro k
    have hb := evalV3Pat5_bridge hm3 (v3CutFn m vs k) (fun _ _ _ => 0) (fun _ _ _ => 0)
      (qkMono m hm3 vs k) (qkMono_symm m hm3 vs k) (fun _ _ => rfl) (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => by simp)
      (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => by simp) p hp
    dsimp only at hb
    erw [foldl_triList10_sum_form hm3 (qkMono m hm3 vs k) (fun _ _ => 0) (fun _ _ => 0) p] at hb
    exact ⟨hb.1, hb.2.1⟩
  have hev := evalV3Pat5_sum_eq hm3 codes qint codesB qintB codesR qintR p
  dsimp only at hev
  dsimp only [ev]
  rw [hev]
  refine ⟨?_, ?_⟩
  · simp_rw [(hbridge _).1]
    conv_lhs => arg 2; arg 2; ext k; rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    generalize triGet idx = t
    rcases t with ⟨u0, u1, u2, v3, v4⟩
    dsimp only
    by_cases hc : edgeFin hm p u0 u1 = edgeFin hm p u0 u2 ∧ edgeFin hm p u0 u2 = edgeFin hm p u1 u2
    · simp_rw [if_pos hc]
      exact hq_mat _ _
    · simp_rw [if_neg hc]
      simp
  · simp_rw [(hbridge _).2]
    conv_lhs => arg 2; arg 2; ext k; rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    generalize triGet idx = t
    rcases t with ⟨u0, u1, u2, v3, v4⟩
    dsimp only
    by_cases hc : edgeFin hm p u0 u1 = edgeFin hm p u0 u2 ∧ edgeFin hm p u0 u2 = edgeFin hm p u1 u2
    · simp_rw [if_pos hc, mul_add]
      rw [Finset.sum_add_distrib, mul_add, hq_mat, hq_mat]
    · simp_rw [if_neg hc]
      simp

set_option maxHeartbeats 1600000 in
/-- Generic shard-weighted `bi` evaluation soundness theorem (reusable for any `m ≥ 3`). -/
theorem bi_shards_eval_sound (m : ℕ) [NeZero m] (hm3 : 3 ≤ m)
    (ws : Array ℤ) (vs : Array (Array ℤ))
    (codes : Array ℕ) (hsort : checkSorted codes = true)
    (L_all : ℕ) (sizes : Array ℕ) (qnum qint : Array ℤ)
    (hsz : codes.size = sizes.size) (hscale : checkQIntScale L_all sizes qnum qint = true)
    (ranges : List (ℕ × ℕ)) (hranges : checkRangesCover 0 (v3FlagsArr m).size ranges = true)
    (cnts : List (Array ℕ)) (qsums : List (Array ℤ))
    (htot : checkShardsTotal cnts qsums sizes qnum = true)
    (hlen : cnts.length = ranges.length ∧ qsums.length = ranges.length)
    (hshards : ∀ idx, idx < ranges.length →
      checkShardAcc (fun x y => canonV3Code 1 (x, y)) (v3FlagsArr m) ws vs codes ranges[idx]!.1 ranges[idx]!.2 cnts[idx]! qsums[idx]! = true)
    (codesM : Array ℕ) (qintM : Array ℤ) (codesR : Array ℕ) (qintR : Array ℤ)
    (p : Pat5) (hp : p.Valid m) :
    let hm : 0 < m := by omega
    let hm2 : 2 ≤ m := by omega
    let ev := evalV3Pat5 m hm codesM qintM codes qint codesR qintR p
    ((L_all : ℤ) * (∑ k ∈ Finset.range ws.size, ws[k]! * v3S5Raw m (triMatchBi m hm2) (v3CutFn m vs k) p) =
      (Fintype.card (GBi m) : ℤ) * ev.2.1.1) ∧
    ((L_all : ℤ) * (∑ k ∈ Finset.range ws.size, ws[k]! * (2 * v3D4Raw m (triMatchBi m hm2) (v3CutFn m vs k) p)) =
      (Fintype.card (GBi m) : ℤ) * ev.2.1.2) := by
  intro hm hm2 ev
  let : MulAction (GBi m) (V3Flag m × V3Flag m) := instMulActionGBi m hm3
  have hmat := orbitMatrix_shards_sound (G := GBi m) (α := V3Flag m)
    (v3FlagsArr m) v3Flags_mem (v3Flags_nodup m)
    (fun x y => canonV3Code 1 (x, y)) (canonV3Code_symm hm3 1)
    (fun g xy => canonBi_smul hm3 g xy) (fun p q => canonBi_trans hm3 p q)
    ws vs codes hsort L_all sizes qnum qint hsz hscale ranges hranges cnts qsums htot hlen hshards
  dsimp only at hmat
  have hq_mat : ∀ x0 y0 : V3Flag m,
      (L_all : ℤ) * ∑ k ∈ Finset.range ws.size, ws[k]! * qkBi m hm3 vs k x0 y0 =
      (Fintype.card (GBi m) : ℤ) * lookupQInt codes qint (canonV3Code 1 (x0, y0)) := by
    intro x0 y0
    have hcut_g : ∀ k (g : GBi m),
        (let q := v3Smul hm3 false g.1 (perm3Of2 g.2.1) g.2.2.1 (x0, y0)
         v3CutFn m vs k q.1.1 q.1.2.1 q.1.2.2 * v3CutFn m vs k q.2.1 q.2.2.1 q.2.2.2) =
        (vs[k]!)[((finArrayEquiv (v3FlagsArr m) v3Flags_mem (v3Flags_nodup m)).symm (g • (x0, y0)).1).val]! *
        (vs[k]!)[((finArrayEquiv (v3FlagsArr m) v3Flags_mem (v3Flags_nodup m)).symm (g • (x0, y0)).2).val]! :=
      fun _ _ => rfl
    simp_rw [qkBi, hcut_g]
    have hm_xy := hmat x0 y0
    rw [← hm_xy]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => (mul_assoc _ _ _).symm
  have hbridge : ∀ k,
      v3S5Raw m (triMatchBi m hm2) (v3CutFn m vs k) p =
        (∑ idx : Fin 10, let (u0, u1, u2, v3, v4) := triGet idx
          let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
          if ¬ (c01 = c02 ∧ c02 = c12) ∧ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
            let (x0, x1, x2, ceq, cdiff) :=
              if c01 = c02 then (u1, u2, u0, c01, c12)
              else if c01 = c12 then (u0, u2, u1, c01, c02)
              else (u0, u1, u2, c02, c01)
            let mp := permBi hm2 ceq cdiff
            qkBi m hm3 vs k
               (mp (edgeFin hm p v3 x0), mp (edgeFin hm p v3 x1), mp (edgeFin hm p v3 x2))
               (mp (edgeFin hm p v4 x0), mp (edgeFin hm p v4 x1), mp (edgeFin hm p v4 x2)) else 0) ∧
      2 * v3D4Raw m (triMatchBi m hm2) (v3CutFn m vs k) p =
        (∑ idx : Fin 10, let (u0, u1, u2, v3, v4) := triGet idx
          let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
          if ¬ (c01 = c02 ∧ c02 = c12) ∧ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
            let (x0, x1, x2, ceq, cdiff) :=
              if c01 = c02 then (u1, u2, u0, c01, c12)
              else if c01 = c12 then (u0, u2, u1, c01, c02)
              else (u0, u1, u2, c02, c01)
            let mp := permBi hm2 ceq cdiff
            let f1 : V3Flag m := (mp (edgeFin hm p v3 x0), mp (edgeFin hm p v3 x1), mp (edgeFin hm p v3 x2))
            let f2 : V3Flag m := (mp (edgeFin hm p v4 x0), mp (edgeFin hm p v4 x1), mp (edgeFin hm p v4 x2))
            qkBi m hm3 vs k f1 f1 + qkBi m hm3 vs k f2 f2 else 0) := by
    intro k
    have hb := evalV3Pat5_bridge hm3 (fun _ _ _ => 0) (v3CutFn m vs k) (fun _ _ _ => 0)
      (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => by simp)
      (qkBi m hm3 vs k) (qkBi_symm m hm3 vs k) (fun _ _ => rfl)
      (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => by simp) p hp
    dsimp only at hb
    erw [foldl_triList10_sum_form hm3 (fun _ _ => 0) (qkBi m hm3 vs k) (fun _ _ => 0) p] at hb
    exact ⟨hb.2.2.1, hb.2.2.2.1⟩
  have hev := evalV3Pat5_sum_eq hm3 codesM qintM codes qint codesR qintR p
  dsimp only at hev
  dsimp only [ev]
  rw [hev]
  refine ⟨?_, ?_⟩
  · simp_rw [(hbridge _).1]
    conv_lhs => arg 2; arg 2; ext k; rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    generalize triGet idx = t
    rcases t with ⟨u0, u1, u2, v3, v4⟩
    dsimp only
    by_cases hc : ¬ (edgeFin hm p u0 u1 = edgeFin hm p u0 u2 ∧ edgeFin hm p u0 u2 = edgeFin hm p u1 u2) ∧
        (edgeFin hm p u0 u1 = edgeFin hm p u0 u2 ∨ edgeFin hm p u0 u1 = edgeFin hm p u1 u2 ∨ edgeFin hm p u0 u2 = edgeFin hm p u1 u2)
    · simp_rw [if_pos hc]
      exact hq_mat _ _
    · simp_rw [if_neg hc]
      simp
  · simp_rw [(hbridge _).2]
    conv_lhs => arg 2; arg 2; ext k; rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    generalize triGet idx = t
    rcases t with ⟨u0, u1, u2, v3, v4⟩
    dsimp only
    by_cases hc : ¬ (edgeFin hm p u0 u1 = edgeFin hm p u0 u2 ∧ edgeFin hm p u0 u2 = edgeFin hm p u1 u2) ∧
        (edgeFin hm p u0 u1 = edgeFin hm p u0 u2 ∨ edgeFin hm p u0 u1 = edgeFin hm p u1 u2 ∨ edgeFin hm p u0 u2 = edgeFin hm p u1 u2)
    · simp_rw [if_pos hc, mul_add]
      rw [Finset.sum_add_distrib, mul_add, hq_mat, hq_mat]
    · simp_rw [if_neg hc]
      simp

set_option maxHeartbeats 1600000 in
/-- Generic shard-weighted `rain` evaluation soundness theorem (reusable for any `m ≥ 3`). -/
theorem rain_shards_eval_sound (m : ℕ) [NeZero m] (hm3 : 3 ≤ m)
    (ws : Array ℤ) (vs : Array (Array ℤ))
    (codes : Array ℕ) (hsort : checkSorted codes = true)
    (L_all : ℕ) (sizes : Array ℕ) (qnum qint : Array ℤ)
    (hsz : codes.size = sizes.size) (hscale : checkQIntScale L_all sizes qnum qint = true)
    (ranges : List (ℕ × ℕ)) (hranges : checkRangesCover 0 (v3FlagsArr m).size ranges = true)
    (cnts : List (Array ℕ)) (qsums : List (Array ℤ))
    (htot : checkShardsTotal cnts qsums sizes qnum = true)
    (hlen : cnts.length = ranges.length ∧ qsums.length = ranges.length)
    (hshards : ∀ idx, idx < ranges.length →
      checkShardAcc (fun x y => canonV3Code 2 (x, y)) (v3FlagsArr m) ws vs codes ranges[idx]!.1 ranges[idx]!.2 cnts[idx]! qsums[idx]! = true)
    (codesM : Array ℕ) (qintM : Array ℤ) (codesB : Array ℕ) (qintB : Array ℤ)
    (p : Pat5) (hp : p.Valid m) :
    let hm : 0 < m := by omega
    let ev := evalV3Pat5 m hm codesM qintM codesB qintB codes qint p
    ((L_all : ℤ) * (∑ k ∈ Finset.range ws.size, ws[k]! * v3S5Raw m (triMatchRain m hm3) (v3CutFn m vs k) p) =
      (Fintype.card (GRain m) : ℤ) * ev.2.2.1) ∧
    ((L_all : ℤ) * (∑ k ∈ Finset.range ws.size, ws[k]! * (2 * v3D4Raw m (triMatchRain m hm3) (v3CutFn m vs k) p)) =
      (Fintype.card (GRain m) : ℤ) * ev.2.2.2) := by
  intro hm ev
  let : MulAction (GRain m) (V3Flag m × V3Flag m) := instMulActionGRain m hm3
  have hmat := orbitMatrix_shards_sound (G := GRain m) (α := V3Flag m)
    (v3FlagsArr m) v3Flags_mem (v3Flags_nodup m)
    (fun x y => canonV3Code 2 (x, y)) (canonV3Code_symm hm3 2)
    (fun g xy => canonRain_smul hm3 g xy) (fun p q => canonRain_trans hm3 p q)
    ws vs codes hsort L_all sizes qnum qint hsz hscale ranges hranges cnts qsums htot hlen hshards
  dsimp only at hmat
  have hq_mat : ∀ x0 y0 : V3Flag m,
      (L_all : ℤ) * ∑ k ∈ Finset.range ws.size, ws[k]! * qkRain m hm3 vs k x0 y0 =
      (Fintype.card (GRain m) : ℤ) * lookupQInt codes qint (canonV3Code 2 (x0, y0)) := by
    intro x0 y0
    have hcut_g : ∀ k (g : GRain m),
        (let q := v3Smul hm3 true g.1 g.2.1 g.2.2.1 (x0, y0)
         v3CutFn m vs k q.1.1 q.1.2.1 q.1.2.2 * v3CutFn m vs k q.2.1 q.2.2.1 q.2.2.2) =
        (vs[k]!)[((finArrayEquiv (v3FlagsArr m) v3Flags_mem (v3Flags_nodup m)).symm (g • (x0, y0)).1).val]! *
        (vs[k]!)[((finArrayEquiv (v3FlagsArr m) v3Flags_mem (v3Flags_nodup m)).symm (g • (x0, y0)).2).val]! :=
      fun _ _ => rfl
    simp_rw [qkRain, hcut_g]
    have hm_xy := hmat x0 y0
    rw [← hm_xy]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => (mul_assoc _ _ _).symm
  have hbridge : ∀ k,
      v3S5Raw m (triMatchRain m hm3) (v3CutFn m vs k) p =
        (∑ idx : Fin 10, let (u0, u1, u2, v3, v4) := triGet idx
          let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
          if ¬ (c01 = c02 ∧ c02 = c12) ∧ ¬ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
            let mp := permRain hm3 c01 c02 c12
            qkRain m hm3 vs k
               (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
               (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2)) else 0) ∧
      2 * v3D4Raw m (triMatchRain m hm3) (v3CutFn m vs k) p =
        (∑ idx : Fin 10, let (u0, u1, u2, v3, v4) := triGet idx
          let c01 := edgeFin hm p u0 u1; let c02 := edgeFin hm p u0 u2; let c12 := edgeFin hm p u1 u2
          if ¬ (c01 = c02 ∧ c02 = c12) ∧ ¬ (c01 = c02 ∨ c01 = c12 ∨ c02 = c12) then
            let mp := permRain hm3 c01 c02 c12
            let f1 : V3Flag m := (mp (edgeFin hm p v3 u0), mp (edgeFin hm p v3 u1), mp (edgeFin hm p v3 u2))
            let f2 : V3Flag m := (mp (edgeFin hm p v4 u0), mp (edgeFin hm p v4 u1), mp (edgeFin hm p v4 u2))
            qkRain m hm3 vs k f1 f1 + qkRain m hm3 vs k f2 f2 else 0) := by
    intro k
    have hb := evalV3Pat5_bridge hm3 (fun _ _ _ => 0) (fun _ _ _ => 0) (v3CutFn m vs k)
      (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => by simp)
      (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => by simp)
      (qkRain m hm3 vs k) (qkRain_symm m hm3 vs k) (fun _ _ => rfl) p hp
    dsimp only at hb
    erw [foldl_triList10_sum_form hm3 (fun _ _ => 0) (fun _ _ => 0) (qkRain m hm3 vs k) p] at hb
    exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩
  have hev := evalV3Pat5_sum_eq hm3 codesM qintM codesB qintB codes qint p
  dsimp only at hev
  dsimp only [ev]
  rw [hev]
  refine ⟨?_, ?_⟩
  · simp_rw [(hbridge _).1]
    conv_lhs => arg 2; arg 2; ext k; rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    generalize triGet idx = t
    rcases t with ⟨u0, u1, u2, v3, v4⟩
    dsimp only
    by_cases hc : ¬ (edgeFin hm p u0 u1 = edgeFin hm p u0 u2 ∧ edgeFin hm p u0 u2 = edgeFin hm p u1 u2) ∧
        ¬ (edgeFin hm p u0 u1 = edgeFin hm p u0 u2 ∨ edgeFin hm p u0 u1 = edgeFin hm p u1 u2 ∨ edgeFin hm p u0 u2 = edgeFin hm p u1 u2)
    · simp_rw [if_pos hc]
      exact hq_mat _ _
    · simp_rw [if_neg hc]
      simp
  · simp_rw [(hbridge _).2]
    conv_lhs => arg 2; arg 2; ext k; rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    generalize triGet idx = t
    rcases t with ⟨u0, u1, u2, v3, v4⟩
    dsimp only
    by_cases hc : ¬ (edgeFin hm p u0 u1 = edgeFin hm p u0 u2 ∧ edgeFin hm p u0 u2 = edgeFin hm p u1 u2) ∧
        ¬ (edgeFin hm p u0 u1 = edgeFin hm p u0 u2 ∨ edgeFin hm p u0 u1 = edgeFin hm p u1 u2 ∨ edgeFin hm p u0 u2 = edgeFin hm p u1 u2)
    · simp_rw [if_pos hc, mul_add]
      rw [Finset.sum_add_distrib, mul_add, hq_mat, hq_mat]
    · simp_rw [if_neg hc]
      simp

/-- Exact per-orbit check for `K5 - (P3 ⊔ K2)` monochromatic triangle lower bound (`m = 7`). -/
def checkOrbitK5P4 (yRow : YRowFn)
    (codesV1 : Array ℕ) (qintV1 : Array ℤ)
    (codesM : Array ℕ) (qintM : Array ℤ)
    (codesB : Array ℕ) (qintB : Array ℤ)
    (codesR : Array ℕ) (qintR : Array ℤ)
    (p : Pat5) : Bool :=
  if patHasK5MinusP4Bool p then true
  else
    let (s15, s60, s30) := evalV1Pat5 7 (by decide) codesV1 qintV1 p
    let ((s5_m, d4_m), (s5_b, d4_b), (s5_r, d4_r)) :=
      evalV3Pat5 7 (by decide) codesM qintM codesB qintB codesR qintR p
    let (balA20, balB20) := balAB20Fast 7 yRow p
    let s5_tot : ℤ := 2 * s15 + 12 * s5_m + 4 * s5_b + 12 * s5_r
    let d4_tot : ℤ := 2 * s60 + 6 * d4_m + 2 * d4_b + 6 * d4_r
    let c0 : ℤ := 6 * balA20 + s5_tot + 1209600000000000000 * (10 - 2500 * (monoCount10 p : ℤ))
    let e1 : ℤ := -6 * balB20 + d4_tot
    let e2 : ℤ := s30
    decide (c0 ≤ -1830459165418080000 ∧ e1 ≤ 18157650094080000000000 ∧ e2 ≤ 318380037449190624000)

private lemma k5p4_thresh_arith {n : ℕ} (hn : 9924 ≤ n) :
    let n4 : ℤ := (n : ℤ) - 4
    let c32 : ℤ := (((n - 3) * (n - 4)) / 2 : ℕ)
    c32 * 18157650094080000000000 + n4 * 318380037449190624000 <
      n4 * c32 * 1830459165418080000 := by
  intro n4 c32
  have h2c : 2 * c32 = ((n : ℤ) - 3) * ((n : ℤ) - 4) := by
    dsimp only [c32]
    have heven : 2 ∣ (n - 3) * (n - 4) := by
      rcases Nat.even_or_odd (n - 4) with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨(n - 3) * k, ?_⟩; rw [hk]; ring
      · have hk3 : n - 3 = 2 * (k + 1) := by omega
        refine ⟨(k + 1) * (n - 4), ?_⟩; rw [hk3]; ring
    have hmul : 2 * (((n - 3) * (n - 4)) / 2) = (n - 3) * (n - 4) := Nat.mul_div_cancel' heven
    have hZ : (2 : ℤ) * (((n - 3) * (n - 4)) / 2 : ℕ) = ((n - 3 : ℕ) : ℤ) * ((n - 4 : ℕ) : ℤ) := by
      exact_mod_cast hmul
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hZ
    exact hZ
  have hn4 : 9920 ≤ n4 := by dsimp only [n4]; omega
  set k : ℤ := n4 - 9920
  have hk : 0 ≤ k := by omega
  have hn4_eq : n4 = 9920 + k := by ring
  have hc_eq : 2 * c32 = (9921 + k) * (9920 + k) := by
    rw [h2c]; have : (n : ℤ) - 3 = n4 + 1 := by dsimp only [n4]; ring
    rw [this, show (n : ℤ) - 4 = n4 from rfl, hn4_eq]; ring
  suffices h2 : 2 * (c32 * 18157650094080000000000 + n4 * 318380037449190624000) <
      2 * (n4 * c32 * 1830459165418080000) by linarith
  calc 2 * (c32 * 18157650094080000000000 + n4 * 318380037449190624000)
      = (2 * c32) * 18157650094080000000000 + 2 * n4 * 318380037449190624000 := by ring
    _ = (9920 + k) * ((9921 + k) * 18157650094080000000000 + 2 * 318380037449190624000) := by
          rw [hc_eq, hn4_eq]; ring
    _ < (9920 + k) * ((9920 + k) * (9921 + k) * 1830459165418080000) := by
          refine mul_lt_mul_of_pos_left ?_ (by omega)
          nlinarith
    _ = 2 * (n4 * c32 * 1830459165418080000) := by
          rw [show 2 * (n4 * c32 * 1830459165418080000) = n4 * (2 * c32) * 1830459165418080000 by ring,
              hc_eq, hn4_eq]; ring

private noncomputable def k5p4_rawV1 (wsV1 : Array ℤ) (vsV1 : Array (Array ℤ)) (n4 c32 : ℤ) (p : Pat5) : ℤ :=
  ∑ k ∈ Finset.range wsV1.size, wsV1[k]! *
    (n4 * c32 * v1S5Raw 7 (v1CutFn 7 vsV1 k) p + 4 * c32 * v1D4Raw 7 (v1CutFn 7 vsV1 k) p + n4 * v1D3Raw 7 (v1CutFn 7 vsV1 k) p)

private noncomputable def k5p4_rawM (wsM : Array ℤ) (vsM : Array (Array ℤ)) (n4 : ℤ) (p : Pat5) : ℤ :=
  ∑ k ∈ Finset.range wsM.size, wsM[k]! *
    (n4 * v3S5Raw 7 (triMatchMono 7 (by decide)) (v3CutFn 7 vsM k) p + v3D4Raw 7 (triMatchMono 7 (by decide)) (v3CutFn 7 vsM k) p)

private noncomputable def k5p4_rawB (wsB : Array ℤ) (vsB : Array (Array ℤ)) (n4 : ℤ) (p : Pat5) : ℤ :=
  ∑ k ∈ Finset.range wsB.size, wsB[k]! *
    (n4 * v3S5Raw 7 (triMatchBi 7 (by decide)) (v3CutFn 7 vsB k) p + v3D4Raw 7 (triMatchBi 7 (by decide)) (v3CutFn 7 vsB k) p)

private noncomputable def k5p4_rawR (wsR : Array ℤ) (vsR : Array (Array ℤ)) (n4 : ℤ) (p : Pat5) : ℤ :=
  ∑ k ∈ Finset.range wsR.size, wsR[k]! *
    (n4 * v3S5Raw 7 (triMatchRain 7 (by decide)) (v3CutFn 7 vsR k) p + v3D4Raw 7 (triMatchRain 7 (by decide)) (v3CutFn 7 vsR k) p)

private def k5p4_balTerm (yRow : YRowFn) (n4 : ℤ) (p : Pat5) : ℤ :=
  n4 * balA120 7 (yWOfRow yRow) p - balB120 7 (yWOfRow yRow) p

private def k5p4_threshTerm (p : Pat5) : ℤ :=
  10 - 2500 * (monoCount10 p : ℤ)

private noncomputable def k5p4_lhsU (yRow : YRowFn)
    (wsV1 : Array ℤ) (vsV1 : Array (Array ℤ))
    (wsM : Array ℤ) (vsM : Array (Array ℤ))
    (wsB : Array ℤ) (vsB : Array (Array ℤ))
    (wsR : Array ℤ) (vsR : Array (Array ℤ))
    (n4 c32 : ℤ) (p : Pat5) : ℤ :=
  2 * c32 * k5p4_balTerm yRow n4 p + 3 * k5p4_rawV1 wsV1 vsV1 n4 c32 p +
  84 * c32 * k5p4_rawM wsM vsM n4 p + 504 * c32 * k5p4_rawB wsB vsB n4 p +
  2520 * c32 * k5p4_rawR wsR vsR n4 p + 2 * n4 * c32 * 1209600000000000000 * k5p4_threshTerm p

private lemma k5p4_upp_each
    (yRow : YRowFn) (hS3 : checkYRowS3 yRow = true)
    (codesV1 : Array ℕ) (hsortV1 : checkSorted codesV1 = true)
    (sizesV1 : Array ℕ) (qnumV1 qintV1 : Array ℤ)
    (hszV1 : codesV1.size = sizesV1.size) (hscaleV1 : checkQIntScale 30240 sizesV1 qnumV1 qintV1 = true)
    (wsV1 : Array ℤ) (vsV1 : Array (Array ℤ))
    (rangesV1 : List (ℕ × ℕ)) (hrangesV1 : checkRangesCover 0 (v1FlagsArr 7).size rangesV1 = true)
    (cntsV1 : List (Array ℕ)) (qsumsV1 : List (Array ℤ))
    (htotV1 : checkShardsTotal cntsV1 qsumsV1 sizesV1 qnumV1 = true)
    (hlenV1 : cntsV1.length = rangesV1.length ∧ qsumsV1.length = rangesV1.length)
    (hshardsV1 : ∀ idx, idx < rangesV1.length →
      checkShardAcc (fun x y => canonV1Code (x, y)) (v1FlagsArr 7) wsV1 vsV1 codesV1 rangesV1[idx]!.1 rangesV1[idx]!.2 cntsV1[idx]! qsumsV1[idx]! = true)
    (codesM : Array ℕ) (hsortM : checkSorted codesM = true)
    (sizesM : Array ℕ) (qnumM qintM : Array ℤ)
    (hszM : codesM.size = sizesM.size) (hscaleM : checkQIntScale 30240 sizesM qnumM qintM = true)
    (wsM : Array ℤ) (vsM : Array (Array ℤ))
    (rangesM : List (ℕ × ℕ)) (hrangesM : checkRangesCover 0 (v3FlagsArr 7).size rangesM = true)
    (cntsM : List (Array ℕ)) (qsumsM : List (Array ℤ))
    (htotM : checkShardsTotal cntsM qsumsM sizesM qnumM = true)
    (hlenM : cntsM.length = rangesM.length ∧ qsumsM.length = rangesM.length)
    (hshardsM : ∀ idx, idx < rangesM.length →
      checkShardAcc (fun x y => canonV3Code 0 (x, y)) (v3FlagsArr 7) wsM vsM codesM rangesM[idx]!.1 rangesM[idx]!.2 cntsM[idx]! qsumsM[idx]! = true)
    (codesB : Array ℕ) (hsortB : checkSorted codesB = true)
    (sizesB : Array ℕ) (qnumB qintB : Array ℤ)
    (hszB : codesB.size = sizesB.size) (hscaleB : checkQIntScale 30240 sizesB qnumB qintB = true)
    (wsB : Array ℤ) (vsB : Array (Array ℤ))
    (rangesB : List (ℕ × ℕ)) (hrangesB : checkRangesCover 0 (v3FlagsArr 7).size rangesB = true)
    (cntsB : List (Array ℕ)) (qsumsB : List (Array ℤ))
    (htotB : checkShardsTotal cntsB qsumsB sizesB qnumB = true)
    (hlenB : cntsB.length = rangesB.length ∧ qsumsB.length = rangesB.length)
    (hshardsB : ∀ idx, idx < rangesB.length →
      checkShardAcc (fun x y => canonV3Code 1 (x, y)) (v3FlagsArr 7) wsB vsB codesB rangesB[idx]!.1 rangesB[idx]!.2 cntsB[idx]! qsumsB[idx]! = true)
    (codesR : Array ℕ) (hsortR : checkSorted codesR = true)
    (sizesR : Array ℕ) (qnumR qintR : Array ℤ)
    (hszR : codesR.size = sizesR.size) (hscaleR : checkQIntScale 30240 sizesR qnumR qintR = true)
    (wsR : Array ℤ) (vsR : Array (Array ℤ))
    (rangesR : List (ℕ × ℕ)) (hrangesR : checkRangesCover 0 (v3FlagsArr 7).size rangesR = true)
    (cntsR : List (Array ℕ)) (qsumsR : List (Array ℤ))
    (htotR : checkShardsTotal cntsR qsumsR sizesR qnumR = true)
    (hlenR : cntsR.length = rangesR.length ∧ qsumsR.length = rangesR.length)
    (hshardsR : ∀ idx, idx < rangesR.length →
      checkShardAcc (fun x y => canonV3Code 2 (x, y)) (v3FlagsArr 7) wsR vsR codesR rangesR[idx]!.1 rangesR[idx]!.2 cntsR[idx]! qsumsR[idx]! = true)
    (hOrbits : ∀ p : Pat5, p.Valid 7 → p.IsRGS → p.IsS5Min →
      checkOrbitK5P4 yRow codesV1 qintV1 codesM qintM codesB qintB codesR qintR p = true)
    {n t : ℕ} (c : BalancedColoring n 7 t) (hno : ¬ HasRainbow c graphK5MinusP4)
    (n4 c32 : ℤ) (hn4_nn : 0 ≤ n4) (hc32_nn : 0 ≤ c32)
    (u : Fin 5 → Fin n) (hu : u ∈ U5 n) :
    k5p4_lhsU yRow wsV1 vsV1 wsM vsM wsB vsB wsR vsR n4 c32 (extractPat5 c u) ≤
      2 * (-(n4 * c32 * 1830459165418080000) + c32 * 18157650094080000000000 + n4 * 318380037449190624000) := by
  have hu_inj : Function.Injective u := (Finset.mem_filter.mp hu).2
  let p := extractPat5 c u
  have hp : p.Valid 7 := extractPat5_valid c u
  rcases exists_canon5 p hp with ⟨π, σ, hq_val, hq_rgs, hq_min⟩
  let q := (permPat5 π p).map (permFun σ)
  have hno_p : ¬ p.HasRainbow graphK5MinusP4 := fun hr => hno (hasRainbow_of_extractPat5 hu_inj hr)
  have hno_q : ¬ q.HasRainbow graphK5MinusP4 :=
    fun hr => hno_p (Pat5.hasRainbow_perm π (Pat5.hasRainbow_recolor (permFun_injective σ) hr))
  have hbool_false : patHasK5MinusP4Bool q = false := by
    cases hb : patHasK5MinusP4Bool q with
    | false => rfl
    | true => exact (hno_q (patHasK5MinusP4_of_bool hb)).elim
  have horb := hOrbits q hq_val hq_rgs hq_min
  unfold checkOrbitK5P4 at horb
  simp only [hbool_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at horb
  rcases horb with ⟨hc0, he1, he2⟩
  have hbal_eq : k5p4_balTerm yRow n4 p = k5p4_balTerm yRow n4 q := by
    dsimp only [k5p4_balTerm, q]
    rw [balA120_recolor, balA120_perm, balB120_recolor, balB120_perm]
  have hthresh_eq : k5p4_threshTerm p = k5p4_threshTerm q := by
    dsimp only [k5p4_threshTerm, q]
    rw [monoCount10_recolor _ (permPat5_valid π hp) σ, monoCount10_perm p π]
  have hrawV1_eq : k5p4_rawV1 wsV1 vsV1 n4 c32 p = k5p4_rawV1 wsV1 vsV1 n4 c32 q := by
    dsimp only [k5p4_rawV1, q]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [v1S5Raw_recolor _ σ _ (permPat5_valid π hp), v1S5Raw_perm,
        v1D4Raw_recolor _ σ _ (permPat5_valid π hp), v1D4Raw_perm,
        v1D3Raw_recolor _ σ _ (permPat5_valid π hp), v1D3Raw_perm]
  have hrawM_eq : k5p4_rawM wsM vsM n4 p = k5p4_rawM wsM vsM n4 q := by
    dsimp only [k5p4_rawM, q]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [v3S5Raw_recolor _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3S5Raw_perm,
        v3D4Raw_recolor _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3D4Raw_perm]
  have hrawB_eq : k5p4_rawB wsB vsB n4 p = k5p4_rawB wsB vsB n4 q := by
    dsimp only [k5p4_rawB, q]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [v3S5Raw_recolor _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3S5Raw_perm,
        v3D4Raw_recolor _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3D4Raw_perm]
  have hrawR_eq : k5p4_rawR wsR vsR n4 p = k5p4_rawR wsR vsR n4 q := by
    dsimp only [k5p4_rawR, q]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [v3S5Raw_recolor _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3S5Raw_perm,
        v3D4Raw_recolor _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3D4Raw_perm]
  have hlhs_pq : k5p4_lhsU yRow wsV1 vsV1 wsM vsM wsB vsB wsR vsR n4 c32 p =
      k5p4_lhsU yRow wsV1 vsV1 wsM vsM wsB vsB wsR vsR n4 c32 q := by
    dsimp only [k5p4_lhsU]
    rw [hbal_eq, hrawV1_eq, hrawM_eq, hrawB_eq, hrawR_eq, hthresh_eq]
  rw [hlhs_pq]
  have hcard_GV1 : Fintype.card (GV1 7) = 10080 := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm]; decide
  have hcard_GM : Fintype.card (GMono 7) = 8640 := by rw [card_GMono (by decide)]; decide
  have hcard_GB : Fintype.card (GBi 7) = 480 := by rw [card_GBi (by decide)]; decide
  have hcard_GR : Fintype.card (GRain 7) = 288 := by rw [card_GRain (by decide)]; decide
  have hv1q := v1_shards_eval_sound 7 (by decide) wsV1 vsV1 codesV1 hsortV1 30240 sizesV1 qnumV1 qintV1
    hszV1 hscaleV1 rangesV1 hrangesV1 cntsV1 qsumsV1 htotV1 hlenV1 hshardsV1 q hq_val
  have hmq := mono_shards_eval_sound 7 (by decide) wsM vsM codesM hsortM 30240 sizesM qnumM qintM
    hszM hscaleM rangesM hrangesM cntsM qsumsM htotM hlenM hshardsM codesB qintB codesR qintR q hq_val
  have hbq := bi_shards_eval_sound 7 (by decide) wsB vsB codesB hsortB 30240 sizesB qnumB qintB
    hszB hscaleB rangesB hrangesB cntsB qsumsB htotB hlenB hshardsB codesM qintM codesR qintR q hq_val
  have hrq := rain_shards_eval_sound 7 (by decide) wsR vsR codesR hsortR 30240 sizesR qnumR qintR
    hszR hscaleR rangesR hrangesR cntsR qsumsR htotR hlenR hshardsR codesM qintM codesB qintB q hq_val
  dsimp only at hv1q hmq hbq hrq
  rw [hcard_GV1] at hv1q; rw [hcard_GM] at hmq; rw [hcard_GB] at hbq; rw [hcard_GR] at hrq
  norm_num only at hv1q hmq hbq hrq
  set ev1 := evalV1Pat5 7 (by decide) codesV1 qintV1 q
  set ev3 := evalV3Pat5 7 (by decide) codesM qintM codesB qintB codesR qintR q
  set sV1_15 := ∑ k ∈ Finset.range wsV1.size, wsV1[k]! * v1S5Raw 7 (v1CutFn 7 vsV1 k) q
  set sV1_60 := ∑ k ∈ Finset.range wsV1.size, wsV1[k]! * v1D4Raw 7 (v1CutFn 7 vsV1 k) q
  set sV1_30 := ∑ k ∈ Finset.range wsV1.size, wsV1[k]! * v1D3Raw 7 (v1CutFn 7 vsV1 k) q
  have hv1q_1 := hv1q.1; have hv1q_21 := hv1q.2.1; have hv1q_22 := hv1q.2.2
  have hv1_1 : 3 * sV1_15 = 4 * ev1.1 := by omega
  have hv1_2 : 3 * sV1_60 = ev1.2.1 := by omega
  have hv1_3 : 3 * sV1_30 = 2 * ev1.2.2 := by omega
  have h3v1 : 3 * k5p4_rawV1 wsV1 vsV1 n4 c32 q = 2 * (n4 * c32 * (2 * ev1.1) + c32 * (2 * ev1.2.1) + n4 * ev1.2.2) := by
    dsimp only [k5p4_rawV1]
    have hexp : 3 * ∑ k ∈ Finset.range wsV1.size, wsV1[k]! *
          (n4 * c32 * v1S5Raw 7 (v1CutFn 7 vsV1 k) q + 4 * c32 * v1D4Raw 7 (v1CutFn 7 vsV1 k) q + n4 * v1D3Raw 7 (v1CutFn 7 vsV1 k) q) =
        n4 * c32 * (3 * sV1_15) + 4 * c32 * (3 * sV1_60) + n4 * (3 * sV1_30) := by
      dsimp only [sV1_15, sV1_60, sV1_30]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, hv1_1, hv1_2, hv1_3]; ring
  set sM_5 := ∑ k ∈ Finset.range wsM.size, wsM[k]! * v3S5Raw 7 (triMatchMono 7 (by decide)) (v3CutFn 7 vsM k) q
  set sM_4 := ∑ k ∈ Finset.range wsM.size, wsM[k]! * v3D4Raw 7 (triMatchMono 7 (by decide)) (v3CutFn 7 vsM k) q
  have hmq_1 := hmq.1; have hmq_2 := hmq.2
  have hsM_4_2 : ∑ k ∈ Finset.range wsM.size, wsM[k]! * (2 * v3D4Raw 7 (triMatchMono 7 (by decide)) (v3CutFn 7 vsM k) q) = 2 * sM_4 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsM_4_2] at hmq_2
  have hm_1 : 7 * sM_5 = 2 * ev3.1.1 := by omega
  have hm_2 : 7 * sM_4 = ev3.1.2 := by omega
  have h84m : 84 * c32 * k5p4_rawM wsM vsM n4 q = 2 * (n4 * c32 * (12 * ev3.1.1) + c32 * (6 * ev3.1.2)) := by
    dsimp only [k5p4_rawM]
    have hexp : 84 * c32 * ∑ k ∈ Finset.range wsM.size, wsM[k]! *
          (n4 * v3S5Raw 7 (triMatchMono 7 (by decide)) (v3CutFn 7 vsM k) q + v3D4Raw 7 (triMatchMono 7 (by decide)) (v3CutFn 7 vsM k) q) =
        12 * c32 * (n4 * (7 * sM_5) + (7 * sM_4)) := by
      dsimp only [sM_5, sM_4]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, hm_1, hm_2]; ring
  set sB_5 := ∑ k ∈ Finset.range wsB.size, wsB[k]! * v3S5Raw 7 (triMatchBi 7 (by decide)) (v3CutFn 7 vsB k) q
  set sB_4 := ∑ k ∈ Finset.range wsB.size, wsB[k]! * v3D4Raw 7 (triMatchBi 7 (by decide)) (v3CutFn 7 vsB k) q
  have hbq_1 := hbq.1; have hbq_2 := hbq.2
  have hsB_4_2 : ∑ k ∈ Finset.range wsB.size, wsB[k]! * (2 * v3D4Raw 7 (triMatchBi 7 (by decide)) (v3CutFn 7 vsB k) q) = 2 * sB_4 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsB_4_2] at hbq_2
  have hb_1 : 63 * sB_5 = ev3.2.1.1 := by omega
  have hb_2 : 126 * sB_4 = ev3.2.1.2 := by omega
  have h504b : 504 * c32 * k5p4_rawB wsB vsB n4 q = 2 * (n4 * c32 * (4 * ev3.2.1.1) + c32 * (2 * ev3.2.1.2)) := by
    dsimp only [k5p4_rawB]
    have hexp : 504 * c32 * ∑ k ∈ Finset.range wsB.size, wsB[k]! *
          (n4 * v3S5Raw 7 (triMatchBi 7 (by decide)) (v3CutFn 7 vsB k) q + v3D4Raw 7 (triMatchBi 7 (by decide)) (v3CutFn 7 vsB k) q) =
        4 * c32 * (2 * n4 * (63 * sB_5) + (126 * sB_4)) := by
      dsimp only [sB_5, sB_4]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, hb_1, hb_2]; ring
  set sR_5 := ∑ k ∈ Finset.range wsR.size, wsR[k]! * v3S5Raw 7 (triMatchRain 7 (by decide)) (v3CutFn 7 vsR k) q
  set sR_4 := ∑ k ∈ Finset.range wsR.size, wsR[k]! * v3D4Raw 7 (triMatchRain 7 (by decide)) (v3CutFn 7 vsR k) q
  have hrq_1 := hrq.1; have hrq_2 := hrq.2
  have hsR_4_2 : ∑ k ∈ Finset.range wsR.size, wsR[k]! * (2 * v3D4Raw 7 (triMatchRain 7 (by decide)) (v3CutFn 7 vsR k) q) = 2 * sR_4 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsR_4_2] at hrq_2
  have hr_1 : 105 * sR_5 = ev3.2.2.1 := by omega
  have hr_2 : 210 * sR_4 = ev3.2.2.2 := by omega
  have h2520r : 2520 * c32 * k5p4_rawR wsR vsR n4 q = 2 * (n4 * c32 * (12 * ev3.2.2.1) + c32 * (6 * ev3.2.2.2)) := by
    dsimp only [k5p4_rawR]
    have hexp : 2520 * c32 * ∑ k ∈ Finset.range wsR.size, wsR[k]! *
          (n4 * v3S5Raw 7 (triMatchRain 7 (by decide)) (v3CutFn 7 vsR k) q + v3D4Raw 7 (triMatchRain 7 (by decide)) (v3CutFn 7 vsR k) q) =
        12 * c32 * (2 * n4 * (105 * sR_5) + (210 * sR_4)) := by
      dsimp only [sR_5, sR_4]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, hr_1, hr_2]; ring
  have hbal_fast : k5p4_balTerm yRow n4 q = n4 * (6 * (balAB20Fast 7 yRow q).1) - 6 * (balAB20Fast 7 yRow q).2 := by
    dsimp only [k5p4_balTerm]
    rw [balAB20Fast_eq 7 yRow hS3 q, balA120_eq_six_mul_fast, balB120_eq_six_mul_fast]
  have hlhs_eq : k5p4_lhsU yRow wsV1 vsV1 wsM vsM wsB vsB wsR vsR n4 c32 q =
      2 * (n4 * c32 * (6 * (balAB20Fast 7 yRow q).1 + (2 * ev1.1 + 12 * ev3.1.1 + 4 * ev3.2.1.1 + 12 * ev3.2.2.1) +
          1209600000000000000 * k5p4_threshTerm q) +
        c32 * (-6 * (balAB20Fast 7 yRow q).2 + (2 * ev1.2.1 + 6 * ev3.1.2 + 2 * ev3.2.1.2 + 6 * ev3.2.2.2)) +
        n4 * ev1.2.2) := by
    dsimp only [k5p4_lhsU]
    rw [hbal_fast, h3v1, h84m, h504b, h2520r]
    ring
  rw [hlhs_eq]
  have hmul : n4 * c32 * (6 * (balAB20Fast 7 yRow q).1 + (2 * ev1.1 + 12 * ev3.1.1 + 4 * ev3.2.1.1 + 12 * ev3.2.2.1) +
          1209600000000000000 * k5p4_threshTerm q) +
        c32 * (-6 * (balAB20Fast 7 yRow q).2 + (2 * ev1.2.1 + 6 * ev3.1.2 + 2 * ev3.2.1.2 + 6 * ev3.2.2.2)) +
        n4 * ev1.2.2 ≤
      n4 * c32 * (-1830459165418080000) + c32 * 18157650094080000000000 + n4 * 318380037449190624000 := by
    have h1 := mul_le_mul_of_nonneg_left hc0 (mul_nonneg hn4_nn hc32_nn)
    have h2 := mul_le_mul_of_nonneg_left he1 hc32_nn
    have h3 := mul_le_mul_of_nonneg_left he2 hn4_nn
    dsimp only [k5p4_threshTerm]
    linarith only [h1, h2, h3]
  linarith

/-- Main finite-graph bridge theorem for `K5MinusP4Mono`. -/
theorem k5MinusP4_monoTri_of_cert
    (yRow : YRowFn) (hS3 : checkYRowS3 yRow = true)
    (codesV1 : Array ℕ) (hsortV1 : checkSorted codesV1 = true)
    (sizesV1 : Array ℕ) (qnumV1 qintV1 : Array ℤ)
    (hszV1 : codesV1.size = sizesV1.size) (hscaleV1 : checkQIntScale 30240 sizesV1 qnumV1 qintV1 = true)
    (wsV1 : Array ℤ) (hwsV1 : ∀ k, k < wsV1.size → 0 ≤ wsV1[k]!)
    (vsV1 : Array (Array ℤ))
    (rangesV1 : List (ℕ × ℕ)) (hrangesV1 : checkRangesCover 0 (v1FlagsArr 7).size rangesV1 = true)
    (cntsV1 : List (Array ℕ)) (qsumsV1 : List (Array ℤ))
    (htotV1 : checkShardsTotal cntsV1 qsumsV1 sizesV1 qnumV1 = true)
    (hlenV1 : cntsV1.length = rangesV1.length ∧ qsumsV1.length = rangesV1.length)
    (hshardsV1 : ∀ idx, idx < rangesV1.length →
      checkShardAcc (fun x y => canonV1Code (x, y)) (v1FlagsArr 7) wsV1 vsV1 codesV1 rangesV1[idx]!.1 rangesV1[idx]!.2 cntsV1[idx]! qsumsV1[idx]! = true)
    (codesM : Array ℕ) (hsortM : checkSorted codesM = true)
    (sizesM : Array ℕ) (qnumM qintM : Array ℤ)
    (hszM : codesM.size = sizesM.size) (hscaleM : checkQIntScale 30240 sizesM qnumM qintM = true)
    (wsM : Array ℤ) (hwsM : ∀ k, k < wsM.size → 0 ≤ wsM[k]!)
    (vsM : Array (Array ℤ))
    (rangesM : List (ℕ × ℕ)) (hrangesM : checkRangesCover 0 (v3FlagsArr 7).size rangesM = true)
    (cntsM : List (Array ℕ)) (qsumsM : List (Array ℤ))
    (htotM : checkShardsTotal cntsM qsumsM sizesM qnumM = true)
    (hlenM : cntsM.length = rangesM.length ∧ qsumsM.length = rangesM.length)
    (hshardsM : ∀ idx, idx < rangesM.length →
      checkShardAcc (fun x y => canonV3Code 0 (x, y)) (v3FlagsArr 7) wsM vsM codesM rangesM[idx]!.1 rangesM[idx]!.2 cntsM[idx]! qsumsM[idx]! = true)
    (codesB : Array ℕ) (hsortB : checkSorted codesB = true)
    (sizesB : Array ℕ) (qnumB qintB : Array ℤ)
    (hszB : codesB.size = sizesB.size) (hscaleB : checkQIntScale 30240 sizesB qnumB qintB = true)
    (wsB : Array ℤ) (hwsB : ∀ k, k < wsB.size → 0 ≤ wsB[k]!)
    (vsB : Array (Array ℤ))
    (rangesB : List (ℕ × ℕ)) (hrangesB : checkRangesCover 0 (v3FlagsArr 7).size rangesB = true)
    (cntsB : List (Array ℕ)) (qsumsB : List (Array ℤ))
    (htotB : checkShardsTotal cntsB qsumsB sizesB qnumB = true)
    (hlenB : cntsB.length = rangesB.length ∧ qsumsB.length = rangesB.length)
    (hshardsB : ∀ idx, idx < rangesB.length →
      checkShardAcc (fun x y => canonV3Code 1 (x, y)) (v3FlagsArr 7) wsB vsB codesB rangesB[idx]!.1 rangesB[idx]!.2 cntsB[idx]! qsumsB[idx]! = true)
    (codesR : Array ℕ) (hsortR : checkSorted codesR = true)
    (sizesR : Array ℕ) (qnumR qintR : Array ℤ)
    (hszR : codesR.size = sizesR.size) (hscaleR : checkQIntScale 30240 sizesR qnumR qintR = true)
    (wsR : Array ℤ) (hwsR : ∀ k, k < wsR.size → 0 ≤ wsR[k]!)
    (vsR : Array (Array ℤ))
    (rangesR : List (ℕ × ℕ)) (hrangesR : checkRangesCover 0 (v3FlagsArr 7).size rangesR = true)
    (cntsR : List (Array ℕ)) (qsumsR : List (Array ℤ))
    (htotR : checkShardsTotal cntsR qsumsR sizesR qnumR = true)
    (hlenR : cntsR.length = rangesR.length ∧ qsumsR.length = rangesR.length)
    (hshardsR : ∀ idx, idx < rangesR.length →
      checkShardAcc (fun x y => canonV3Code 2 (x, y)) (v3FlagsArr 7) wsR vsR codesR rangesR[idx]!.1 rangesR[idx]!.2 cntsR[idx]! qsumsR[idx]! = true)
    (hOrbits : ∀ p : Pat5, p.Valid 7 → p.IsRGS → p.IsS5Min →
      checkOrbitK5P4 yRow codesV1 qintV1 codesM qintM codesB qintB codesR qintR p = true)
    {n t : ℕ} (c : BalancedColoring n 7 t) (hn : n = 7 * t + 1) (hn9924 : 9924 ≤ n)
    (hno : ¬ HasRainbow c graphK5MinusP4) :
    n * (n - 1) * (n - 2) < 2500 * orderedMonoTri c := by
  by_contra hmono_not
  have hmono_le : 2500 * orderedMonoTri c ≤ n * (n - 1) * (n - 2) := Nat.le_of_not_lt hmono_not
  have hn5 : 5 ≤ n := by omega
  let n4 : ℤ := (n : ℤ) - 4
  let c32 : ℤ := (((n - 3) * (n - 4)) / 2 : ℕ)
  have hn4_pos : 0 < n4 := by dsimp only [n4]; omega
  have hc32_pos : 0 < c32 := by
    dsimp only [c32]
    have ha : 4 ≤ n - 3 := by omega
    have hb : 4 ≤ n - 4 := by omega
    have hdiv : 1 ≤ ((n - 3) * (n - 4)) / 2 := Nat.div_pos (by nlinarith) (by omega)
    exact_mod_cast hdiv
  have hsum_bal : ∑ u ∈ U5 n, 2 * c32 * k5p4_balTerm yRow n4 (extractPat5 c u) = 0 := by
    rw [← Finset.mul_sum]
    dsimp only [k5p4_balTerm]
    rw [sum_balance_eq_zero c hn hn5 (yWOfRow yRow), mul_zero]
  have hsum_v1 : 0 ≤ ∑ u ∈ U5 n, 3 * k5p4_rawV1 wsV1 vsV1 n4 c32 (extractPat5 c u) := by
    rw [← Finset.mul_sum]
    refine mul_nonneg (by omega) ?_
    dsimp only [k5p4_rawV1]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_
    rw [← Finset.mul_sum]
    exact mul_nonneg (hwsV1 k (Finset.mem_range.mp hk)) (sum_v1_psd_nonneg c hn5 (v1CutFn 7 vsV1 k) (v1CutFn_symm 7 vsV1 k))
  have hsum_m : 0 ≤ ∑ u ∈ U5 n, 84 * c32 * k5p4_rawM wsM vsM n4 (extractPat5 c u) := by
    rw [← Finset.mul_sum]
    refine mul_nonneg (by omega) ?_
    dsimp only [k5p4_rawM]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_
    rw [← Finset.mul_sum]
    exact mul_nonneg (hwsM k (Finset.mem_range.mp hk)) (sum_v3_psd_nonneg c hn5 (triMatchMono 7 (by decide)) (v3CutFn 7 vsM k))
  have hsum_b : 0 ≤ ∑ u ∈ U5 n, 504 * c32 * k5p4_rawB wsB vsB n4 (extractPat5 c u) := by
    rw [← Finset.mul_sum]
    refine mul_nonneg (by omega) ?_
    dsimp only [k5p4_rawB]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_
    rw [← Finset.mul_sum]
    exact mul_nonneg (hwsB k (Finset.mem_range.mp hk)) (sum_v3_psd_nonneg c hn5 (triMatchBi 7 (by decide)) (v3CutFn 7 vsB k))
  have hsum_r : 0 ≤ ∑ u ∈ U5 n, 2520 * c32 * k5p4_rawR wsR vsR n4 (extractPat5 c u) := by
    rw [← Finset.mul_sum]
    refine mul_nonneg (by omega) ?_
    dsimp only [k5p4_rawR]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_
    rw [← Finset.mul_sum]
    exact mul_nonneg (hwsR k (Finset.mem_range.mp hk)) (sum_v3_psd_nonneg c hn5 (triMatchRain 7 (by decide)) (v3CutFn 7 vsR k))
  have hsum_thresh : 0 ≤ ∑ u ∈ U5 n, 2 * n4 * c32 * 1209600000000000000 * k5p4_threshTerm (extractPat5 c u) := by
    rw [← Finset.mul_sum]
    refine mul_nonneg (by nlinarith) ?_
    dsimp only [k5p4_threshTerm]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [card_U5_eq hn5, sum_U5_monoCount10 c hn5]
    have hdiff_nn : (0 : ℤ) ≤ (n : ℤ) * (n - 1) * (n - 2) - 2500 * (orderedMonoTri c : ℤ) := by
      have hZ : (2500 * orderedMonoTri c : ℤ) ≤ (n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) := by
        exact_mod_cast hmono_le
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hZ
      norm_num at hZ
      linarith only [hZ]
    have hfac : ((n : ℤ) * (n - 1) * (n - 2) * (n - 3) * (n - 4) * 10 -
          2500 * (10 * ((n : ℤ) - 3) * ((n : ℤ) - 4) * (orderedMonoTri c : ℤ))) =
        10 * ((n : ℤ) - 3) * ((n : ℤ) - 4) * ((n : ℤ) * (n - 1) * (n - 2) - 2500 * (orderedMonoTri c : ℤ)) := by ring
    rw [hfac]
    have hn4Z : (4 : ℤ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
    exact mul_nonneg (by nlinarith only [hn4Z]) hdiff_nn
  have hlow : 0 ≤ ∑ u ∈ U5 n, k5p4_lhsU yRow wsV1 vsV1 wsM vsM wsB vsB wsR vsR n4 c32 (extractPat5 c u) := by
    dsimp only [k5p4_lhsU]
    simp only [Finset.sum_add_distrib]
    linarith only [hsum_bal, hsum_v1, hsum_m, hsum_b, hsum_r, hsum_thresh]
  have hupp_each : ∀ u ∈ U5 n, k5p4_lhsU yRow wsV1 vsV1 wsM vsM wsB vsB wsR vsR n4 c32 (extractPat5 c u) ≤
      2 * (-(n4 * c32 * 1830459165418080000) + c32 * 18157650094080000000000 + n4 * 318380037449190624000) :=
    fun u hu => k5p4_upp_each yRow hS3 codesV1 hsortV1 sizesV1 qnumV1 qintV1 hszV1 hscaleV1 wsV1 vsV1
      rangesV1 hrangesV1 cntsV1 qsumsV1 htotV1 hlenV1 hshardsV1
      codesM hsortM sizesM qnumM qintM hszM hscaleM wsM vsM rangesM hrangesM cntsM qsumsM htotM hlenM hshardsM
      codesB hsortB sizesB qnumB qintB hszB hscaleB wsB vsB rangesB hrangesB cntsB qsumsB htotB hlenB hshardsB
      codesR hsortR sizesR qnumR qintR hszR hscaleR wsR vsR rangesR hrangesR cntsR qsumsR htotR hlenR hshardsR
      hOrbits c hno n4 c32 hn4_pos.le hc32_pos.le u hu
  have hupp_sum : ∑ u ∈ U5 n, k5p4_lhsU yRow wsV1 vsV1 wsM vsM wsB vsB wsR vsR n4 c32 (extractPat5 c u) < 0 := by
    have hle_sum : ∑ u ∈ U5 n, k5p4_lhsU yRow wsV1 vsV1 wsM vsM wsB vsB wsR vsR n4 c32 (extractPat5 c u) ≤
        ((U5 n).card : ℤ) * (2 * (-(n4 * c32 * 1830459165418080000) + c32 * 18157650094080000000000 + n4 * 318380037449190624000)) := by
      calc ∑ u ∈ U5 n, k5p4_lhsU yRow wsV1 vsV1 wsM vsM wsB vsB wsR vsR n4 c32 (extractPat5 c u)
          ≤ ∑ _u ∈ U5 n, (2 * (-(n4 * c32 * 1830459165418080000) + c32 * 18157650094080000000000 + n4 * 318380037449190624000)) :=
            Finset.sum_le_sum hupp_each
        _ = ((U5 n).card : ℤ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_pos : (0 : ℤ) < ((U5 n).card : ℤ) := by
      rw [card_U5_eq hn5]
      have h0 : (0 : ℤ) < n := by omega
      have h1 : (0 : ℤ) < (n : ℤ) - 1 := by omega
      have h2 : (0 : ℤ) < (n : ℤ) - 2 := by omega
      have h3 : (0 : ℤ) < (n : ℤ) - 3 := by omega
      have h4 : (0 : ℤ) < (n : ℤ) - 4 := by omega
      positivity
    have harith := k5p4_thresh_arith hn9924
    have hneg : 2 * (-(n4 * c32 * 1830459165418080000) + c32 * 18157650094080000000000 + n4 * 318380037449190624000) < 0 := by
      dsimp only [n4, c32] at harith ⊢; linarith only [harith]
    exact lt_of_le_of_lt hle_sum (mul_neg_of_pos_of_neg hcard_pos hneg)
  linarith only [hlow, hupp_sum]

end Erdos811




