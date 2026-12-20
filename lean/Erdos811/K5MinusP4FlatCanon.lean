import Erdos811.K5MinusP4OrbitsBridge

namespace Erdos811

/-!
# Fast Allocation-Free `canonV1Flat` and `canonV3Flat`

Proves exact equality to `canonV1CodeN` / `canonV3CodeN` (`canonV1Code` / `canonV3Code`)
using `flatRgsPackKu`, eliminating `List` / association-list overhead inside `decide +kernel`.
-/

def flatRgsPackKu (ku base a0 a1 a2 a3 a4 a5 : ℕ) : ℕ :=
  let (r0, n1) := if a0 < ku then (a0, ku) else (ku, ku + 1)
  let (r1, n2) := if a1 < ku then (a1, n1) else if a1 == a0 then (r0, n1) else (n1, n1 + 1)
  let (r2, n3) := if a2 < ku then (a2, n2) else if a2 == a0 then (r0, n2) else if a2 == a1 then (r1, n2) else (n2, n2 + 1)
  let (r3, n4) := if a3 < ku then (a3, n3) else if a3 == a0 then (r0, n3) else if a3 == a1 then (r1, n3) else if a3 == a2 then (r2, n3) else (n3, n3 + 1)
  let (r4, n5) := if a4 < ku then (a4, n4) else if a4 == a0 then (r0, n4) else if a4 == a1 then (r1, n4) else if a4 == a2 then (r2, n4) else if a4 == a3 then (r3, n4) else (n4, n4 + 1)
  let r5 := if a5 < ku then a5 else if a5 == a0 then r0 else if a5 == a1 then r1 else if a5 == a2 then r2 else if a5 == a3 then r3 else if a5 == a4 then r4 else n5
  ((((r0 * base + r1) * base + r2) * base + r3) * base + r4) * base + r5

private def histLookup : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | (a, r) :: t, x => if x == a then some r else histLookup t x

private def flatAux (ku n : ℕ) (hist : List (ℕ × ℕ)) : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
      if x < ku then x :: flatAux ku n hist xs
      else match histLookup hist x with
        | some r => r :: flatAux ku n hist xs
        | none => n :: flatAux ku (n + 1) (hist ++ [(x, n)]) xs

private lemma histLookup_append (h1 h2 : List (ℕ × ℕ)) (x : ℕ) :
    histLookup (h1 ++ h2) x =
      match histLookup h1 x with
      | some v => some v
      | none => histLookup h2 x := by
  induction h1 with
  | nil => rfl
  | cons p t ih =>
      rcases p with ⟨a, r⟩
      simp only [List.cons_append, histLookup]
      split_ifs with hxa
      · rfl
      · exact ih

private lemma flatAux_eq_rgsListAux (ku : ℕ) :
    ∀ (xs seen : List ℕ) (hist : List (ℕ × ℕ)),
      seen.length = hist.length + ku →
      (∀ z, (z < ku ∨ (histLookup hist z).isSome) ↔ z ∈ seen) →
      (∀ z, z < ku → firstIdxAux seen z 0 = z) →
      (∀ z r, ku ≤ z → histLookup hist z = some r → firstIdxAux seen z 0 = r) →
      flatAux ku seen.length hist xs = rgsListAux xs seen := by
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons x xs ih =>
      intro seen hist hlen hmem hlt hge
      unfold flatAux rgsListAux
      by_cases hx : x < ku
      · rw [if_pos hx]
        have hxmem : x ∈ seen := (hmem x).mp (Or.inl hx)
        have helem : seen.elem x = true := List.elem_eq_true_of_mem hxmem
        rw [if_pos helem, hlt x hx]
        exact congrArg (x :: ·) (ih seen hist hlen hmem hlt hge)
      · rw [if_neg hx]
        have hxge : ku ≤ x := Nat.le_of_not_lt hx
        cases hhl : histLookup hist x with
        | some r =>
            have hsome : (histLookup hist x).isSome = true := by simp [hhl]
            have hxmem : x ∈ seen := (hmem x).mp (Or.inr hsome)
            have helem : seen.elem x = true := List.elem_eq_true_of_mem hxmem
            rw [if_pos helem, hge x r hxge hhl]
            exact congrArg (r :: ·) (ih seen hist hlen hmem hlt hge)
        | none =>
            have hxnmem : x ∉ seen := by
              intro hm
              rcases (hmem x).mpr hm with h1 | h2
              · exact hx h1
              · simp [hhl] at h2
            rw [if_neg (by simp [hxnmem])]
            have hlen' : (seen ++ [x]).length = (hist ++ [(x, seen.length)]).length + ku := by
              simp [hlen]; omega
            have hmem' : ∀ z, (z < ku ∨ (histLookup (hist ++ [(x, seen.length)]) z).isSome) ↔
                z ∈ seen ++ [x] := by
              intro z
              simp only [List.mem_append, List.mem_singleton, histLookup_append]
              by_cases hzx : z = x
              · subst hzx
                simp [hhl, histLookup]
              · have hne : (histLookup [(x, seen.length)] z) = none := by
                  simp [histLookup, beq_false_of_ne hzx]
                cases hhz : histLookup hist z with
                | some _ => simp [(hmem z).mp (Or.inr (by simp [hhz]))]
                | none =>
                    change (z < ku ∨ (histLookup [(x, seen.length)] z).isSome = true) ↔ z ∈ seen ∨ z = x
                    rw [hne]
                    have hzns : z ∉ seen ↔ ¬ z < ku := by
                      constructor
                      · intro hn hk; exact hn ((hmem z).mp (Or.inl hk))
                      · intro hk hm; rcases (hmem z).mpr hm with h1 | h2
                        · exact hk h1
                        · simp [hhz] at h2
                    simp only [Option.isSome_none, Bool.false_eq_true, or_false]
                    tauto
            have hlt' : ∀ z, z < ku → firstIdxAux (seen ++ [x]) z 0 = z := by
              intro z hz
              rw [firstIdxAux_append_of_mem seen [x] z 0 ((hmem z).mp (Or.inl hz))]
              exact hlt z hz
            have hge' : ∀ z r, ku ≤ z → histLookup (hist ++ [(x, seen.length)]) z = some r →
                firstIdxAux (seen ++ [x]) z 0 = r := by
              intro z r hz hlk
              rw [histLookup_append] at hlk
              cases hhz : histLookup hist z with
              | some r0 =>
                  rw [hhz] at hlk
                  injection hlk with hr0
                  subst hr0
                  have hzmem : z ∈ seen := (hmem z).mp (Or.inr (by simp [hhz]))
                  rw [firstIdxAux_append_of_mem seen [x] z 0 hzmem]
                  exact hge z r0 hz hhz
              | none =>
                  rw [hhz] at hlk
                  dsimp only at hlk
                  simp only [histLookup] at hlk
                  by_cases hzx : z = x
                  · subst hzx
                    simp only [beq_self_eq_true, ↓reduceIte] at hlk
                    injection hlk with hr
                    subst hr
                    rw [firstIdxAux_append_self seen z 0 hxnmem, Nat.zero_add]
                  · simp [beq_false_of_ne hzx] at hlk
            have hlen1 : (seen ++ [x]).length = seen.length + 1 := by simp
            have ih' := ih (seen ++ [x]) (hist ++ [(x, seen.length)]) hlen' hmem' hlt' hge'
            rw [hlen1] at ih'
            exact congrArg (seen.length :: ·) ih'

private lemma flatAux_init_eq (ku : ℕ) (xs : List ℕ) :
    flatAux ku ku [] xs = rgsFrom ku xs := by
  have h := flatAux_eq_rgsListAux ku xs (List.range ku) [] (by simp)
    (fun z => by simp [histLookup])
    (fun z hz => by
      have hsub : ∀ n acc, z < n → firstIdxAux (List.range n) z acc = acc + z := by
        intro n
        induction n with
        | zero => intro _ h; omega
        | succ k ih =>
            intro acc hk
            rw [List.range_succ]
            by_cases hzk : z < k
            · rw [firstIdxAux_append_of_mem (List.range k) [k] z acc (List.mem_range.mpr hzk)]
              exact ih acc hzk
            · have hzeq : z = k := by omega
              subst hzeq
              rw [firstIdxAux_append_self (List.range z) z acc (by simp), List.length_range]
      simpa using hsub ku 0 hz)
    (fun _ _ _ hlk => by simp [histLookup] at hlk)
  simpa [rgsFrom] using h

private def flatStep (ku n : ℕ) (hist : List (ℕ × ℕ)) (x : ℕ) : ℕ × ℕ × List (ℕ × ℕ) :=
  if x < ku then (x, n, hist)
  else match histLookup hist x with
    | some r => (r, n, hist)
    | none => (n, n + 1, hist ++ [(x, n)])

private lemma flatAux_cons (ku n : ℕ) (hist : List (ℕ × ℕ)) (x : ℕ) (xs : List ℕ) :
    flatAux ku n hist (x :: xs) =
      (flatStep ku n hist x).1 ::
        flatAux ku (flatStep ku n hist x).2.1 (flatStep ku n hist x).2.2 xs := by
  by_cases hx : x < ku
  · conv_lhs => unfold flatAux
    simp [flatStep, hx]
  · conv_lhs => unfold flatAux
    simp only [hx, ↓reduceIte, flatStep]
    cases histLookup hist x <;> rfl

private lemma packBaseList_cons6 (base r0 r1 r2 r3 r4 r5 : ℕ) :
    packBaseList base [r0, r1, r2, r3, r4, r5] =
      ((((r0 * base + r1) * base + r2) * base + r3) * base + r4) * base + r5 := by
  simp [packBaseList, List.foldl]

private lemma flatStep_step {ku n : ℕ} {hist : List (ℕ × ℕ)} {f : ℕ → Option ℕ}
    (hf : ∀ z, ku ≤ z → histLookup hist z = f z)
    (x : ℕ) (r : ℕ) (n' : ℕ) (hr : r = if x < ku then x else match f x with | some v => v | none => n)
    (hn : n' = if x < ku then n else match f x with | some _ => n | none => n + 1) :
    (flatStep ku n hist x).1 = r ∧
    (flatStep ku n hist x).2.1 = n' ∧
    (∀ z, ku ≤ z → histLookup (flatStep ku n hist x).2.2 z =
      match f z with | some v => some v | none => if z == x then some r else none) := by
  unfold flatStep
  by_cases hx : x < ku
  · simp only [hx, ↓reduceIte] at hr hn ⊢
    refine ⟨hr.symm, hn.symm, fun z hz => ?_⟩
    rw [hf z hz]
    cases hfz : f z with
    | some v => rfl
    | none =>
        have hne : (z == x) = false := beq_false_of_ne (by omega)
        simp [hne]
  · have hxk : ku ≤ x := Nat.le_of_not_lt hx
    simp only [hx, ↓reduceIte, hf x hxk] at hr hn ⊢
    cases hfx : f x with
    | some v =>
        simp only [hfx] at hr hn ⊢
        refine ⟨hr.symm, hn.symm, fun z hz => ?_⟩
        rw [hf z hz]
        cases hfz : f z with
        | some _ => rfl
        | none =>
            have hne : z ≠ x := by intro heq; subst heq; rw [hfx] at hfz; cases hfz
            simp [beq_false_of_ne hne]
    | none =>
        simp only [hfx] at hr hn ⊢
        refine ⟨hr.symm, hn.symm, fun z hz => ?_⟩
        rw [histLookup_append, hf z hz]
        cases hfz : f z with
        | some _ => rfl
        | none =>
            subst hr
            rfl

lemma flatRgsPackKu_eq (ku base a0 a1 a2 a3 a4 a5 : ℕ) :
    flatRgsPackKu ku base a0 a1 a2 a3 a4 a5 =
      packBaseList base (rgsFrom ku [a0, a1, a2, a3, a4, a5]) := by
  rw [← flatAux_init_eq]
  rw [flatAux_cons, flatAux_cons, flatAux_cons, flatAux_cons, flatAux_cons, flatAux_cons]
  simp only [flatAux, packBaseList_cons6]
  unfold flatRgsPackKu
  dsimp only
  let p0 := if a0 < ku then (a0, ku) else (ku, ku + 1)
  let r0 := p0.1; let n1 := p0.2
  let p1 := if a1 < ku then (a1, n1) else if a1 == a0 then (r0, n1) else (n1, n1 + 1)
  let r1 := p1.1; let n2 := p1.2
  let p2 := if a2 < ku then (a2, n2) else if a2 == a0 then (r0, n2) else if a2 == a1 then (r1, n2) else (n2, n2 + 1)
  let r2 := p2.1; let n3 := p2.2
  let p3 := if a3 < ku then (a3, n3) else if a3 == a0 then (r0, n3) else if a3 == a1 then (r1, n3) else if a3 == a2 then (r2, n3) else (n3, n3 + 1)
  let r3 := p3.1; let n4 := p3.2
  let p4 := if a4 < ku then (a4, n4) else if a4 == a0 then (r0, n4) else if a4 == a1 then (r1, n4) else if a4 == a2 then (r2, n4) else if a4 == a3 then (r3, n4) else (n4, n4 + 1)
  let r4 := p4.1; let n5 := p4.2
  let r5 := if a5 < ku then a5 else if a5 == a0 then r0 else if a5 == a1 then r1 else if a5 == a2 then r2 else if a5 == a3 then r3 else if a5 == a4 then r4 else n5
  let f0 : ℕ → Option ℕ := fun _ => none
  let f1 : ℕ → Option ℕ := fun z => match f0 z with | some v => some v | none => if z == a0 then some r0 else none
  let f2 : ℕ → Option ℕ := fun z => match f1 z with | some v => some v | none => if z == a1 then some r1 else none
  let f3 : ℕ → Option ℕ := fun z => match f2 z with | some v => some v | none => if z == a2 then some r2 else none
  let f4 : ℕ → Option ℕ := fun z => match f3 z with | some v => some v | none => if z == a3 then some r3 else none
  let f5 : ℕ → Option ℕ := fun z => match f4 z with | some v => some v | none => if z == a4 then some r4 else none
  have hs0 := flatStep_step (ku := ku) (n := ku) (hist := []) (f := f0) (fun _ _ => rfl) a0 r0 n1
    (by dsimp only [r0, p0]; split_ifs <;> rfl) (by dsimp only [n1, p0]; split_ifs <;> rfl)
  let st0 := flatStep ku ku [] a0
  have hs1 := flatStep_step (ku := ku) (n := st0.2.1) (hist := st0.2.2) (f := f1) hs0.2.2 a1 r1 n2
    (by rw [hs0.2.1]; dsimp only [r1, p1, f1, f0]; split_ifs <;> rfl)
    (by rw [hs0.2.1]; dsimp only [n2, p1, f1, f0]; split_ifs <;> rfl)
  let st1 := flatStep ku st0.2.1 st0.2.2 a1
  have hs2 := flatStep_step (ku := ku) (n := st1.2.1) (hist := st1.2.2) (f := f2) hs1.2.2 a2 r2 n3
    (by rw [hs1.2.1]; dsimp only [r2, p2, f2, f1, f0]; split_ifs <;> rfl)
    (by rw [hs1.2.1]; dsimp only [n3, p2, f2, f1, f0]; split_ifs <;> rfl)
  let st2 := flatStep ku st1.2.1 st1.2.2 a2
  have hs3 := flatStep_step (ku := ku) (n := st2.2.1) (hist := st2.2.2) (f := f3) hs2.2.2 a3 r3 n4
    (by rw [hs2.2.1]; dsimp only [r3, p3, f3, f2, f1, f0]; split_ifs <;> rfl)
    (by rw [hs2.2.1]; dsimp only [n4, p3, f3, f2, f1, f0]; split_ifs <;> rfl)
  let st3 := flatStep ku st2.2.1 st2.2.2 a3
  have hs4 := flatStep_step (ku := ku) (n := st3.2.1) (hist := st3.2.2) (f := f4) hs3.2.2 a4 r4 n5
    (by rw [hs3.2.1]; dsimp only [r4, p4, f4, f3, f2, f1, f0]; split_ifs <;> rfl)
    (by rw [hs3.2.1]; dsimp only [n5, p4, f4, f3, f2, f1, f0]; split_ifs <;> rfl)
  let st4 := flatStep ku st3.2.1 st3.2.2 a4
  let n6 := if a5 < ku then n5 else if a5 == a0 then n5 else if a5 == a1 then n5 else if a5 == a2 then n5 else if a5 == a3 then n5 else if a5 == a4 then n5 else n5 + 1
  have hs5 := flatStep_step (ku := ku) (n := st4.2.1) (hist := st4.2.2) (f := f5) hs4.2.2 a5 r5 n6
    (by rw [hs4.2.1]; dsimp only [r5, f5, f4, f3, f2, f1, f0]; split_ifs <;> rfl)
    (by rw [hs4.2.1]; dsimp only [n6, f5, f4, f3, f2, f1, f0]; split_ifs <;> rfl)
  change ((((r0 * base + r1) * base + r2) * base + r3) * base + r4) * base + r5 =
    ((((st0.1 * base + st1.1) * base + st2.1) * base + st3.1) * base + st4.1) * base +
      (flatStep ku st4.2.1 st4.2.2 a5).1
  rw [hs0.1, hs1.1, hs2.1, hs3.1, hs4.1, hs5.1]

def canonV1FlatN (base a1 b1 c1 a2 b2 c2 : ℕ) : ℕ :=
  min (flatRgsPackKu 0 base a1 b1 c1 a2 b2 c2)
  (min (flatRgsPackKu 0 base a1 b1 c1 b2 a2 c2)
  (min (flatRgsPackKu 0 base b1 a1 c1 a2 b2 c2)
  (min (flatRgsPackKu 0 base b1 a1 c1 b2 a2 c2)
  (min (flatRgsPackKu 0 base a2 b2 c2 a1 b1 c1)
  (min (flatRgsPackKu 0 base a2 b2 c2 b1 a1 c1)
  (min (flatRgsPackKu 0 base b2 a2 c2 a1 b1 c1)
       (flatRgsPackKu 0 base b2 a2 c2 b1 a1 c1)))))))

def canonV1Flat {m : ℕ} (p : V1Flag m × V1Flag m) : ℕ :=
  canonV1FlatN m p.1.1.1.val p.1.1.2.1.val p.1.1.2.2.val p.2.1.1.val p.2.1.2.1.val p.2.1.2.2.val

private lemma listMin_single (x : ℕ) : listMin [x] = x := rfl

private lemma listMin_cons_cons (x y : ℕ) (zs : List ℕ) :
    listMin (x :: y :: zs) = min x (listMin (y :: zs)) := by
  unfold listMin
  change List.foldl min (min x y) zs = min x (List.foldl min y zs)
  induction zs generalizing x y with
  | nil => rfl
  | cons z zs ih =>
      simp only [List.foldl_cons]
      rw [min_assoc x y z, ih x (min y z)]

lemma canonV1FlatN_eq (base a1 b1 c1 a2 b2 c2 : ℕ) :
    canonV1FlatN base a1 b1 c1 a2 b2 c2 = canonV1CodeN base a1 b1 c1 a2 b2 c2 := by
  unfold canonV1FlatN canonV1CodeN
  simp only [listMin_cons_cons, listMin_single, flatRgsPackKu_eq]

lemma canonV1Flat_eq {m : ℕ} (p : V1Flag m × V1Flag m) :
    canonV1Flat p = canonV1Code p :=
  canonV1FlatN_eq _ _ _ _ _ _ _

def canonV3FlatN (b : Fin 3) (base a0 a1 a2 b0 b1 b2 : ℕ) : ℕ :=
  match b with
  | 0 =>
      min (flatRgsPackKu 1 base a0 a1 a2 b0 b1 b2)
      (min (flatRgsPackKu 1 base a0 a2 a1 b0 b2 b1)
      (min (flatRgsPackKu 1 base a1 a0 a2 b1 b0 b2)
      (min (flatRgsPackKu 1 base a2 a0 a1 b2 b0 b1)
      (min (flatRgsPackKu 1 base a1 a2 a0 b1 b2 b0)
      (min (flatRgsPackKu 1 base a2 a1 a0 b2 b1 b0)
      (min (flatRgsPackKu 1 base b0 b1 b2 a0 a1 a2)
      (min (flatRgsPackKu 1 base b0 b2 b1 a0 a2 a1)
      (min (flatRgsPackKu 1 base b1 b0 b2 a1 a0 a2)
      (min (flatRgsPackKu 1 base b2 b0 b1 a2 a0 a1)
      (min (flatRgsPackKu 1 base b1 b2 b0 a1 a2 a0)
           (flatRgsPackKu 1 base b2 b1 b0 a2 a1 a0)))))))))))
  | 1 =>
      min (flatRgsPackKu 2 base a0 a1 a2 b0 b1 b2)
      (min (flatRgsPackKu 2 base a1 a0 a2 b1 b0 b2)
      (min (flatRgsPackKu 2 base b0 b1 b2 a0 a1 a2)
           (flatRgsPackKu 2 base b1 b0 b2 a1 a0 a2)))
  | 2 =>
      let mp (c0 c1 c2 c : ℕ) : ℕ := if c == 0 then c0 else if c == 1 then c1 else if c == 2 then c2 else c
      let e (c0 c1 c2 x0 x1 x2 y0 y1 y2 : ℕ) : ℕ :=
        flatRgsPackKu 3 base (mp c0 c1 c2 x0) (mp c0 c1 c2 x1) (mp c0 c1 c2 x2)
                             (mp c0 c1 c2 y0) (mp c0 c1 c2 y1) (mp c0 c1 c2 y2)
      min (e 0 1 2 a0 a1 a2 b0 b1 b2)
      (min (e 1 0 2 a0 a2 a1 b0 b2 b1)
      (min (e 0 2 1 a1 a0 a2 b1 b0 b2)
      (min (e 2 0 1 a2 a0 a1 b2 b0 b1)
      (min (e 1 2 0 a1 a2 a0 b1 b2 b0)
      (min (e 2 1 0 a2 a1 a0 b2 b1 b0)
      (min (e 0 1 2 b0 b1 b2 a0 a1 a2)
      (min (e 1 0 2 b0 b2 b1 a0 a2 a1)
      (min (e 0 2 1 b1 b0 b2 a1 a0 a2)
      (min (e 2 0 1 b2 b0 b1 a2 a0 a1)
      (min (e 1 2 0 b1 b2 b0 a1 a2 a0)
           (e 2 1 0 b2 b1 b0 a2 a1 a0)))))))))))

def canonV3Flat {m : ℕ} (b : Fin 3) (p : V3Flag m × V3Flag m) : ℕ :=
  canonV3FlatN b m p.1.1.val p.1.2.1.val p.1.2.2.val p.2.1.val p.2.2.1.val p.2.2.2.val

lemma canonV3FlatN_eq (b : Fin 3) (base a0 a1 a2 b0 b1 b2 : ℕ) :
    canonV3FlatN b base a0 a1 a2 b0 b1 b2 = canonV3CodeN b base a0 a1 a2 b0 b1 b2 := by
  fin_cases b
  · unfold canonV3FlatN canonV3CodeN
    simp only [listMin_cons_cons, listMin_single, flatRgsPackKu_eq]
  · unfold canonV3FlatN canonV3CodeN
    simp only [listMin_cons_cons, listMin_single, flatRgsPackKu_eq]
  · unfold canonV3FlatN canonV3CodeN
    dsimp only
    simp only [listMin_cons_cons, listMin_single, flatRgsPackKu_eq]

lemma canonV3Flat_eq {m : ℕ} (b : Fin 3) (p : V3Flag m × V3Flag m) :
    canonV3Flat b p = canonV3Code b p :=
  canonV3FlatN_eq _ _ _ _ _ _ _ _

end Erdos811
