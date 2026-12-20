import Erdos811.K5MinusP4FastShard

namespace Erdos811

/-!
# Pure-Integer Putinar SOS3 Verification Core (`K_{2,3}` at `m = 6`)

Proves the exact polynomial SOS3 + box-residual bound over `ℤ` for any canonical
Tutte–Berge mask `oid ∈ {0, 1, 2, 3}`, reusing `BitTrie` from `K5MinusP4FastShard`.

Given:
- `P_sp : List (List (Nat × Int))` — sparse rows of `P_int[e][c] = D_m * P_Q[e][c]`
- `D_e : List Int` (strictly positive) and `L_cols : List (List (Nat × Int))` (column `t` of `L_int[e]`)
- `Q_up : List (Nat × Nat × Int)` — upper-triangular entries `(a, b, Q_int[e][a][b])` with `a ≤ b`
- `T2_grp`, `T1_grp` — 3-stage factored evaluation of `f_int`
- `R_list : List (Nat × Nat × Nat × Int)` — exact residual monomials `c_Az * D_m^2 * Az_int + c_f * f_int`

Every check is a pure-kernel `Bool` function verified via `decide +kernel`, with zero
floating-point operations, zero `ℚ` overhead, and zero `Array` indexing inside the kernel.
-/

/-! ### 1. Monomial Sorting & `BitTrie`-Backed Degree-3 Polynomials -/

def sos3Sort3 (a b c : Nat) : Nat × Nat × Nat :=
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  if y ≤ c then (x, y, c)
  else if x ≤ c then (x, c, y)
  else (c, x, y)

def zget {kp1 : Nat} (Z : Fin kp1 → Int) (i : Nat) : Int :=
  if h : i < kp1 then Z ⟨i, h⟩ else 0

lemma sos3Sort3_mul {kp1 : Nat} (Z : Fin kp1 → Int) (a b c : Nat) :
    zget Z (sos3Sort3 a b c).1 * zget Z (sos3Sort3 a b c).2.1 * zget Z (sos3Sort3 a b c).2.2 =
    zget Z a * zget Z b * zget Z c := by
  unfold sos3Sort3
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;>
    simp only [h1, h2, h3, ↓reduceIte] <;> ring

lemma sos3Sort3_lt {kp1 a b c : Nat} (ha : a < kp1) (hb : b < kp1) (hc : c < kp1) :
    let s := sos3Sort3 a b c
    s.1 ≤ s.2.1 ∧ s.2.1 ≤ s.2.2 ∧ s.2.2 < kp1 := by
  unfold sos3Sort3
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;>
    simp [h1, h2, h3] <;> omega

/-- Exact closed-form index for sorted triples `0 ≤ a ≤ b ≤ c < kp1` (0-based lex order). -/
def mon3Idx (kp1 a b c : Nat) : Nat :=
  let s := sos3Sort3 a b c
  let x := s.1; let y := s.2.1; let z := s.2.2
  let c3 (n : Nat) := n * (n - 1) * (n - 2) / 6
  let c2 (n : Nat) := n * (n - 1) / 2
  (c3 (kp1 + 2) - c3 (kp1 - x + 2)) + (c2 (kp1 - x + 1) - c2 (kp1 - y + 1)) + (z - y)

/-- Number of sorted triples `0 ≤ a ≤ b ≤ c < kp1`. -/
def mon3Count (kp1 : Nat) : Nat :=
  (kp1 + 2) * (kp1 + 1) * kp1 / 6

/-- Check that `mon3List` enumerates every `(idx, x, y, z)` with `idx = mon3Idx kp1 x y z`
in order `0, 1, ..., mon3Count kp1 - 1` and `x ≤ y ≤ z < kp1`. -/
def checkMon3List (kp1 : Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | idx, [] => idx == mon3Count kp1
  | idx, (x, y, z) :: rest =>
      decide (x ≤ y ∧ y ≤ z ∧ z < kp1 ∧ mon3Idx kp1 x y z == idx) &&
      checkMon3List kp1 (idx + 1) rest

/-- Evaluate a `BitTrie Int` (depth 10) over a `mon3List` at `Z`. -/
def evalMonTrie {kp1 : Nat} (Z : Fin kp1 → Int) (t : BitTrie Int) (idx : Nat) :
    List (Nat × Nat × Nat) → Int
  | [] => 0
  | (a, b, c) :: rest =>
      t.get 10 idx * (zget Z a * zget Z b * zget Z c) + evalMonTrie Z t (idx + 1) rest

/-! ### 2. Clean `mon3Idx` Table via Depth-10 `BitTrie` -/

/-- Check a `BitTrie (Nat × Nat × Nat)` maps every `mon3Idx kp1 a b c` to `(a, b, c)`
for all `0 ≤ a ≤ b ≤ c < kp1`, and simultaneously equals `mon3`. -/
def checkMon3Exact (kp1 : Nat) (mon3 : List (Nat × Nat × Nat)) : Bool :=
  let n := mon3.length
  if decide (n == mon3Count kp1 && n ≤ 1024) then
    let bt := BitTrie.ofList 10 mon3 (0, 0, 0)
    (List.range kp1).all fun a =>
      (List.range (kp1 - a)).all fun db =>
        let b := a + db
        (List.range (kp1 - b)).all fun dc =>
          let c := b + dc
          let idx := mon3Idx kp1 a b c
          decide (idx < n ∧ bt.get 10 idx == (a, b, c))
  else false

lemma mon3_get_of_checkMon3Exact {kp1 : Nat} {mon3 : List (Nat × Nat × Nat)}
    (h : checkMon3Exact kp1 mon3 = true) :
    mon3.length = mon3Count kp1 ∧ mon3.length ≤ 1024 ∧
    ∀ a b c, a < kp1 → b < kp1 → c < kp1 →
      ∃ hlt : mon3Idx kp1 a b c < mon3.length,
        mon3[mon3Idx kp1 a b c]'hlt = sos3Sort3 a b c := by
  unfold checkMon3Exact at h
  by_cases hdim : decide (mon3.length == mon3Count kp1 && mon3.length ≤ 1024) = true
  · rw [if_pos hdim] at h
    simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hdim
    refine ⟨hdim.1, hdim.2, fun a b c ha hb hc => ?_⟩
    have hsort := sos3Sort3_lt ha hb hc
    have h1 : (sos3Sort3 a b c).1 < kp1 := by omega
    have h2 : (sos3Sort3 a b c).2.1 < kp1 := by omega
    have h3 : (sos3Sort3 a b c).2.2 < kp1 := by omega
    have hidx_eq : mon3Idx kp1 a b c = mon3Idx kp1 (sos3Sort3 a b c).1 (sos3Sort3 a b c).2.1 (sos3Sort3 a b c).2.2 := by
      unfold mon3Idx
      have hss : sos3Sort3 (sos3Sort3 a b c).1 (sos3Sort3 a b c).2.1 (sos3Sort3 a b c).2.2 = sos3Sort3 a b c := by
        have hxy : (sos3Sort3 a b c).1 ≤ (sos3Sort3 a b c).2.1 := hsort.1
        have hyz : (sos3Sort3 a b c).2.1 ≤ (sos3Sort3 a b c).2.2 := hsort.2.1
        generalize (sos3Sort3 a b c) = s at hxy hyz ⊢
        rcases s with ⟨sx, sy, sz⟩
        dsimp only at hxy hyz
        unfold sos3Sort3
        simp only [hxy, hyz, ↓reduceIte]
      rw [hss]
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
    have hx := h (sos3Sort3 a b c).1 h1 ((sos3Sort3 a b c).2.1 - (sos3Sort3 a b c).1) (by omega)
      ((sos3Sort3 a b c).2.2 - (sos3Sort3 a b c).2.1) (by omega)
    have hadd1 : (sos3Sort3 a b c).1 + ((sos3Sort3 a b c).2.1 - (sos3Sort3 a b c).1) = (sos3Sort3 a b c).2.1 := by omega
    have hadd2 : (sos3Sort3 a b c).2.1 + ((sos3Sort3 a b c).2.2 - (sos3Sort3 a b c).2.1) = (sos3Sort3 a b c).2.2 := by omega
    rw [hadd1, hadd2] at hx
    rw [hidx_eq]
    refine ⟨hx.1, ?_⟩
    have hbt := BitTrie.get_ofList 10 mon3 (0, 0, 0) (by omega) _ hx.1
    rw [hbt, getElem!_pos mon3 _ hx.1] at hx
    exact hx.2
  · rw [if_neg hdim] at h; cases h

private lemma evalMonTrie_upd_ne {kp1 : Nat} (Z : Fin kp1 → Int)
    {t : BitTrie Int} (hwf : t.WF 10) (target : Nat) (v : Int) (ht : target < 1024) :
    ∀ (idx : Nat) (l : List (Nat × Nat × Nat)),
      idx + l.length ≤ 1024 → target < idx →
      evalMonTrie Z (t.upd 10 target (· + v)) idx l = evalMonTrie Z t idx l := by
  intro idx l
  induction l generalizing idx with
  | nil => intros; rfl
  | cons p rest ih =>
      rcases p with ⟨a, b, c⟩
      intro hlen hlt
      simp only [List.length_cons] at hlen
      unfold evalMonTrie
      rw [BitTrie.get_upd hwf (· + v) target idx ht (by omega), if_neg (by omega)]
      rw [ih (idx + 1) (by omega) (by omega)]

lemma evalMonTrie_upd_at {kp1 : Nat} (Z : Fin kp1 → Int)
    {t : BitTrie Int} (hwf : t.WF 10)
    (mon3 : List (Nat × Nat × Nat)) (hlen : mon3.length ≤ 1024)
    (tgt : Nat) (htgt : tgt < mon3.length) (v : Int) :
    let p := mon3[tgt]'htgt
    evalMonTrie Z (t.upd 10 tgt (· + v)) 0 mon3 =
      evalMonTrie Z t 0 mon3 + v * (zget Z p.1 * zget Z p.2.1 * zget Z p.2.2) := by
  have hgen : ∀ (idx : Nat) (l : List (Nat × Nat × Nat)) (k : Nat) (hk : k < l.length),
      idx + l.length ≤ 1024 →
      evalMonTrie Z (t.upd 10 (idx + k) (· + v)) idx l =
        evalMonTrie Z t idx l +
          v * (zget Z (l[k]'hk).1 * zget Z (l[k]'hk).2.1 * zget Z (l[k]'hk).2.2) := by
    intro idx l
    induction l generalizing idx with
    | nil => intro _ hk; simp at hk
    | cons p rest ih =>
        intro k hk hlen'
        simp only [List.length_cons] at hlen'
        cases k with
        | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            unfold evalMonTrie
            rw [BitTrie.get_upd hwf (· + v) idx idx (by omega) (by omega), if_pos rfl]
            rw [evalMonTrie_upd_ne Z hwf idx v (by omega) (idx + 1) rest (by omega) (by omega)]
            ring
        | succ k' =>
            have hk' : k' < rest.length := by simp at hk; omega
            simp only [List.getElem_cons_succ]
            unfold evalMonTrie
            have hadd : idx + (k' + 1) = (idx + 1) + k' := by omega
            rw [hadd]
            rw [BitTrie.get_upd hwf (· + v) (idx + 1 + k') idx (by omega) (by omega), if_neg (by omega)]
            rw [ih (idx + 1) k' hk' (by omega)]
            ring
  simpa using hgen 0 mon3 tgt htgt (by omega)

/-! ### 3. Sparse `P`, `L D L^T`, `Az`, `T2`, `T1`, `f`, and Residual Bounds -/

def evalSparseDot {kp1 : Nat} (Z : Fin kp1 → Int) : List (Nat × Int) → Int
  | [] => 0
  | (c, v) :: rest => v * zget Z c + evalSparseDot Z rest

/-- Upper-triangular evaluation `∑ (a, b, q) ∈ qUp, (if a=b then 1 else 2) * q * Z_a * Z_b`. -/
def evalQUp {kp1 : Nat} (Z : Fin kp1 → Int) : List (Nat × Nat × Int) → Int
  | [] => 0
  | (a, b, q) :: rest =>
      (if a = b then (1 : Int) else 2) * q * zget Z a * zget Z b + evalQUp Z rest

/-- Exact `L D L^T` quadratic form `∑ (d, col) ∈ ldCols, d * (∑ (a, l) ∈ col, l * Z_a)^2`. -/
def evalLDLT {kp1 : Nat} (Z : Fin kp1 → Int) : List (Int × List (Nat × Int)) → Int
  | [] => 0
  | (d, col) :: rest =>
      let s := evalSparseDot Z col
      d * (s * s) + evalLDLT Z rest

lemma evalLDLT_nonneg {kp1 : Nat} (Z : Fin kp1 → Int) :
    ∀ (ldCols : List (Int × List (Nat × Int))),
      (ldCols.all fun p => decide (0 ≤ p.1)) = true →
      0 ≤ evalLDLT Z ldCols := by
  intro ldCols hpos
  induction ldCols with
  | nil => simp [evalLDLT]
  | cons p rest ih =>
      rcases p with ⟨d, col⟩
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpos
      unfold evalLDLT
      have h1 : 0 ≤ d * (evalSparseDot Z col * evalSparseDot Z col) :=
        mul_nonneg hpos.1 (mul_self_nonneg _)
      exact add_nonneg h1 (ih hpos.2)

/-- Ultra-fast per-edge `L_e D_e L_e^T` check: store `L_cols` as `(d, col)` where `col` is a
dense list of length `kp1` (with `0 ≤ d`). -/
def evalDenseDot {kp1 : Nat} (Z : Fin kp1 → Int) : Nat → List Int → Int
  | _, [] => 0
  | a, l :: rest => l * zget Z a + evalDenseDot Z (a + 1) rest

def evalDenseLDLT {kp1 : Nat} (Z : Fin kp1 → Int) : List (Int × List Int) → Int
  | [] => 0
  | (d, col) :: rest =>
      let s := evalDenseDot Z 0 col
      d * (s * s) + evalDenseLDLT Z rest

lemma evalDenseLDLT_nonneg {kp1 : Nat} (Z : Fin kp1 → Int) :
    ∀ (ldCols : List (Int × List Int)),
      (ldCols.all fun p => decide (0 ≤ p.1)) = true →
      0 ≤ evalDenseLDLT Z ldCols := by
  intro ldCols hpos
  induction ldCols with
  | nil => simp [evalDenseLDLT]
  | cons p rest ih =>
      rcases p with ⟨d, col⟩
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpos
      unfold evalDenseLDLT
      exact add_nonneg (mul_nonneg hpos.1 (mul_self_nonneg _)) (ih hpos.2)

/-- Expand `(evalDenseDot Z a col) * (evalDenseDot Z b col)` cleanly for `Q_e` check! -/
private def rowDotCol (a b : Nat) (ldCols : List (Int × List Int)) : Int :=
  ldCols.foldl (fun acc (d, col) => acc + d * col[a]! * col[b]!) 0

private def checkRowQ (_kp1 a : Nat) (ldCols : List (Int × List Int)) (qRow : List Int) : Bool :=
  (qRow.zip (List.range qRow.length)).all fun (qval, db) =>
    qval == rowDotCol a (a + db) ldCols

def checkLDLTAll (kp1 : Nat) (ldCols : List (Int × List Int)) (qRows : List (List Int)) : Bool :=
  (ldCols.all fun p => decide (0 ≤ p.1 && p.2.length == kp1)) &&
  decide (qRows.length == kp1) &&
  (qRows.zip (List.range kp1)).all fun (row, a) =>
    decide (row.length == kp1 - a) && checkRowQ kp1 a ldCols row

def evalQRowsUpper {kp1 : Nat} (Z : Fin kp1 → Int) (a : Nat) : List (List Int) → Int
  | [] => 0
  | row :: rest =>
      let rec goRow (b : Nat) : List Int → Int
        | [] => 0
        | q :: qs =>
            (if a = b then (1 : Int) else 2) * q * zget Z a * zget Z b + goRow (b + 1) qs
      goRow a row + evalQRowsUpper Z (a + 1) rest

/-- Soundness of `evalQRowsUpper`: if `checkLDLTAll kp1 ldCols qRows = true`, then for EVERY `Z`,
`evalQRowsUpper Z 0 qRows = evalDenseLDLT Z ldCols ≥ 0`! -/
private lemma rowDotCol_eq_sum (a b : Nat) (ldCols : List (Int × List Int)) :
    rowDotCol a b ldCols = (ldCols.map fun (d, col) => d * col[a]! * col[b]!).sum := by
  unfold rowDotCol
  have hgen : ∀ (l : List (Int × List Int)) (init : Int),
      l.foldl (fun acc (d, col) => acc + d * col[a]! * col[b]!) init =
        init + (l.map fun (d, col) => d * col[a]! * col[b]!).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons p rest ih =>
        rcases p with ⟨d, col⟩
        intro init
        rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
        ring
  simpa using hgen ldCols 0

private lemma evalDenseDot_eq_sum {kp1 : Nat} (Z : Fin kp1 → Int) (col : List Int) (start : Nat) :
    evalDenseDot Z start col = ∑ i ∈ Finset.range col.length, col[i]! * zget Z (start + i) := by
  induction col generalizing start with
  | nil => simp [evalDenseDot]
  | cons x xs ih =>
      rw [evalDenseDot, ih (start + 1), List.length_cons, Finset.sum_range_succ']
      simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.add_zero]
      have heq : ∑ i ∈ Finset.range xs.length, xs[i]! * zget Z (start + 1 + i) =
          ∑ i ∈ Finset.range xs.length, xs[i]! * zget Z (start + (i + 1)) :=
        Finset.sum_congr rfl fun i _ => by rw [show start + 1 + i = start + (i + 1) by omega]
      rw [heq]; ring

private lemma sum_upper_tri_col_sq {kp1 : Nat} (Z : Fin kp1 → Int) (col : List Int) (hlen : col.length = kp1) :
    (∑ a ∈ Finset.range kp1, ∑ db ∈ Finset.range (kp1 - a),
      (if a = a + db then (1 : Int) else 2) * (col[a]! * col[a + db]!) * zget Z a * zget Z (a + db)) =
    (evalDenseDot Z 0 col) * (evalDenseDot Z 0 col) := by
  let f : Nat → Int := fun a => col[a]! * zget Z a
  have hd : evalDenseDot Z 0 col = ∑ a ∈ Finset.range kp1, f a := by
    rw [evalDenseDot_eq_sum, hlen]
    refine Finset.sum_congr rfl fun a _ => by simp [f]
  rw [hd, Finset.sum_mul_sum]
  have hlhs : (∑ a ∈ Finset.range kp1, ∑ db ∈ Finset.range (kp1 - a),
      (if a = a + db then (1 : Int) else 2) * (col[a]! * col[a + db]!) * zget Z a * zget Z (a + db)) =
      ∑ a ∈ Finset.range kp1, (f a * f a + 2 * ∑ b ∈ Finset.Ico (a + 1) kp1, f a * f b) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    have hsplit : kp1 - a = (kp1 - a - 1) + 1 := by omega
    rw [hsplit, Finset.sum_range_succ']
    simp only [Nat.add_zero, ↓reduceIte, one_mul]
    have hdiag : col[a]! * col[a]! * zget Z a * zget Z a = f a * f a := by dsimp [f]; ring
    rw [hdiag, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun db _ => a + (db + 1)) ?_ ?_ ?_ ?_
    · intro db hdb; simp only [Finset.mem_range, Finset.mem_Ico] at hdb ⊢; omega
    · intro d1 _ d2 _ h; omega
    · intro b hb; simp only [Finset.mem_Ico] at hb; exact ⟨b - a - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro db _
      have hne : a ≠ a + (db + 1) := by omega
      simp only [if_neg hne, f]; ring
  rw [hlhs, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq : (∑ a ∈ Finset.range kp1, ∑ b ∈ Finset.range kp1, f a * f b) =
      (∑ a ∈ Finset.range kp1, f a * f a) +
      2 * ∑ a ∈ Finset.range kp1, ∑ b ∈ Finset.Ico (a + 1) kp1, f a * f b := by
    have hpart : ∀ a ∈ Finset.range kp1,
        ∑ b ∈ Finset.range kp1, f a * f b =
          (∑ b ∈ Finset.range a, f a * f b) + f a * f a +
          (∑ b ∈ Finset.Ico (a + 1) kp1, f a * f b) := by
      intro a ha
      have ha' := Finset.mem_range.mp ha
      have h1 : Finset.range kp1 = Finset.range a ∪ Finset.Ico a kp1 := by
        ext b; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have h2 : Finset.Ico a kp1 = insert a (Finset.Ico (a + 1) kp1) := by
        ext b; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_union (by rw [Finset.disjoint_left]; intro b hb1 hb2; simp at hb1 hb2; omega),
          h2, Finset.sum_insert (by simp)]
      ring
    rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsym : (∑ a ∈ Finset.range kp1, ∑ b ∈ Finset.range a, f a * f b) =
        ∑ a ∈ Finset.range kp1, ∑ b ∈ Finset.Ico (a + 1) kp1, f a * f b := by
      have s1 : (∑ a ∈ Finset.range kp1, ∑ b ∈ Finset.range a, f a * f b) =
          ∑ p ∈ (Finset.range kp1 ×ˢ Finset.range kp1).filter (fun p => p.2 < p.1), f p.1 * f p.2 := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext b; simp; have := Finset.mem_range.mp ha; omega) fun _ _ => rfl
      have s2 : (∑ a ∈ Finset.range kp1, ∑ b ∈ Finset.Ico (a + 1) kp1, f a * f b) =
          ∑ p ∈ (Finset.range kp1 ×ˢ Finset.range kp1).filter (fun p => p.1 < p.2), f p.1 * f p.2 := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext b; simp; omega) fun _ _ => rfl
      rw [s1, s2]
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p1 _ p2 _ heq; cases p1; cases p2; cases heq; rfl
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
      · intro p _; ring
    rw [hsym]; ring
  rw [hsq]

private lemma goRow_eq_sum {kp1 : Nat} (Z : Fin kp1 → Int) (a b0 : Nat) (row : List Int) :
    evalQRowsUpper.goRow Z a b0 row =
      ∑ db ∈ Finset.range row.length,
        (if a = b0 + db then (1 : Int) else 2) * row[db]! * zget Z a * zget Z (b0 + db) := by
  induction row generalizing b0 with
  | nil => simp [evalQRowsUpper.goRow]
  | cons q qs ih =>
      rw [evalQRowsUpper.goRow, ih (b0 + 1), List.length_cons, Finset.sum_range_succ']
      simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.add_zero]
      have heq : ∑ db ∈ Finset.range qs.length,
          (if a = b0 + 1 + db then (1 : Int) else 2) * qs[db]! * zget Z a * zget Z (b0 + 1 + db) =
          ∑ db ∈ Finset.range qs.length,
          (if a = b0 + (db + 1) then (1 : Int) else 2) * qs[db]! * zget Z a * zget Z (b0 + (db + 1)) :=
        Finset.sum_congr rfl fun db _ => by rw [show b0 + 1 + db = b0 + (db + 1) by omega]
      rw [heq]; ring

private lemma evalQRowsUpper_eq_sum {kp1 : Nat} (Z : Fin kp1 → Int) (a0 : Nat) (qRows : List (List Int)) :
    evalQRowsUpper Z a0 qRows =
      ∑ da ∈ Finset.range qRows.length,
        ∑ db ∈ Finset.range qRows[da]!.length,
          (if a0 + da = a0 + da + db then (1 : Int) else 2) *
            (qRows[da]!)[db]! * zget Z (a0 + da) * zget Z (a0 + da + db) := by
  induction qRows generalizing a0 with
  | nil => simp [evalQRowsUpper]
  | cons row rest ih =>
      rw [evalQRowsUpper, goRow_eq_sum, ih (a0 + 1), List.length_cons, Finset.sum_range_succ']
      simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.add_zero]
      have heq : ∑ da ∈ Finset.range rest.length, ∑ db ∈ Finset.range rest[da]!.length,
          (if a0 + 1 + da = a0 + 1 + da + db then (1 : Int) else 2) *
            (rest[da]!)[db]! * zget Z (a0 + 1 + da) * zget Z (a0 + 1 + da + db) =
          ∑ da ∈ Finset.range rest.length, ∑ db ∈ Finset.range rest[da]!.length,
          (if a0 + (da + 1) = a0 + (da + 1) + db then (1 : Int) else 2) *
            (rest[da]!)[db]! * zget Z (a0 + (da + 1)) * zget Z (a0 + (da + 1) + db) :=
        Finset.sum_congr rfl fun da _ => Finset.sum_congr rfl fun db _ => by
          rw [show a0 + 1 + da = a0 + (da + 1) by omega]
      rw [heq]; ring

theorem evalQRowsUpper_eq_LDLT {kp1 : Nat} (Z : Fin kp1 → Int)
    (ldCols : List (Int × List Int)) (qRows : List (List Int))
    (h : checkLDLTAll kp1 ldCols qRows = true) :
    evalQRowsUpper Z 0 qRows = evalDenseLDLT Z ldCols ∧ 0 ≤ evalQRowsUpper Z 0 qRows := by
  unfold checkLDLTAll at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hld, hqlen⟩, hrows⟩
  have heq : evalQRowsUpper Z 0 qRows = evalDenseLDLT Z ldCols := by
    rw [evalQRowsUpper_eq_sum]
    rw [hqlen]
    have hq_val : ∀ a db, a < kp1 → db < kp1 - a →
        (qRows[a]!)[db]! = rowDotCol a (a + db) ldCols ∧ qRows[a]!.length = kp1 - a := by
      intro a db ha hdb
      have hmem : (qRows[a]!, a) ∈ qRows.zip (List.range kp1) := by
        rw [List.mem_iff_getElem]
        refine ⟨a, by simp [hqlen, ha], ?_⟩
        rw [List.getElem_zip, getElem!_pos qRows a (by omega)]
        simp
      have hr : qRows[a]!.length = kp1 - a ∧ checkRowQ kp1 a ldCols qRows[a]! = true := by
        simpa using hrows _ hmem
      refine ⟨?_, hr.1⟩
      have hchk_r := hr.2
      unfold checkRowQ at hchk_r
      simp only [List.all_eq_true, beq_iff_eq] at hchk_r
      have hmem_db : ((qRows[a]!)[db]!, db) ∈ qRows[a]!.zip (List.range qRows[a]!.length) := by
        have hdblt : db < qRows[a]!.length := by rw [hr.1]; exact hdb
        rw [List.mem_iff_getElem]
        refine ⟨db, ?_, ?_⟩
        · rw [List.length_zip, List.length_range]; exact Nat.lt_min.mpr ⟨hdblt, hdblt⟩
        · rw [List.getElem_zip, getElem!_pos qRows[a]! db hdblt]
          simp
      exact hchk_r _ hmem_db
    have hsum1 : (∑ a ∈ Finset.range kp1, ∑ db ∈ Finset.range qRows[a]!.length,
        (if 0 + a = 0 + a + db then (1 : Int) else 2) * (qRows[a]!)[db]! * zget Z (0 + a) * zget Z (0 + a + db)) =
        ∑ a ∈ Finset.range kp1, ∑ db ∈ Finset.range (kp1 - a),
          (if a = a + db then (1 : Int) else 2) * rowDotCol a (a + db) ldCols * zget Z a * zget Z (a + db) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.mem_range.mp ha
      have hrl : qRows[a]!.length = kp1 - a := (hq_val a 0 ha' (by omega)).2
      rw [hrl]
      refine Finset.sum_congr rfl fun db hdb => ?_
      have hdb' := Finset.mem_range.mp hdb
      simp only [Nat.zero_add, (hq_val a db ha' hdb').1]
    rw [hsum1]
    -- Push `∑_{ld ∈ ldCols}` to the outside using `rowDotCol_eq_sum`!
    have hld_sum : ∀ (l : List (Int × List Int)),
        (∀ p ∈ l, p.2.length = kp1) →
        (∑ a ∈ Finset.range kp1, ∑ db ∈ Finset.range (kp1 - a),
          (if a = a + db then (1 : Int) else 2) * rowDotCol a (a + db) l * zget Z a * zget Z (a + db)) =
        evalDenseLDLT Z l := by
      intro l hl
      induction l with
      | nil => simp [rowDotCol, evalDenseLDLT]
      | cons p rest ih =>
          rcases p with ⟨d, col⟩
          have hcol_len : col.length = kp1 := hl (d, col) List.mem_cons_self
          have hrest_len : ∀ q ∈ rest, q.2.length = kp1 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
          have hstep : ∀ a b, rowDotCol a b ((d, col) :: rest) =
              d * (col[a]! * col[b]!) + rowDotCol a b rest := by
            intro a b
            rw [rowDotCol_eq_sum, rowDotCol_eq_sum, List.map_cons, List.sum_cons]
            ring
          simp_rw [hstep]
          have hsplit : (∑ a ∈ Finset.range kp1, ∑ db ∈ Finset.range (kp1 - a),
              (if a = a + db then (1 : Int) else 2) * (d * (col[a]! * col[a + db]!) + rowDotCol a (a + db) rest) * zget Z a * zget Z (a + db)) =
              d * (∑ a ∈ Finset.range kp1, ∑ db ∈ Finset.range (kp1 - a),
                (if a = a + db then (1 : Int) else 2) * (col[a]! * col[a + db]!) * zget Z a * zget Z (a + db)) +
              (∑ a ∈ Finset.range kp1, ∑ db ∈ Finset.range (kp1 - a),
                (if a = a + db then (1 : Int) else 2) * rowDotCol a (a + db) rest * zget Z a * zget Z (a + db)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun db _ => by ring
          rw [hsplit, sum_upper_tri_col_sq Z col hcol_len, ih hrest_len]
          rfl
    exact hld_sum ldCols (fun p hp => (hld p hp).2)
  refine ⟨heq, ?_⟩
  rw [heq]
  exact evalDenseLDLT_nonneg Z ldCols (by
    rw [List.all_eq_true]; intro p hp; exact decide_eq_true (hld p hp).1)

/-! ### 4. Generic `BitTrie` Polynomial Accumulators (`T2`, `T1`, `f`, `Az`, `R`, `eps`) -/

/-- Check well-formedness of `BitTrie` preservation under `upd` (re-exporting helper). -/
lemma evalMonTrie_upd_sos3Sort3 {kp1 : Nat} (Z : Fin kp1 → Int)
    {mon3 : List (Nat × Nat × Nat)} (hmon : checkMon3Exact kp1 mon3 = true)
    {t : BitTrie Int} (hwf : t.WF 10)
    (a b c : Nat) (ha : a < kp1) (hb : b < kp1) (hc : c < kp1) (v : Int) :
    evalMonTrie Z (t.upd 10 (mon3Idx kp1 a b c) (· + v)) 0 mon3 =
      evalMonTrie Z t 0 mon3 + v * (zget Z a * zget Z b * zget Z c) := by
  obtain ⟨_, hlen, hget⟩ := mon3_get_of_checkMon3Exact hmon
  obtain ⟨hlt, heq⟩ := hget a b c ha hb hc
  have h := evalMonTrie_upd_at Z hwf mon3 hlen (mon3Idx kp1 a b c) hlt v
  dsimp only at h
  rw [h, heq, sos3Sort3_mul]

/-- Empty depth-`d` `BitTrie Int` filled with `0`. -/
def zeroTrie : Nat → BitTrie Int
  | 0 => .leaf 0
  | d + 1 => .node (zeroTrie d) (zeroTrie d)

lemma zeroTrie_WF (d : Nat) : (zeroTrie d).WF d := by
  induction d with
  | zero => exact trivial
  | succ d ih => exact ⟨ih, ih⟩

lemma zeroTrie_get (d i : Nat) : (zeroTrie d).get d i = 0 := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
      unfold zeroTrie BitTrie.get
      split <;> exact ih _

lemma evalMonTrie_zeroTrie {kp1 : Nat} (Z : Fin kp1 → Int) (idx : Nat)
    (l : List (Nat × Nat × Nat)) :
    evalMonTrie Z (zeroTrie 10) idx l = 0 := by
  induction l generalizing idx with
  | nil => rfl
  | cons p rest ih =>
      unfold evalMonTrie
      rw [zeroTrie_get, ih]; ring

/-- Evaluate a depth-10 `BitTrie Int` via a sparse `List (Nat × Int)` of `(idx, coeff)` entries. -/
def evalSparse10 {kp1 : Nat} (Z : Fin kp1 → Int) (mon3 : List (Nat × Nat × Nat))
    (t : BitTrie Int) : Int :=
  evalMonTrie Z t 0 mon3

/-- Add a single term `(a, b, c, v)` into a depth-10 `BitTrie Int` if `a, b, c < kp1`. -/
def foldMon3Terms (kp1 : Nat) (t : BitTrie Int) : List (Nat × Nat × Nat × Int) → BitTrie Int
  | [] => t
  | (a, b, c, v) :: rest =>
      foldMon3Terms kp1 (t.upd 10 (mon3Idx kp1 a b c) (· + v)) rest

lemma wf_foldMon3Terms (kp1 : Nat) (l : List (Nat × Nat × Nat × Int)) :
    ∀ {t : BitTrie Int}, t.WF 10 → (foldMon3Terms kp1 t l).WF 10 := by
  induction l with
  | nil => intro t ht; exact ht
  | cons q rest ih =>
      rcases q with ⟨a, b, c, v⟩
      intro t ht
      exact ih (BitTrie.wf_upd ht _ _)

lemma evalMonTrie_foldMon3Terms {kp1 : Nat} (Z : Fin kp1 → Int)
    {mon3 : List (Nat × Nat × Nat)} (hmon : checkMon3Exact kp1 mon3 = true)
    (l : List (Nat × Nat × Nat × Int))
    (hbounds : ∀ q ∈ l, q.1 < kp1 ∧ q.2.1 < kp1 ∧ q.2.2.1 < kp1) :
    ∀ {t : BitTrie Int}, t.WF 10 →
      evalMonTrie Z (foldMon3Terms kp1 t l) 0 mon3 =
        evalMonTrie Z t 0 mon3 +
          (l.map fun (a, b, c, v) => v * (zget Z a * zget Z b * zget Z c)).sum := by
  induction l with
  | nil => intro t _; simp [foldMon3Terms]
  | cons q rest ih =>
      rcases q with ⟨a, b, c, v⟩
      intro t ht
      have hq := hbounds (a, b, c, v) List.mem_cons_self
      have hrest : ∀ r ∈ rest, r.1 < kp1 ∧ r.2.1 < kp1 ∧ r.2.2.1 < kp1 :=
        fun r hr => hbounds r (List.mem_cons_of_mem _ hr)
      rw [foldMon3Terms, ih hrest (BitTrie.wf_upd ht _ _)]
      rw [evalMonTrie_upd_sos3Sort3 Z hmon ht a b c hq.1 hq.2.1 hq.2.2 v]
      simp only [List.map_cons, List.sum_cons]
      ring

/-- Compare two depth-10 `BitTrie Int`s over `0 .. n-1`. -/
def checkTrieEq10 (n : Nat) (t1 t2 : BitTrie Int) : Bool :=
  (List.range n).all fun i => t1.get 10 i == t2.get 10 i

lemma evalMonTrie_congr_of_checkTrieEq10 {kp1 : Nat} (Z : Fin kp1 → Int)
    (mon3 : List (Nat × Nat × Nat)) (t1 t2 : BitTrie Int)
    (h : checkTrieEq10 mon3.length t1 t2 = true) :
    evalMonTrie Z t1 0 mon3 = evalMonTrie Z t2 0 mon3 := by
  unfold checkTrieEq10 at h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have hgen : ∀ (idx : Nat) (l : List (Nat × Nat × Nat)),
      (∀ k, k < l.length → t1.get 10 (idx + k) = t2.get 10 (idx + k)) →
      evalMonTrie Z t1 idx l = evalMonTrie Z t2 idx l := by
    intro idx l
    induction l generalizing idx with
    | nil => intros; rfl
    | cons p rest ih =>
        intro heq
        unfold evalMonTrie
        have h0 := heq 0 (by simp)
        simp only [Nat.add_zero] at h0
        rw [h0, ih (idx + 1) (fun k hk => by
          have := heq (k + 1) (by simp; omega)
          rwa [show idx + (k + 1) = idx + 1 + k by omega] at this)]
  exact hgen 0 mon3 (fun k hk => by simpa using h k hk)

/-- Fold a single edge's `P_sp[e] × qRows[e]` directly into a depth-10 `BitTrie Int`. -/
def addQRowTerms (kp1 : Nat) (pec : Int) (c a : Nat) :
    List Int → Nat → BitTrie Int → BitTrie Int
  | [], _, t => t
  | q :: qs, b, t =>
      let t' :=
        if q == 0 then t
        else
          let coeff := (if a = b then (1 : Int) else 2) * pec * q
          t.upd 10 (mon3Idx kp1 a b c) (· + coeff)
      addQRowTerms kp1 pec c a qs (b + 1) t'

def addQRowsTerms (kp1 : Nat) (pec : Int) (c : Nat) :
    List (List Int) → Nat → BitTrie Int → BitTrie Int
  | [], _, t => t
  | row :: rest, a, t =>
      addQRowsTerms kp1 pec c rest (a + 1) (addQRowTerms kp1 pec c a row a t)

def addEdgeAz (kp1 : Nat) (qRows : List (List Int)) :
    List (Nat × Int) → BitTrie Int → BitTrie Int
  | [], t => t
  | (c, pec) :: rest, t =>
      let t' := if pec == 0 then t else addQRowsTerms kp1 pec c qRows 0 t
      addEdgeAz kp1 qRows rest t'

def buildAzTrie (kp1 : Nat) (edges : List (List (Nat × Int) × List (List Int))) (t0 : BitTrie Int) : BitTrie Int :=
  edges.foldl (fun t (pe, qe) => addEdgeAz kp1 qe pe t) t0

lemma wf_addQRowTerms (kp1 : Nat) (pec : Int) (c a : Nat) (row : List Int) :
    ∀ (b : Nat) {t : BitTrie Int}, t.WF 10 → (addQRowTerms kp1 pec c a row b t).WF 10 := by
  induction row with
  | nil => intro _ t ht; exact ht
  | cons q qs ih =>
      intro b t ht
      unfold addQRowTerms
      apply ih
      split
      · exact ht
      · exact BitTrie.wf_upd ht _ _

lemma wf_addQRowsTerms (kp1 : Nat) (pec : Int) (c : Nat) (qRows : List (List Int)) :
    ∀ (a : Nat) {t : BitTrie Int}, t.WF 10 → (addQRowsTerms kp1 pec c qRows a t).WF 10 := by
  induction qRows with
  | nil => intro _ t ht; exact ht
  | cons row rest ih =>
      intro a t ht
      exact ih (a + 1) (wf_addQRowTerms kp1 pec c a row a ht)

lemma wf_addEdgeAz (kp1 : Nat) (qRows : List (List Int)) (pe : List (Nat × Int)) :
    ∀ {t : BitTrie Int}, t.WF 10 → (addEdgeAz kp1 qRows pe t).WF 10 := by
  induction pe with
  | nil => intro t ht; exact ht
  | cons p rest ih =>
      rcases p with ⟨c, pec⟩
      intro t ht
      unfold addEdgeAz
      apply ih
      split
      · exact ht
      · exact wf_addQRowsTerms kp1 pec c qRows 0 ht

lemma evalMonTrie_addQRowTerms {kp1 : Nat} (Z : Fin kp1 → Int)
    {mon3 : List (Nat × Nat × Nat)} (hmon : checkMon3Exact kp1 mon3 = true)
    (pec : Int) (c a : Nat) (hc : c < kp1) (ha : a < kp1) :
    ∀ (row : List Int) (b : Nat) (_hb : b + row.length ≤ kp1) {t : BitTrie Int}, t.WF 10 →
      evalMonTrie Z (addQRowTerms kp1 pec c a row b t) 0 mon3 =
        evalMonTrie Z t 0 mon3 + pec * zget Z c * evalQRowsUpper.goRow Z a b row := by
  intro row
  induction row with
  | nil => intro b _ t _; simp [addQRowTerms, evalQRowsUpper.goRow]
  | cons q qs ih =>
      intro b hb t ht
      simp only [List.length_cons] at hb
      unfold addQRowTerms evalQRowsUpper.goRow
      by_cases hq : q == 0
      · have hq0 : q = 0 := by simpa using hq
        rw [if_pos hq, hq0]
        rw [ih (b + 1) (by omega) ht]
        ring
      · rw [if_neg hq]
        rw [ih (b + 1) (by omega) (BitTrie.wf_upd ht _ _)]
        rw [evalMonTrie_upd_sos3Sort3 Z hmon ht a b c ha (by omega) hc]
        ring

lemma evalMonTrie_addQRowsTerms {kp1 : Nat} (Z : Fin kp1 → Int)
    {mon3 : List (Nat × Nat × Nat)} (hmon : checkMon3Exact kp1 mon3 = true)
    (pec : Int) (c : Nat) (hc : c < kp1) :
    ∀ (qRows : List (List Int)) (a : Nat)
      (_hrows : a + qRows.length ≤ kp1)
      (_hlens : ∀ da (hd : da < qRows.length), (a + da) + (qRows[da]'hd).length ≤ kp1)
      {t : BitTrie Int}, t.WF 10 →
      evalMonTrie Z (addQRowsTerms kp1 pec c qRows a t) 0 mon3 =
        evalMonTrie Z t 0 mon3 + pec * zget Z c * evalQRowsUpper Z a qRows := by
  intro qRows
  induction qRows with
  | nil => intro _ _ _ t _; simp [addQRowsTerms, evalQRowsUpper]
  | cons row rest ih =>
      intro a hrows hlens t ht
      simp only [List.length_cons] at hrows
      have h0 : a + row.length ≤ kp1 := by
        have h := hlens 0 (by simp)
        simpa [List.getElem_cons_zero] using h
      have hrest : ∀ da (hd : da < rest.length), (a + 1 + da) + (rest[da]'hd).length ≤ kp1 := by
        intro da hd
        have h := hlens (da + 1) (by simp; omega)
        simpa [show a + (da + 1) = a + 1 + da by omega] using h
      rw [addQRowsTerms, evalQRowsUpper]
      rw [ih (a + 1) (by omega) hrest (wf_addQRowTerms kp1 pec c a row a ht)]
      rw [evalMonTrie_addQRowTerms Z hmon pec c a hc (by omega) row a h0 ht]
      ring

lemma evalMonTrie_addEdgeAz {kp1 : Nat} (Z : Fin kp1 → Int)
    {mon3 : List (Nat × Nat × Nat)} (hmon : checkMon3Exact kp1 mon3 = true)
    (qRows : List (List Int))
    (hrows : qRows.length ≤ kp1)
    (hlens : ∀ a (ha : a < qRows.length), a + (qRows[a]'ha).length ≤ kp1) :
    ∀ (pe : List (Nat × Int)) (_hpe : ∀ p ∈ pe, p.1 < kp1) {t : BitTrie Int}, t.WF 10 →
      evalMonTrie Z (addEdgeAz kp1 qRows pe t) 0 mon3 =
        evalMonTrie Z t 0 mon3 + evalSparseDot Z pe * evalQRowsUpper Z 0 qRows := by
  intro pe
  induction pe with
  | nil => intro _ t _; simp [addEdgeAz, evalSparseDot]
  | cons p rest ih =>
      rcases p with ⟨c, pec⟩
      intro hpe t ht
      have hc : c < kp1 := hpe (c, pec) List.mem_cons_self
      have hrest : ∀ q ∈ rest, q.1 < kp1 := fun q hq => hpe q (List.mem_cons_of_mem _ hq)
      unfold addEdgeAz evalSparseDot
      by_cases hp : pec == 0
      · have hp0 : pec = 0 := by simpa using hp
        rw [if_pos hp, hp0, ih hrest ht]
        ring
      · rw [if_neg hp]
        rw [ih hrest (wf_addQRowsTerms kp1 pec c qRows 0 ht)]
        rw [evalMonTrie_addQRowsTerms Z hmon pec c hc qRows 0 (by omega) (by simpa using hlens) ht]
        ring

lemma wf_buildAzTrie (kp1 : Nat) (edges : List (List (Nat × Int) × List (List Int))) :
    ∀ {t : BitTrie Int}, t.WF 10 → (buildAzTrie kp1 edges t).WF 10 := by
  induction edges with
  | nil => intro t ht; exact ht
  | cons e rest ih =>
      rcases e with ⟨pe, qe⟩
      intro t ht
      exact ih (wf_addEdgeAz kp1 qe pe ht)

def evalAzList {kp1 : Nat} (Z : Fin kp1 → Int) :
    List (List (Nat × Int) × List (List Int)) → Int
  | [] => 0
  | (pe, qe) :: rest => evalSparseDot Z pe * evalQRowsUpper Z 0 qe + evalAzList Z rest

lemma evalMonTrie_buildAzTrie {kp1 : Nat} (Z : Fin kp1 → Int)
    {mon3 : List (Nat × Nat × Nat)} (hmon : checkMon3Exact kp1 mon3 = true)
    (edges : List (List (Nat × Int) × List (List Int)))
    (hbounds : ∀ e ∈ edges,
      (∀ p ∈ e.1, p.1 < kp1) ∧ e.2.length ≤ kp1 ∧
      (∀ a (ha : a < e.2.length), a + (e.2[a]'ha).length ≤ kp1)) :
    ∀ {t : BitTrie Int}, t.WF 10 →
      evalMonTrie Z (buildAzTrie kp1 edges t) 0 mon3 =
        evalMonTrie Z t 0 mon3 + evalAzList Z edges := by
  induction edges with
  | nil => intro t _; simp [buildAzTrie, evalAzList]
  | cons e rest ih =>
      rcases e with ⟨pe, qe⟩
      intro t ht
      have he := hbounds (pe, qe) List.mem_cons_self
      have hrest : ∀ r ∈ rest, (∀ p ∈ r.1, p.1 < kp1) ∧ r.2.length ≤ kp1 ∧
          (∀ a (ha : a < r.2.length), a + (r.2[a]'ha).length ≤ kp1) :=
        fun r hr => hbounds r (List.mem_cons_of_mem _ hr)
      rw [buildAzTrie, List.foldl_cons, evalAzList]
      change evalMonTrie Z (buildAzTrie kp1 rest (addEdgeAz kp1 qe pe t)) 0 mon3 = _
      rw [ih hrest (wf_addEdgeAz kp1 qe pe ht)]
      rw [evalMonTrie_addEdgeAz Z hmon qe he.2.1 he.2.2 pe he.1 ht]
      ring

/-- Exact multiplicity of an unordered multiset `(i, j, l)` with `i ≤ j ≤ l`. -/
def mult3 (i j l : Nat) : Int :=
  if i == j && j == l then 1
  else if i == j || j == l then 3
  else 6

/-- Check `T2` vector (length `kp1`, degree 1) for a fixed `(i, j)` pair:
for every `c < kp1`, `t2.get 5 c == ∑_{l ∈ j..d-1} mult3 i j l * wOf i j l * P_l[c]`.
Wait: `kp1 ≤ 17 ≤ 32 = 2^5`. -/
def addScaledRow5 (scale : Int) : List (Nat × Int) → BitTrie Int → BitTrie Int
  | [], t => t
  | (c, v) :: rest, t => addScaledRow5 scale rest (t.upd 5 c (· + scale * v))

def accumT2Row (d : Nat) (wOf : Nat → Nat → Nat → Int) (pRows : List (List (Nat × Int)))
    (i j : Nat) : List (List (Nat × Int)) → Nat → BitTrie Int → BitTrie Int
  | [], _, t => t
  | pl :: rest, l, t =>
      let w := mult3 i j l * wOf i j l
      let t' := if w == 0 then t else addScaledRow5 w pl t
      accumT2Row d wOf pRows i j rest (l + 1) t'

def evalLinTrie {kp1 : Nat} (Z : Fin kp1 → Int) (t : BitTrie Int) : Nat → List Nat → Int
  | _, [] => 0
  | _, c :: cs => t.get 5 c * zget Z c + evalLinTrie Z t 0 cs

def evalLinTrieRange {kp1 : Nat} (Z : Fin kp1 → Int) (t : BitTrie Int) : Nat → Int
  | 0 => 0
  | k + 1 => evalLinTrieRange Z t k + t.get 5 k * zget Z k

private lemma evalLinTrieRange_upd {kp1 : Nat} (Z : Fin kp1 → Int)
    {t : BitTrie Int} (hwf : t.WF 5) (c : Nat) (hc : c < 32) (v : Int) :
    ∀ n, n ≤ 32 →
      evalLinTrieRange Z (t.upd 5 c (· + v)) n =
        evalLinTrieRange Z t n + if c < n then v * zget Z c else 0 := by
  intro n hn
  induction n with
  | zero => simp [evalLinTrieRange]
  | succ k ih =>
      unfold evalLinTrieRange
      rw [ih (by omega), BitTrie.get_upd hwf (· + v) c k hc (by omega)]
      by_cases hck : c = k
      · subst hck; simp; ring
      · by_cases hlt : c < k
        · have : c < k + 1 := by omega
          simp only [if_neg (Ne.symm hck), if_pos hlt, if_pos this]; ring
        · have : ¬ c < k + 1 := by omega
          simp only [if_neg (Ne.symm hck), if_neg hlt, if_neg this]; ring

lemma wf_addScaledRow5 (scale : Int) (row : List (Nat × Int)) :
    ∀ {t : BitTrie Int}, t.WF 5 → (addScaledRow5 scale row t).WF 5 := by
  induction row with
  | nil => intro t ht; exact ht
  | cons p rest ih =>
      rcases p with ⟨c, v⟩
      intro t ht
      exact ih (BitTrie.wf_upd ht _ _)

lemma evalLinTrieRange_addScaledRow5 {kp1 : Nat} (hkp1 : kp1 ≤ 32) (Z : Fin kp1 → Int)
    (scale : Int) (row : List (Nat × Int)) (hrow : ∀ p ∈ row, p.1 < kp1) :
    ∀ {t : BitTrie Int}, t.WF 5 →
      evalLinTrieRange Z (addScaledRow5 scale row t) kp1 =
        evalLinTrieRange Z t kp1 + scale * evalSparseDot Z row := by
  induction row with
  | nil => intro t _; simp [addScaledRow5, evalSparseDot]
  | cons p rest ih =>
      rcases p with ⟨c, v⟩
      intro t ht
      have hc : c < kp1 := hrow (c, v) List.mem_cons_self
      have hrest : ∀ q ∈ rest, q.1 < kp1 := fun q hq => hrow q (List.mem_cons_of_mem _ hq)
      rw [addScaledRow5, evalSparseDot]
      rw [ih hrest (BitTrie.wf_upd ht _ _)]
      rw [evalLinTrieRange_upd Z ht c (by omega) (scale * v) kp1 hkp1, if_pos hc]
      ring

/-- Exact sparse polynomial check using `zeroTrie 5` for `T2[i,j]`:
`checkT2Group kp1 wOf pRows i j plFromJ t2Row` verifies `t2Row` equals the exact
linear form `∑_{l ≥ j} mult3 i j l * wOf i j l * (P_l · Z)`! -/
def checkSparse5Eq (kp1 : Nat) (t1 : BitTrie Int) (row : List (Nat × Int)) : Bool :=
  let t2 := addScaledRow5 1 row (zeroTrie 5)
  (List.range kp1).all fun c => t1.get 5 c == t2.get 5 c

lemma evalLinTrieRange_congr {kp1 : Nat} (Z : Fin kp1 → Int) (t1 t2 : BitTrie Int)
    (h : ∀ c < kp1, t1.get 5 c = t2.get 5 c) :
    evalLinTrieRange Z t1 kp1 = evalLinTrieRange Z t2 kp1 := by
  have hgen : ∀ n, n ≤ kp1 → evalLinTrieRange Z t1 n = evalLinTrieRange Z t2 n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ k ih => unfold evalLinTrieRange; rw [ih (by omega), h k (by omega)]
  exact hgen kp1 le_rfl

lemma evalLinTrieRange_zeroTrie {kp1 : Nat} (Z : Fin kp1 → Int) (n : Nat) :
    evalLinTrieRange Z (zeroTrie 5) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => unfold evalLinTrieRange; rw [ih, zeroTrie_get]; ring

lemma eval_of_checkSparse5Eq {kp1 : Nat} (hkp1 : kp1 ≤ 32) (Z : Fin kp1 → Int)
    (t1 : BitTrie Int) (row : List (Nat × Int)) (hrow : ∀ p ∈ row, p.1 < kp1)
    (h : checkSparse5Eq kp1 t1 row = true) :
    evalLinTrieRange Z t1 kp1 = evalSparseDot Z row := by
  unfold checkSparse5Eq at h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [evalLinTrieRange_congr Z t1 _ h]
  rw [evalLinTrieRange_addScaledRow5 hkp1 Z 1 row hrow (zeroTrie_WF 5)]
  rw [evalLinTrieRange_zeroTrie]
  ring

/-- Evaluate `∑_{l = l0 ..} mult3 i j l * wOf i j l * (P_l · Z)` directly. -/
def evalT2Tail {kp1 : Nat} (Z : Fin kp1 → Int) (wOf : Nat → Nat → Nat → Int) (i j : Nat) :
    Nat → List (List (Nat × Int)) → Int
  | _, [] => 0
  | l, pl :: rest => mult3 i j l * wOf i j l * evalSparseDot Z pl + evalT2Tail Z wOf i j (l + 1) rest

lemma wf_accumT2Row (d : Nat) (wOf : Nat → Nat → Nat → Int) (pRows : List (List (Nat × Int)))
    (i j : Nat) (pls : List (List (Nat × Int))) :
    ∀ (l : Nat) {t : BitTrie Int}, t.WF 5 → (accumT2Row d wOf pRows i j pls l t).WF 5 := by
  induction pls with
  | nil => intro _ t ht; exact ht
  | cons pl rest ih =>
      intro l t ht
      unfold accumT2Row
      apply ih
      split
      · exact ht
      · exact wf_addScaledRow5 _ pl ht

lemma evalLinTrieRange_accumT2Row {kp1 : Nat} (hkp1 : kp1 ≤ 32) (Z : Fin kp1 → Int)
    (d : Nat) (wOf : Nat → Nat → Nat → Int) (pRows : List (List (Nat × Int))) (i j : Nat) :
    ∀ (pls : List (List (Nat × Int))) (_hpls : ∀ pl ∈ pls, ∀ p ∈ pl, p.1 < kp1)
      (l : Nat) {t : BitTrie Int}, t.WF 5 →
      evalLinTrieRange Z (accumT2Row d wOf pRows i j pls l t) kp1 =
        evalLinTrieRange Z t kp1 + evalT2Tail Z wOf i j l pls := by
  intro pls
  induction pls with
  | nil => intro _ _ t _; simp [accumT2Row, evalT2Tail]
  | cons pl rest ih =>
      intro hpls l t ht
      have hpl := hpls pl List.mem_cons_self
      have hrest : ∀ r ∈ rest, ∀ p ∈ r, p.1 < kp1 :=
        fun r hr => hpls r (List.mem_cons_of_mem _ hr)
      unfold accumT2Row evalT2Tail
      dsimp only
      by_cases hw : mult3 i j l * wOf i j l == 0
      · have hw0 : mult3 i j l * wOf i j l = 0 := by simpa using hw
        rw [if_pos hw, hw0, ih hrest (l + 1) ht]
        ring
      · rw [if_neg hw]
        rw [ih hrest (l + 1) (wf_addScaledRow5 _ pl ht)]
        rw [evalLinTrieRange_addScaledRow5 hkp1 Z _ pl hpl ht]
        ring

/-- Clean `f_int` accumulation for a single outer index `i`:
given `T2_i : List (Nat × List (Nat × Int))` (pairs `(j, t2Row_ij)`) and `pRows`,
we directly verify `T1_i` (`List (Nat × Nat × Int)`, entries `(b, c, val)`) using a depth-9 `BitTrie`
indexed by `b * kp1 + c`, and then verify `f_trie = ∑_i (P_i · Z) * T1_i(Z)`! -/
def addProdToTrie9 (kp1 : Nat) (pj : List (Nat × Int)) :
    List (Nat × Int) → BitTrie Int → BitTrie Int
  | [], t => t
  | (c, vc) :: rest, t =>
      let t' := pj.foldl (fun acc (b, vb) => acc.upd 9 (b * kp1 + c) (· + vc * vb)) t
      addProdToTrie9 kp1 pj rest t'

def evalQuadTrie {kp1 : Nat} (Z : Fin kp1 → Int) (t : BitTrie Int) : Int :=
  ∑ b ∈ Finset.range kp1, ∑ c ∈ Finset.range kp1,
    t.get 9 (b * kp1 + c) * zget Z b * zget Z c

private lemma evalQuadTrie_upd {kp1 : Nat} (hkp1 : kp1 * kp1 ≤ 512) (Z : Fin kp1 → Int)
    {t : BitTrie Int} (hwf : t.WF 9) (b0 c0 : Nat) (hb0 : b0 < kp1) (hc0 : c0 < kp1) (v : Int) :
    evalQuadTrie Z (t.upd 9 (b0 * kp1 + c0) (· + v)) =
      evalQuadTrie Z t + v * zget Z b0 * zget Z c0 := by
  unfold evalQuadTrie
  have hkey_lt : b0 * kp1 + c0 < 512 := by
    have : b0 * kp1 + c0 < kp1 * kp1 := by nlinarith
    omega
  have hkey_inj : ∀ b c, b < kp1 → c < kp1 →
      (b0 * kp1 + c0 = b * kp1 + c ↔ b = b0 ∧ c = c0) := by
    intro b c hb hc
    constructor
    · intro h
      have hb_eq : b = b0 := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      subst hb_eq
      exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hsplit : (∑ b ∈ Finset.range kp1, ∑ c ∈ Finset.range kp1,
        (t.upd 9 (b0 * kp1 + c0) (· + v)).get 9 (b * kp1 + c) * zget Z b * zget Z c) =
      ∑ b ∈ Finset.range kp1, ∑ c ∈ Finset.range kp1,
        (t.get 9 (b * kp1 + c) * zget Z b * zget Z c +
          if b = b0 ∧ c = c0 then v * zget Z b * zget Z c else 0) := by
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => ?_
    have hb' := Finset.mem_range.mp hb
    have hc' := Finset.mem_range.mp hc
    have hlt' : b * kp1 + c < 512 := by nlinarith
    rw [BitTrie.get_upd hwf (· + v) _ _ hkey_lt hlt']
    by_cases hbc : b = b0 ∧ c = c0
    · rcases hbc with ⟨rfl, rfl⟩; simp; ring
    · have hne : b0 * kp1 + c0 ≠ b * kp1 + c := mt (hkey_inj b c hb' hc').mp hbc
      simp only [if_neg (Ne.symm hne), if_neg hbc]; ring
  rw [hsplit]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single b0]
  · rw [Finset.sum_eq_single c0]
    · simp
    · intro c _ hc; simp [hc]
    · intro h; exact (h (Finset.mem_range.mpr hc0)).elim
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_range.mpr hb0)).elim

private lemma wf_foldUpd9 (kp1 c : Nat) (vc : Int) (pj : List (Nat × Int)) :
    ∀ {t : BitTrie Int}, t.WF 9 →
      (pj.foldl (fun acc (b, vb) => acc.upd 9 (b * kp1 + c) (· + vc * vb)) t).WF 9 := by
  induction pj with
  | nil => intro t ht; exact ht
  | cons p rest ih =>
      rcases p with ⟨b, vb⟩
      intro t ht
      exact ih (BitTrie.wf_upd ht _ _)

private lemma evalQuadTrie_foldUpd9 {kp1 : Nat} (hkp1 : kp1 * kp1 ≤ 512) (Z : Fin kp1 → Int)
    (c : Nat) (hc : c < kp1) (vc : Int) (pj : List (Nat × Int)) (hpj : ∀ p ∈ pj, p.1 < kp1) :
    ∀ {t : BitTrie Int}, t.WF 9 →
      evalQuadTrie Z (pj.foldl (fun acc (b, vb) => acc.upd 9 (b * kp1 + c) (· + vc * vb)) t) =
        evalQuadTrie Z t + vc * zget Z c * evalSparseDot Z pj := by
  induction pj with
  | nil => intro t _; simp [evalSparseDot]
  | cons p rest ih =>
      rcases p with ⟨b, vb⟩
      intro t ht
      have hb : b < kp1 := hpj (b, vb) List.mem_cons_self
      have hrest : ∀ q ∈ rest, q.1 < kp1 := fun q hq => hpj q (List.mem_cons_of_mem _ hq)
      rw [List.foldl_cons, evalSparseDot]
      rw [ih hrest (BitTrie.wf_upd ht _ _)]
      rw [evalQuadTrie_upd hkp1 Z ht b c hb hc (vc * vb)]
      ring

lemma wf_addProdToTrie9 (kp1 : Nat) (pj t2row : List (Nat × Int)) :
    ∀ {t : BitTrie Int}, t.WF 9 → (addProdToTrie9 kp1 pj t2row t).WF 9 := by
  induction t2row with
  | nil => intro t ht; exact ht
  | cons p rest ih =>
      rcases p with ⟨c, vc⟩
      intro t ht
      exact ih (wf_foldUpd9 kp1 c vc pj ht)

lemma evalQuadTrie_addProdToTrie9 {kp1 : Nat} (hkp1 : kp1 * kp1 ≤ 512) (Z : Fin kp1 → Int)
    (pj : List (Nat × Int)) (hpj : ∀ p ∈ pj, p.1 < kp1) :
    ∀ (t2row : List (Nat × Int)) (_ht2 : ∀ p ∈ t2row, p.1 < kp1) {t : BitTrie Int}, t.WF 9 →
      evalQuadTrie Z (addProdToTrie9 kp1 pj t2row t) =
        evalQuadTrie Z t + evalSparseDot Z pj * evalSparseDot Z t2row := by
  intro t2row
  induction t2row with
  | nil => intro _ t _; simp [addProdToTrie9, evalSparseDot]
  | cons p rest ih =>
      rcases p with ⟨c, vc⟩
      intro ht2 t ht
      have hc : c < kp1 := ht2 (c, vc) List.mem_cons_self
      have hrest : ∀ q ∈ rest, q.1 < kp1 := fun q hq => ht2 q (List.mem_cons_of_mem _ hq)
      rw [addProdToTrie9, evalSparseDot]
      rw [ih hrest (wf_foldUpd9 kp1 c vc pj ht)]
      rw [evalQuadTrie_foldUpd9 hkp1 Z c hc vc pj hpj ht]
      ring

/-- Accumulate `∑_k (P_i[k] · Z) * T1_i(Z)` into a depth-10 `BitTrie Int` using `T1_i : List (Nat × Nat × Int)`. -/
def addT1ToTrie10 (kp1 : Nat) (pi : List (Nat × Int)) :
    List (Nat × Nat × Int) → BitTrie Int → BitTrie Int
  | [], t => t
  | (b, c, vbc) :: rest, t =>
      let t' := pi.foldl (fun acc (a, va) =>
        acc.upd 10 (mon3Idx kp1 a b c) (· + vbc * va)) t
      addT1ToTrie10 kp1 pi rest t'

def evalT1List {kp1 : Nat} (Z : Fin kp1 → Int) : List (Nat × Nat × Int) → Int
  | [] => 0
  | (b, c, vbc) :: rest => vbc * zget Z b * zget Z c + evalT1List Z rest

def buildT1Trie9 (kp1 : Nat) (t1 : List (Nat × Nat × Int)) : BitTrie Int :=
  t1.foldl (fun acc (b, c, vbc) => acc.upd 9 (b * kp1 + c) (· + vbc)) (zeroTrie 9)

lemma wf_buildT1Trie9 (kp1 : Nat) (t1 : List (Nat × Nat × Int)) :
    ∀ {t : BitTrie Int}, t.WF 9 →
      (t1.foldl (fun acc (b, c, vbc) => acc.upd 9 (b * kp1 + c) (· + vbc)) t).WF 9 := by
  induction t1 with
  | nil => intro t ht; exact ht
  | cons p rest ih =>
      rcases p with ⟨b, c, vbc⟩
      intro t ht
      exact ih (BitTrie.wf_upd ht _ _)

lemma evalQuadTrie_zeroTrie {kp1 : Nat} (Z : Fin kp1 → Int) :
    evalQuadTrie Z (zeroTrie 9) = 0 := by
  unfold evalQuadTrie
  simp [zeroTrie_get]

lemma evalQuadTrie_buildT1Trie9 {kp1 : Nat} (hkp1 : kp1 * kp1 ≤ 512) (Z : Fin kp1 → Int)
    (t1 : List (Nat × Nat × Int)) (ht1 : ∀ p ∈ t1, p.1 < kp1 ∧ p.2.1 < kp1) :
    evalQuadTrie Z (buildT1Trie9 kp1 t1) = evalT1List Z t1 := by
  have hgen : ∀ (l : List (Nat × Nat × Int)) (_hl : ∀ p ∈ l, p.1 < kp1 ∧ p.2.1 < kp1)
      {t : BitTrie Int}, t.WF 9 →
      evalQuadTrie Z (l.foldl (fun acc (b, c, vbc) => acc.upd 9 (b * kp1 + c) (· + vbc)) t) =
        evalQuadTrie Z t + evalT1List Z l := by
    intro l
    induction l with
    | nil => intro _ t _; simp [evalT1List]
    | cons p rest ih =>
        rcases p with ⟨b, c, vbc⟩
        intro hl t ht
        have hp := hl (b, c, vbc) List.mem_cons_self
        have hrest : ∀ q ∈ rest, q.1 < kp1 ∧ q.2.1 < kp1 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
        rw [List.foldl_cons, evalT1List]
        rw [ih hrest (BitTrie.wf_upd ht _ _)]
        rw [evalQuadTrie_upd hkp1 Z ht b c hp.1 hp.2 vbc]
        ring
  rw [buildT1Trie9, hgen t1 ht1 (zeroTrie_WF 9), evalQuadTrie_zeroTrie, zero_add]

def checkTrieEq9 (kp1 : Nat) (t1 t2 : BitTrie Int) : Bool :=
  (List.range (kp1 * kp1)).all fun idx => t1.get 9 idx == t2.get 9 idx

lemma evalQuadTrie_congr {kp1 : Nat} (Z : Fin kp1 → Int) (t1 t2 : BitTrie Int)
    (h : checkTrieEq9 kp1 t1 t2 = true) :
    evalQuadTrie Z t1 = evalQuadTrie Z t2 := by
  unfold checkTrieEq9 at h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  unfold evalQuadTrie
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => ?_
  have hb' := Finset.mem_range.mp hb
  have hc' := Finset.mem_range.mp hc
  rw [h (b * kp1 + c) (by nlinarith)]

private lemma wf_foldT1Pi (kp1 b c : Nat) (vbc : Int) (pi : List (Nat × Int)) :
    ∀ {t : BitTrie Int}, t.WF 10 →
      (pi.foldl (fun acc (a, va) => acc.upd 10 (mon3Idx kp1 a b c) (· + vbc * va)) t).WF 10 := by
  induction pi with
  | nil => intro t ht; exact ht
  | cons p rest ih =>
      rcases p with ⟨a, va⟩
      intro t ht
      exact ih (BitTrie.wf_upd ht _ _)

private lemma evalMonTrie_foldT1Pi {kp1 : Nat} (Z : Fin kp1 → Int)
    {mon3 : List (Nat × Nat × Nat)} (hmon : checkMon3Exact kp1 mon3 = true)
    (b c : Nat) (hb : b < kp1) (hc : c < kp1) (vbc : Int)
    (pi : List (Nat × Int)) (hpi : ∀ p ∈ pi, p.1 < kp1) :
    ∀ {t : BitTrie Int}, t.WF 10 →
      evalMonTrie Z (pi.foldl (fun acc (a, va) => acc.upd 10 (mon3Idx kp1 a b c) (· + vbc * va)) t) 0 mon3 =
        evalMonTrie Z t 0 mon3 + vbc * zget Z b * zget Z c * evalSparseDot Z pi := by
  induction pi with
  | nil => intro t _; simp [evalSparseDot]
  | cons p rest ih =>
      rcases p with ⟨a, va⟩
      intro t ht
      have ha : a < kp1 := hpi (a, va) List.mem_cons_self
      have hrest : ∀ q ∈ rest, q.1 < kp1 := fun q hq => hpi q (List.mem_cons_of_mem _ hq)
      rw [List.foldl_cons, evalSparseDot]
      rw [ih hrest (BitTrie.wf_upd ht _ _)]
      rw [evalMonTrie_upd_sos3Sort3 Z hmon ht a b c ha hb hc (vbc * va)]
      ring

lemma wf_addT1ToTrie10 (kp1 : Nat) (pi : List (Nat × Int)) (t1 : List (Nat × Nat × Int)) :
    ∀ {t : BitTrie Int}, t.WF 10 → (addT1ToTrie10 kp1 pi t1 t).WF 10 := by
  induction t1 with
  | nil => intro t ht; exact ht
  | cons p rest ih =>
      rcases p with ⟨b, c, vbc⟩
      intro t ht
      exact ih (wf_foldT1Pi kp1 b c vbc pi ht)

lemma evalMonTrie_addT1ToTrie10 {kp1 : Nat} (Z : Fin kp1 → Int)
    {mon3 : List (Nat × Nat × Nat)} (hmon : checkMon3Exact kp1 mon3 = true)
    (pi : List (Nat × Int)) (hpi : ∀ p ∈ pi, p.1 < kp1) :
    ∀ (t1 : List (Nat × Nat × Int)) (_ht1 : ∀ p ∈ t1, p.1 < kp1 ∧ p.2.1 < kp1)
      {t : BitTrie Int}, t.WF 10 →
      evalMonTrie Z (addT1ToTrie10 kp1 pi t1 t) 0 mon3 =
        evalMonTrie Z t 0 mon3 + evalSparseDot Z pi * evalT1List Z t1 := by
  intro t1
  induction t1 with
  | nil => intro _ t _; simp [addT1ToTrie10, evalT1List]
  | cons p rest ih =>
      rcases p with ⟨b, c, vbc⟩
      intro ht1 t ht
      have hp := ht1 (b, c, vbc) List.mem_cons_self
      have hrest : ∀ q ∈ rest, q.1 < kp1 ∧ q.2.1 < kp1 := fun q hq => ht1 q (List.mem_cons_of_mem _ hq)
      rw [addT1ToTrie10, evalT1List]
      rw [ih hrest (wf_foldT1Pi kp1 b c vbc pi ht)]
      rw [evalMonTrie_foldT1Pi Z hmon b c hp.1 hp.2 vbc pi hpi ht]
      ring

/-! ### 5. Exact Box-Residual Bound `R(Z) ≤ rhs * t^3` -/

/-- Compute `mu0_all + eps_all` over `mon3` from `R_trie = c_Az * D_m^2 * Az_trie + c_f * f_trie`:
- index `0`: `r0 * D_m^3`
- index `idx ≥ 1` with `(a, b, c)`: `|r| * B[a] * B[b] * B[c]` -/
def residualBoundFromTries (cAzDm2 cf Dm3 : Int) (B : List Nat)
    (azTrie fTrie : BitTrie Int) (idx : Nat) : List (Nat × Nat × Nat) → Int
  | [] => 0
  | (a, b, c) :: rest =>
      let r := cAzDm2 * azTrie.get 10 idx + cf * fTrie.get 10 idx
      let term :=
        if idx == 0 then r * Dm3
        else r.natAbs * (B[a]! * B[b]! * B[c]! : Nat)
      term + residualBoundFromTries cAzDm2 cf Dm3 B azTrie fTrie (idx + 1) rest

lemma residual_le_bound {kp1 : Nat} (hkp1 : 0 < kp1) (Z : Fin kp1 → Int) (t : Nat)
    (Dm : Nat) (hZ0 : Z ⟨0, hkp1⟩ = (Dm : Int) * (t : Int))
    (B : List Nat) (_hBlen : B.length = kp1)
    (hZbox : ∀ c : Fin kp1, (Z c).natAbs ≤ B[c.val]! * t)
    (cAzDm2 cf : Int) (azTrie fTrie : BitTrie Int)
    (mon3 : List (Nat × Nat × Nat)) (hhead : ∀ h : 0 < mon3.length, mon3[0]'h = (0, 0, 0))
    (hmon_lt : ∀ p ∈ mon3, p.1 < kp1 ∧ p.2.1 < kp1 ∧ p.2.2 < kp1) :
    cAzDm2 * evalMonTrie Z azTrie 0 mon3 + cf * evalMonTrie Z fTrie 0 mon3 ≤
      residualBoundFromTries cAzDm2 cf ((Dm : Int) ^ 3) B azTrie fTrie 0 mon3 * ((t : Int) ^ 3) := by
  have htail : ∀ (idx : Nat) (l : List (Nat × Nat × Nat)),
      1 ≤ idx → (∀ p ∈ l, p.1 < kp1 ∧ p.2.1 < kp1 ∧ p.2.2 < kp1) →
      cAzDm2 * evalMonTrie Z azTrie idx l + cf * evalMonTrie Z fTrie idx l ≤
        residualBoundFromTries cAzDm2 cf ((Dm : Int) ^ 3) B azTrie fTrie idx l * ((t : Int) ^ 3) := by
    intro idx l
    induction l generalizing idx with
    | nil => intros; simp [evalMonTrie, residualBoundFromTries]
    | cons p rest ih =>
        rcases p with ⟨a, b, c⟩
        intro hidx hl
        have hp := hl (a, b, c) List.mem_cons_self
        have hrest : ∀ q ∈ rest, q.1 < kp1 ∧ q.2.1 < kp1 ∧ q.2.2 < kp1 :=
          fun q hq => hl q (List.mem_cons_of_mem _ hq)
        unfold evalMonTrie residualBoundFromTries
        dsimp only
        rw [if_neg (by simp; omega)]
        have hr_bound : (cAzDm2 * azTrie.get 10 idx + cf * fTrie.get 10 idx) *
            (zget Z a * zget Z b * zget Z c) ≤
            ((cAzDm2 * azTrie.get 10 idx + cf * fTrie.get 10 idx).natAbs *
              (B[a]! * B[b]! * B[c]! : Nat) : Int) * ((t : Int) ^ 3) := by
          set r := cAzDm2 * azTrie.get 10 idx + cf * fTrie.get 10 idx
          have hza : (zget Z a).natAbs ≤ B[a]! * t := by
            simp only [zget, dif_pos hp.1]; exact hZbox ⟨a, hp.1⟩
          have hzb : (zget Z b).natAbs ≤ B[b]! * t := by
            simp only [zget, dif_pos hp.2.1]; exact hZbox ⟨b, hp.2.1⟩
          have hzc : (zget Z c).natAbs ≤ B[c]! * t := by
            simp only [zget, dif_pos hp.2.2]; exact hZbox ⟨c, hp.2.2⟩
          have hnat : (r * (zget Z a * zget Z b * zget Z c)).natAbs ≤
              r.natAbs * (B[a]! * B[b]! * B[c]!) * (t ^ 3) := by
            rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
            have := Nat.mul_le_mul (Nat.mul_le_mul hza hzb) hzc
            calc r.natAbs * ((zget Z a).natAbs * (zget Z b).natAbs * (zget Z c).natAbs)
                ≤ r.natAbs * ((B[a]! * t) * (B[b]! * t) * (B[c]! * t)) :=
                  Nat.mul_le_mul_left _ this
              _ = r.natAbs * (B[a]! * B[b]! * B[c]!) * (t ^ 3) := by ring
          calc r * (zget Z a * zget Z b * zget Z c)
              ≤ ((r * (zget Z a * zget Z b * zget Z c)).natAbs : Int) := Int.le_natAbs
            _ ≤ ((r.natAbs * (B[a]! * B[b]! * B[c]!) * (t ^ 3) : Nat) : Int) :=
                Int.ofNat_le.mpr hnat
            _ = (r.natAbs * (B[a]! * B[b]! * B[c]! : Nat) : Int) * ((t : Int) ^ 3) := by
                push_cast; ring
        have hih := ih (idx + 1) (by omega) hrest
        linarith
  cases mon3 with
  | nil => simp [evalMonTrie, residualBoundFromTries]
  | cons p rest =>
      have hp0 : p = (0, 0, 0) := hhead (by simp)
      subst hp0
      have hrest : ∀ q ∈ rest, q.1 < kp1 ∧ q.2.1 < kp1 ∧ q.2.2 < kp1 :=
        fun q hq => hmon_lt q (List.mem_cons_of_mem _ hq)
      unfold evalMonTrie residualBoundFromTries
      simp only [beq_self_eq_true, ↓reduceIte]
      have hz0' : zget Z 0 = (Dm : Int) * (t : Int) := by
        simp [zget, hkp1, hZ0]
      have h0_eq : (cAzDm2 * azTrie.get 10 0 + cf * fTrie.get 10 0) * (zget Z 0 * zget Z 0 * zget Z 0) =
          (cAzDm2 * azTrie.get 10 0 + cf * fTrie.get 10 0) * ((Dm : Int) ^ 3) * ((t : Int) ^ 3) := by
        rw [hz0']; ring
      have hih := htail 1 rest le_rfl hrest
      linarith

/-- Check the exact algebraic identity of symmetric triple sums:
`∑ i j l < d, w(sos3Sort3 i j l) * x i * x j * x l = ∑_{i ≤ j ≤ l < d} mult3 i j l * w(i, j, l) * x i * x j * x l`. -/
lemma sum_triple_symm_eq {d : Nat} (w : Nat → Nat → Nat → Int)
    (hsym : ∀ i j l, w i j l = w (sos3Sort3 i j l).1 (sos3Sort3 i j l).2.1 (sos3Sort3 i j l).2.2)
    (x : Nat → Int) :
    (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d, ∑ l ∈ Finset.range d,
      w i j l * (x i * x j * x l)) =
    ∑ i ∈ Finset.range d, ∑ dj ∈ Finset.range (d - i), ∑ dl ∈ Finset.range (d - (i + dj)),
      mult3 i (i + dj) (i + dj + dl) * w i (i + dj) (i + dj + dl) *
        (x i * x (i + dj) * x (i + dj + dl)) := by
  let S := Finset.range d ×ˢ (Finset.range d ×ˢ Finset.range d)
  let term : Nat × Nat × Nat → Int := fun p => w p.1 p.2.1 p.2.2 * (x p.1 * x p.2.1 * x p.2.2)
  have hlhs : (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d, ∑ l ∈ Finset.range d,
      w i j l * (x i * x j * x l)) = ∑ p ∈ S, term p := by
    simp only [S, term, Finset.sum_product]
  let U := S.filter (fun p => p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2)
  have hrhs : (∑ i ∈ Finset.range d, ∑ dj ∈ Finset.range (d - i), ∑ dl ∈ Finset.range (d - (i + dj)),
      mult3 i (i + dj) (i + dj + dl) * w i (i + dj) (i + dj + dl) *
        (x i * x (i + dj) * x (i + dj + dl))) =
      ∑ q ∈ U, mult3 q.1 q.2.1 q.2.2 * term q := by
    have hbij : ∑ i ∈ Finset.range d, ∑ dj ∈ Finset.range (d - i), ∑ dl ∈ Finset.range (d - (i + dj)),
        mult3 i (i + dj) (i + dj + dl) * w i (i + dj) (i + dj + dl) *
          (x i * x (i + dj) * x (i + dj + dl)) =
        ∑ q ∈ U, mult3 q.1 q.2.1 q.2.2 * term q := by
      have hU_eq : ∑ q ∈ U, mult3 q.1 q.2.1 q.2.2 * term q =
          ∑ i ∈ Finset.range d, ∑ j ∈ Finset.Ico i d, ∑ l ∈ Finset.Ico j d,
            mult3 i j l * term (i, j, l) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        rw [Finset.sum_product]
        have hstep1 : ∀ j ∈ Finset.range d,
            (∑ l ∈ Finset.range d, if i ≤ j ∧ j ≤ l then mult3 i j l * term (i, j, l) else 0) =
            if i ≤ j then ∑ l ∈ Finset.Ico j d, mult3 i j l * term (i, j, l) else 0 := by
          intro j hj
          by_cases hij : i ≤ j
          · rw [if_pos hij]
            simp only [hij, true_and, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          · simp [hij]
        rw [Finset.sum_congr rfl hstep1, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hU_eq]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      refine Finset.sum_bij (fun dj _ => i + dj) ?_ ?_ ?_ ?_
      · intro dj hdj; simp only [Finset.mem_range, Finset.mem_Ico] at hdj ⊢; omega
      · intro d1 _ d2 _ h; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; exact ⟨j - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro dj hdj
        refine Finset.sum_bij (fun dl _ => i + dj + dl) ?_ ?_ ?_ ?_
        · intro dl hdl; simp only [Finset.mem_range, Finset.mem_Ico] at hdl ⊢; omega
        · intro d1 _ d2 _ h; omega
        · intro l hl; simp only [Finset.mem_Ico] at hl; exact ⟨l - (i + dj), Finset.mem_range.mpr (by omega), by omega⟩
        · intro dl _; dsimp only [term]; ring
    exact hbij
  rw [hlhs, hrhs]
  have hfib : ∑ p ∈ S, term p =
      ∑ q ∈ U, ∑ p ∈ S.filter (fun p => sos3Sort3 p.1 p.2.1 p.2.2 = q), term p := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, U, S, Finset.mem_product, Finset.mem_range]
      constructor
      · intro hp
        have hs := sos3Sort3_lt hp.1 hp.2.1 hp.2.2
        exact ⟨sos3Sort3 p.1 p.2.1 p.2.2, ⟨⟨by omega, by omega, by omega⟩, hs.1, hs.2.1⟩, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro q1 _ q2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact hne (hp1.2.symm.trans hp2.2)
  rw [hfib]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [U, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
  rcases q with ⟨a, b, c⟩
  rcases hq with ⟨⟨ha, hb, hc⟩, hab, hbc⟩
  have hconst : ∀ p ∈ S.filter (fun p => sos3Sort3 p.1 p.2.1 p.2.2 = (a, b, c)),
      term p = term (a, b, c) := by
    intro p hp
    have hsp : sos3Sort3 p.1 p.2.1 p.2.2 = (a, b, c) := (Finset.mem_filter.mp hp).2
    dsimp only [term]
    rw [hsym p.1 p.2.1 p.2.2, hsp]
    have hmul : x p.1 * x p.2.1 * x p.2.2 = x a * x b * x c := by
      have h1 : x (sos3Sort3 p.1 p.2.1 p.2.2).1 * x (sos3Sort3 p.1 p.2.1 p.2.2).2.1 * x (sos3Sort3 p.1 p.2.1 p.2.2).2.2 =
          x p.1 * x p.2.1 * x p.2.2 := by
        unfold sos3Sort3
        by_cases c1 : p.1 ≤ p.2.1 <;> by_cases c2 : p.2.1 ≤ p.2.2 <;> by_cases c3 : p.1 ≤ p.2.2 <;>
          simp only [c1, c2, c3, ↓reduceIte] <;> ring
      rw [← h1, hsp]
    rw [hmul]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- Count permutations of `(a, b, c)` in `S`
  have hperm_set : S.filter (fun p => sos3Sort3 p.1 p.2.1 p.2.2 = (a, b, c)) =
      ({(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} : Finset (Nat × Nat × Nat)) := by
    ext ⟨i, j, l⟩
    simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, hsp⟩
      unfold sos3Sort3 at hsp
      by_cases c1 : i ≤ j <;> by_cases c2 : j ≤ l <;> by_cases c3 : i ≤ l <;>
        simp [c1, c2, c3] at hsp <;> rcases hsp with ⟨rfl, rfl, rfl⟩ <;> simp
    · have hperm_eq : ∀ u v w : Nat, (u = a ∧ v = c ∧ w = b ∨ u = b ∧ v = a ∧ w = c ∨
          u = b ∧ v = c ∧ w = a ∨ u = c ∧ v = a ∧ w = b ∨ u = c ∧ v = b ∧ w = a) →
          sos3Sort3 u v w = (a, b, c) := by
        have hs_eq : ∀ u v w : Nat, u ≤ v → v ≤ w →
            sos3Sort3 u v w = (u, v, w) ∧ sos3Sort3 u w v = (u, v, w) ∧
            sos3Sort3 v u w = (u, v, w) ∧ sos3Sort3 v w u = (u, v, w) ∧
            sos3Sort3 w u v = (u, v, w) ∧ sos3Sort3 w v u = (u, v, w) := by
          intro x y z hxy hyz
          have hsort_def : ∀ p q r : Nat, sos3Sort3 p q r =
              if p ≤ q then
                if q ≤ r then (p, q, r) else if p ≤ r then (p, r, q) else (r, p, q)
              else
                if p ≤ r then (q, p, r) else if q ≤ r then (q, r, p) else (r, q, p) := by
            intro p q r; unfold sos3Sort3; by_cases hpq : p ≤ q <;> simp [hpq]
          rw [hsort_def, hsort_def, hsort_def, hsort_def, hsort_def, hsort_def]
          have hxz : x ≤ z := le_trans hxy hyz
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [hxy, hyz]
          · simp only [hxz, ↓reduceIte, hxy]
            by_cases hzy : z ≤ y
            · simp [le_antisymm hzy hyz]
            · simp [hzy]
          · by_cases hyx : y ≤ x
            · simp [hxz, le_antisymm hyx hxy]
            · simp only [hyx, ↓reduceIte, hxz]
              by_cases hzy : z ≤ y
              · simp [le_antisymm hzy hyz]
              · simp [show ¬ z < y by omega]
          · by_cases hzx : z ≤ x
            · have e1 : x = z := le_antisymm hxz hzx
              have e2 : x = y := le_antisymm hxy (e1 ▸ hyz)
              subst e1; subst e2; simp
            · simp only [hyz, ↓reduceIte, hzx]
              by_cases hyx : y ≤ x
              · simp [le_antisymm hyx hxy]
              · simp [hyx]
          · by_cases hzx : z ≤ x
            · have e1 : x = z := le_antisymm hxz hzx
              have e2 : x = y := le_antisymm hxy (e1 ▸ hyz)
              subst e1; subst e2; simp
            · simp only [hzx, ↓reduceIte, hxy]
              by_cases hzy : z ≤ y
              · simp [le_antisymm hzy hyz]
              · simp [hzy]
          · by_cases hzy : z ≤ y
            · have e2 : y = z := le_antisymm hyz hzy
              subst e2
              by_cases hyx : y ≤ x
              · have e1 : x = y := le_antisymm hxy hyx
                subst e1; simp
              · simp [hyx]
            · by_cases hyx : y ≤ x
              · have e1 : x = y := le_antisymm hxy hyx
                subst e1; simp [hzy]
              · simp [hzy, hyx, if_neg (show ¬ z ≤ x by omega)]
        intro u v w h
        have hall := hs_eq a b c hab hbc
        rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact hall.2.1
        · exact hall.2.2.1
        · exact hall.2.2.2.1
        · exact hall.2.2.2.2.1
        · exact hall.2.2.2.2.2
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨⟨ha, hb, hc⟩, by unfold sos3Sort3; dsimp only at hab hbc; simp [hab, hbc]⟩
      · exact ⟨⟨ha, hc, hb⟩, hperm_eq _ _ _ (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      · exact ⟨⟨hb, ha, hc⟩, hperm_eq _ _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
      · exact ⟨⟨hb, hc, ha⟩, hperm_eq _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
      · exact ⟨⟨hc, ha, hb⟩, hperm_eq _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
      · exact ⟨⟨hc, hb, ha⟩, hperm_eq _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩
  rw [hperm_set]
  unfold mult3
  by_cases h1 : a = b <;> by_cases h2 : b = c
  · subst h1; subst h2; simp
  · subst h1
    have hcard : ({(a, a, c), (a, c, a), (c, a, a)} : Finset (Nat × Nat × Nat)).card = 3 := by
      simp [h2, Ne.symm h2]
    have hset : ({(a, a, c), (a, c, a), (a, a, c), (a, c, a), (c, a, a), (c, a, a)} : Finset (Nat × Nat × Nat)) =
        {(a, a, c), (a, c, a), (c, a, a)} := by ext p; simp
    rw [hset, hcard]; simp [h2]
  · subst h2
    have hcard : ({(a, b, b), (b, a, b), (b, b, a)} : Finset (Nat × Nat × Nat)).card = 3 := by
      simp [h1, Ne.symm h1]
    have hset : ({(a, b, b), (a, b, b), (b, a, b), (b, b, a), (b, a, b), (b, b, a)} : Finset (Nat × Nat × Nat)) =
        {(a, b, b), (b, a, b), (b, b, a)} := by ext p; simp
    rw [hset, hcard]; simp [h1]
  · have h3 : a ≠ c := by dsimp at hab hbc; omega
    have hcard : ({(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} : Finset (Nat × Nat × Nat)).card = 6 := by
      simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
    rw [hcard]; simp [h1, h2]

end Erdos811
