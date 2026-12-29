import Erdos811.PolygonWave6b

/-!
# Wave 8: Formal Generic-Degree Stratification & Odd `K_{5,b}` Disproof for ALL `b ≥ 43`

Pure-kernel Lean 4.33.1 formalization lowering the odd `K_{5,b}` disproof threshold
from `b ≥ 47` (`PolygonWave6b`) / `b ≥ 59` (`PolygonCC`) to **`b ≥ 43`**,
with **zero SNF classification**, **zero Stirling approximation**, **zero external citations**:

1. **Section 1 — Formal Generic-Degree Stratification (`checkVecUniv`, zero SNF)**
   - `oddPart`, `card_mul_int_eq_le_oddPart`: for odd `M` and `c : ℤ`, `c ≠ 0`,
     `|{z ∈ ZMod M : c * z = rhs}| ≤ oddPart c.natAbs`.
   - `formalBadEqs s`: exact list of `L_tight(s) = 3 * C(s + 1, 3)` scaled formal equations
     `2 * y = Σ c_i * x_i` (`Σ c_i = 2`) for any `y ∈ badSidonExt M S`.
   - `sidon_evalVec_ne_zero_of_isForbZeroVec`: for odd `M` and any Sidon tuple `x : Fin s → ZMod M`,
     no power-of-2 multiple of `[1, -1]`, `[1, 1, -2]`, or `[1, 1, -1, -1]` vanishes on `x`.
   - `card_maxSidon_low_diff_le`: exact universal upper bound splitting every stratum
     `(a, s) ∈ {(4, 2), (4, 3), (5, 3), (5, 4)}` into generic degree counts `d_gen * C(M, s)`
     plus accidental collision count `ceilDiv (M ^ (s - 1) * sum_g_univ) s!`.
2. **Section 2 — Parameterized-`λ` CC-Occupancy & Odd `K_{5,b}` (`b = 43..57`)**
   - Uniform `steps = 120`, `D = 10^6`, `expHalfUpperQ` rounded to `1/100000`,
     per-`λ` `d`-monotonicity checked directly by `decide +kernel`.
   - Exact `choose3mNum`/`choose3mDen` certificates for `b ∈ {43, 45, 47, 49, 51, 53, 55, 57}`
     (including full Kneser bad subgroup cases `(4,5,1,4)`, `(5,5,1,4)`, and `(5,7,1,6)` at `b = 49`).
3. **Headline Theorems**
   - `not_hasBalancedRainbowProperty_K5_43` .. `not_hasBalancedRainbowProperty_K5_57`,
   - `not_hasBalancedRainbowProperty_K5b_odd_ge_43` (bridged with `PolygonCC.not_hasBalancedRainbowProperty_K5b_odd_ge_59`),
   - `fc_not_hasBalancedRainbowProperty_K5b_odd_ge_43` (`FormalConjectures` bridge).

Pure kernel: 0 `sorry`, 0 `native_decide`, 0 `admit`, 0 `maxHeartbeats`, standard axioms only.
-/

namespace Erdos811.PolygonWave8

open Finset SimpleGraph
open scoped BigOperators
open Erdos811 Erdos811.K5bAllIntegers Erdos811.DegeneracyTransition Erdos811.TheoryOf811
open Erdos811.PolygonCC Erdos811.PolygonWave6b

/-! ### Section 1: Formal Generic-Degree Stratification (Zero SNF, Zero Citations) -/

/-- Ceiling division in `ℕ` (`b > 0`). -/
def ceilDivW8 (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Structurally recursive fuel-bounded odd-part helper (kernel-reducible!). -/
def oddPartAux : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then oddPartAux fuel (n / 2) else n

/-- Odd part of a natural number (`oddPart 0 = 0`, kernel-reducible!). -/
def oddPart (n : ℕ) : ℕ := if n = 0 then 0 else oddPartAux n n

private lemma oddPartAux_eq_of_ge : ∀ (f1 f2 n : ℕ), 0 < n → n ≤ f1 → n ≤ f2 →
    oddPartAux f1 n = oddPartAux f2 n
  | 0, _, n, hn, h1, _ => by omega
  | _, 0, n, hn, _, h2 => by omega
  | f1 + 1, f2 + 1, n, hn, h1, h2 => by
    simp only [oddPartAux]
    split_ifs with he
    · exact oddPartAux_eq_of_ge f1 f2 (n / 2) (by omega) (by omega) (by omega)
    · rfl

lemma gcd_le_oddPart_of_odd {M c : ℕ} (hM : Odd M) (hc : 0 < c) :
    Nat.gcd c M ≤ oddPart c := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    unfold oddPart; rw [if_neg (by omega)]
    cases c with
    | zero => omega
    | succ n =>
      simp only [oddPartAux]
      by_cases he : (n + 1) % 2 = 0
      · rw [if_pos he]
        have hcop : Nat.Coprime 2 M := by
          rcases hM with ⟨k, rfl⟩
          exact (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
        have hgcd_eq : Nat.gcd (n + 1) M = Nat.gcd ((n + 1) / 2) M := by
          have heq : n + 1 = 2 * ((n + 1) / 2) := by omega
          conv_lhs => rw [heq]
          exact Nat.Coprime.gcd_mul_left_cancel ((n + 1) / 2) hcop
        rw [hgcd_eq, oddPartAux_eq_of_ge n ((n + 1) / 2) ((n + 1) / 2) (by omega) (by omega) (le_refl _)]
        have hstep := ih ((n + 1) / 2) (Nat.div_lt_self (Nat.succ_pos n) (by decide)) (by omega)
        simpa [oddPart, show (n + 1) / 2 ≠ 0 by omega] using hstep
      · rw [if_neg he]
        exact Nat.gcd_le_left M (Nat.succ_pos n)

private lemma list_getD_eq {α : Type*} (L : List α) (d : α) {i : ℕ} (hi : i < L.length) :
    L.getD i d = L[i] := by
  rw [List.getD, List.getElem?_eq_getElem hi]; rfl

private lemma card_diffSet_le_mul_w8 {M : ℕ} [NeZero M] (A : Finset (ZMod M)) :
    (diffSet M A).card ≤ A.card * (A.card - 1) := by
  unfold diffSet
  refine Finset.card_image_le.trans ?_
  have heq : (A ×ˢ A).filter (fun p => p.1 ≠ p.2) = A.offDiag := by
    ext ⟨a, b⟩; simp [Finset.mem_offDiag, and_assoc]
  rw [heq, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]

lemma two_pow_mul_cancel_odd {M k : ℕ} (hM : Odd M) {x : ZMod M}
    (h : ((2 ^ k : ℕ) : ZMod M) * x = 0) : x = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    have hinv : (2 : ZMod M) * invTwoZ M = 1 := by
      rcases hM with ⟨m, rfl⟩
      unfold invTwoZ
      have hd : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [hd]
      have : (2 : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1)) =
          ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) + 1 := by push_cast; ring
      rw [this, ZMod.natCast_self, zero_add]
    have hstep : (2 : ZMod M) * (((2 ^ k : ℕ) : ZMod M) * x) = 0 := by
      rw [← mul_assoc]
      have : (2 : ZMod M) * ((2 ^ k : ℕ) : ZMod M) = ((2 ^ (k + 1) : ℕ) : ZMod M) := by
        push_cast; ring
      rw [this]; exact h
    calc ((2 ^ k : ℕ) : ZMod M) * x
        = 1 * (((2 ^ k : ℕ) : ZMod M) * x) := (one_mul _).symm
      _ = ((2 : ZMod M) * invTwoZ M) * (((2 ^ k : ℕ) : ZMod M) * x) := by rw [hinv]
      _ = invTwoZ M * ((2 : ZMod M) * (((2 ^ k : ℕ) : ZMod M) * x)) := by ring
      _ = invTwoZ M * 0 := by rw [hstep]
      _ = 0 := mul_zero _

/-- For odd `M` and nonzero integer `c`, `c * z = rhs` has at most `oddPart c.natAbs` solutions in `ZMod M`. -/
lemma card_mul_int_eq_le_oddPart {M : ℕ} [NeZero M] (hM : Odd M) {c : ℤ} (hc : c ≠ 0) (rhs : ZMod M) :
    (Finset.univ.filter (fun z : ZMod M => (c : ZMod M) * z = rhs)).card ≤ oddPart c.natAbs := by
  let S := Finset.univ.filter (fun z : ZMod M => (c : ZMod M) * z = rhs)
  by_cases hne : S.Nonempty
  · rcases hne with ⟨z0, hz0⟩
    have hc0 : (c : ZMod M) * z0 = rhs := (mem_filter.mp hz0).2
    let Z0 := Finset.univ.filter (fun w : ZMod M => (c : ZMod M) * w = 0)
    have hbij : S.card = Z0.card :=
      Finset.card_bij (fun z _ => z - z0)
        (fun z hz => mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hz).2; linear_combination this - hc0⟩)
        (fun _ _ _ _ h => by linear_combination h)
        (fun w hw => ⟨w + z0, mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hw).2; linear_combination this + hc0⟩, by ring⟩)
    rw [hbij]
    have hpos_c : 0 < c.natAbs := Int.natAbs_pos.mpr hc
    have hZ0_eq : ∀ w : ZMod M, (c : ZMod M) * w = 0 → ((c.natAbs : ℕ) : ZMod M) * w = 0 := by
      intro w hw
      rcases Int.natAbs_eq c with h | h
      · rw [h] at hw; simpa using hw
      · have hw' : ((c.natAbs : ℕ) : ZMod M) * w = -((c : ℤ) : ZMod M) * w := by
          have : (c.natAbs : ℤ) = -c := by omega
          rw [← Int.cast_natCast, this]; push_cast; ring
        rw [hw', neg_mul, hw, neg_zero]
    set g := Nat.gcd c.natAbs M
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left M hpos_c
    have hM_pos : 0 < M := NeZero.pos M
    have hq_dvd : g ∣ M := Nat.gcd_dvd_right _ _
    let q := M / g
    have hMq : g * q = M := Nat.mul_div_cancel' hq_dvd
    have hsub : Z0 ⊆ (Finset.range g).image (fun t : ℕ => ((q * t : ℕ) : ZMod M)) := by
      intro w hw
      have h0 := hZ0_eq w (mem_filter.mp hw).2
      have hmod : (c.natAbs * w.val) % M = 0 := by
        have hz : ((c.natAbs * w.val : ℕ) : ZMod M) = 0 := by
          push_cast; simpa [ZMod.natCast_zmod_val] using h0
        have hv := congrArg ZMod.val hz
        rwa [ZMod.val_natCast, ZMod.val_zero] at hv
      have hdvd : M ∣ c.natAbs * w.val := Nat.dvd_of_mod_eq_zero hmod
      have hc_eq : g * (c.natAbs / g) = c.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hcop : Nat.Coprime (c.natAbs / g) q := by
        have h := Nat.coprime_div_gcd_div_gcd hg_pos (m := c.natAbs) (n := M)
        exact h
      have hq_dvd_prod : q ∣ (c.natAbs / g) * w.val := by
        have : g * q ∣ g * ((c.natAbs / g) * w.val) := by
          rw [hMq, ← mul_assoc, hc_eq]; exact hdvd
        exact (Nat.mul_dvd_mul_iff_left hg_pos).mp this
      have hq_dvd_w : q ∣ w.val := hcop.symm.dvd_of_dvd_mul_left hq_dvd_prod
      rcases hq_dvd_w with ⟨t, ht⟩
      have ht_lt : t < g := by
        have hlt := w.val_lt
        have hq_pos : 0 < q := by nlinarith
        nlinarith
      refine mem_image.mpr ⟨t, mem_range.mpr ht_lt, ?_⟩
      rw [← ht, ZMod.natCast_zmod_val]
    calc Z0.card
        ≤ ((Finset.range g).image (fun t : ℕ => ((q * t : ℕ) : ZMod M))).card := Finset.card_le_card hsub
      _ ≤ (Finset.range g).card := Finset.card_image_le
      _ = g := Finset.card_range g
      _ ≤ oddPart c.natAbs := gcd_le_oddPart_of_odd hM hpos_c
  · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change S.card ≤ _
    rw [hemp]; simp

/-- Coefficient evaluation `∑_{i : Fin s} v[i] * x_i` over `ZMod M`. -/
def evalVec {M s : ℕ} (v : List ℤ) (x : Fin s → ZMod M) : ZMod M :=
  ∑ i : Fin s, (v.getD i.val 0 : ZMod M) * x i

/-- Pointwise vector subtraction/addition/canonicalization on `List ℤ`. -/
def vecSub (u v : List ℤ) : List ℤ := List.zipWith (· - ·) u v
def vecAdd (u v : List ℤ) : List ℤ := List.zipWith (· + ·) u v
def vecNeg (u : List ℤ) : List ℤ := u.map (- ·)
def vecAllZero (u : List ℤ) : Bool := u.all (· == 0)

def vecCanon (u : List ℤ) : List ℤ :=
  match u.find? (· != 0) with
  | none => u
  | some c => if c > 0 then u else vecNeg u

lemma evalVec_sub {M s : ℕ} {u v : List ℤ} (hu : u.length = s) (hv : v.length = s)
    (x : Fin s → ZMod M) :
    evalVec (vecSub u v) x = evalVec u x - evalVec v x := by
  unfold evalVec vecSub
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi_u : i.val < u.length := hu ▸ i.isLt
  have hi_v : i.val < v.length := hv ▸ i.isLt
  have hlen : i.val < (List.zipWith (· - ·) u v).length := by simp [hu, hv, i.isLt]
  simp only [list_getD_eq _ _ hlen, list_getD_eq _ _ hi_u, list_getD_eq _ _ hi_v,
    List.getElem_zipWith]
  push_cast; ring

lemma evalVec_add {M s : ℕ} {u v : List ℤ} (hu : u.length = s) (hv : v.length = s)
    (x : Fin s → ZMod M) :
    evalVec (vecAdd u v) x = evalVec u x + evalVec v x := by
  unfold evalVec vecAdd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi_u : i.val < u.length := hu ▸ i.isLt
  have hi_v : i.val < v.length := hv ▸ i.isLt
  have hlen : i.val < (List.zipWith (· + ·) u v).length := by simp [hu, hv, i.isLt]
  simp only [list_getD_eq _ _ hlen, list_getD_eq _ _ hi_u, list_getD_eq _ _ hi_v,
    List.getElem_zipWith]
  push_cast; ring

lemma evalVec_neg {M s : ℕ} {u : List ℤ} (hu : u.length = s) (x : Fin s → ZMod M) :
    evalVec (vecNeg u) x = -evalVec u x := by
  unfold evalVec vecNeg
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi_u : i.val < u.length := hu ▸ i.isLt
  have hlen : i.val < (u.map (- ·)).length := by simp [hi_u]
  simp only [list_getD_eq _ _ hlen, list_getD_eq _ _ hi_u, List.getElem_map]
  push_cast; ring

lemma evalVec_canon_eq_or_neg {M s : ℕ} {u : List ℤ} (hu : u.length = s) (x : Fin s → ZMod M) :
    evalVec (vecCanon u) x = evalVec u x ∨ evalVec (vecCanon u) x = -evalVec u x := by
  unfold vecCanon
  cases u.find? (· != 0) with
  | none => left; rfl
  | some c =>
    by_cases hc : c > 0
    · left; simp [hc]
    · right; simp [hc, evalVec_neg hu]

/-- Formal `L_tight(s)` scaled equations `2 * y = Σ c_i * x_i` (`y ∈ badSidonExt M S`). -/
def basisVec (s i : ℕ) (c : ℤ) : List ℤ :=
  (List.range s).map fun j => if j = i then c else 0

def formalEqVerts (s : ℕ) : List (List ℤ) :=
  let e1 := (List.range s).flatMap fun i =>
    ((List.range s).filter (fun p => i < p)).map fun p =>
      (List.range s).map fun j => if j = i ∨ j = p then (1 : ℤ) else 0
  let e2 := (List.range s).flatMap fun i =>
    ((List.range s).filter (fun q => q ≠ i)).map fun q =>
      (List.range s).map fun j => if j = i then (4 : ℤ) else if j = q then -2 else 0
  let e3 := (List.range s).flatMap fun i =>
    ((List.range s).filter (fun p => i < p)).flatMap fun p =>
      ((List.range s).filter (fun q => q ≠ i ∧ q ≠ p)).map fun q =>
        (List.range s).map fun j => if j = i ∨ j = p then (2 : ℤ) else if j = q then -2 else 0
  e1 ++ e2 ++ e3

def baseVerts (s : ℕ) : List (List ℤ) :=
  (List.range s).map fun i => basisVec s i 2

def baseDiffs (s : ℕ) : List (List ℤ) :=
  (List.range s).flatMap fun i =>
    ((List.range s).filter (fun j => i < j)).map fun j =>
      vecCanon (vecSub (basisVec s i 2) (basisVec s j 2))

private lemma evalVec_basisVec {M s : ℕ} {i : ℕ} (hi : i < s) (c : ℤ) (x : Fin s → ZMod M) :
    evalVec (basisVec s i c) x = (c : ZMod M) * x ⟨i, hi⟩ := by
  unfold evalVec basisVec
  have hterm : ∀ j : Fin s, ((List.map (fun k => if k = i then c else 0) (List.range s)).getD j.val 0 : ZMod M) * x j =
      if j = ⟨i, hi⟩ then (c : ZMod M) * x ⟨i, hi⟩ else 0 := by
    intro j
    have hlen : j.val < ((List.range s).map (fun k => if k = i then c else 0)).length := by simp [j.isLt]
    rw [list_getD_eq _ _ hlen, List.getElem_map, List.getElem_range]
    by_cases hji : j.val = i
    · have : j = ⟨i, hi⟩ := Fin.ext hji; subst this; simp
    · have : j ≠ ⟨i, hi⟩ := fun e => hji (congrArg Fin.val e); simp [hji, this]
  simp_rw [hterm]
  simp

private lemma mem_formalEqVerts_of_e1 {s i p : ℕ} (hi : i < s) (hp : p < s) (hip : i < p) :
    (List.range s).map (fun j => if j = i ∨ j = p then (1 : ℤ) else 0) ∈ formalEqVerts s := by
  unfold formalEqVerts
  apply List.mem_append_left; apply List.mem_append_left
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.mem_map]
  exact ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr hp, by simp [hip]⟩, rfl⟩

private lemma mem_formalEqVerts_of_e2 {s i q : ℕ} (hi : i < s) (hq : q < s) (hqi : q ≠ i) :
    (List.range s).map (fun j => if j = i then (4 : ℤ) else if j = q then -2 else 0) ∈ formalEqVerts s := by
  unfold formalEqVerts
  apply List.mem_append_left; apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.mem_map]
  exact ⟨q, List.mem_filter.mpr ⟨List.mem_range.mpr hq, by simp [hqi]⟩, rfl⟩

private lemma mem_formalEqVerts_of_e3 {s i p q : ℕ} (hi : i < s) (hp : p < s) (hq : q < s)
    (hip : i < p) (hqi : q ≠ i) (hqp : q ≠ p) :
    (List.range s).map (fun j => if j = i ∨ j = p then (2 : ℤ) else if j = q then -2 else 0) ∈ formalEqVerts s := by
  unfold formalEqVerts
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr hp, by simp [hip]⟩, ?_⟩
  rw [List.mem_map]
  exact ⟨q, List.mem_filter.mpr ⟨List.mem_range.mpr hq, by simp [hqi, hqp]⟩, rfl⟩

/-- Every element `y ∈ badSidonExt M (univ.image x)` satisfies `2 * y = evalVec v x` for some `v ∈ formalEqVerts s`. -/
lemma mem_badSidonExt_exists_formalEq {M s : ℕ} [NeZero M] (hM : Odd M)
    (x : Fin s → ZMod M) (_hx_inj : Function.Injective x)
    (hx_sid : IsSidon M (Finset.univ.image x))
    {y : ZMod M} (hy : y ∈ badSidonExt M (Finset.univ.image x)) :
    ∃ v ∈ formalEqVerts s, (2 : ZMod M) * y = evalVec v x := by
  classical
  let S := Finset.univ.image x
  unfold badSidonExt at hy
  rcases mem_filter.mp hy with ⟨hy_sd, hnot⟩
  have hynS : y ∉ S := (mem_sdiff.mp hy_sd).2
  have h2_cancel : ∀ u v : ZMod M, (2 : ZMod M) * u = (2 : ZMod M) * v → u = v := fun u v h =>
    sub_eq_zero.mp (two_pow_mul_cancel_odd hM (k := 1) (by push_cast; linear_combination h))
  have he1 : ∀ (i p : Fin s), i ≠ p → (2 : ZMod M) * y = x i + x p →
      ∃ v ∈ formalEqVerts s, (2 : ZMod M) * y = evalVec v x := by
    intro i p hip h2y
    wlog hlt : i.val < p.val generalizing i p
    · exact this p i hip.symm (by linear_combination h2y) (by
        have : i.val ≠ p.val := fun e => hip (Fin.ext e); omega)
    refine ⟨(List.range s).map (fun j => if j = i.val ∨ j = p.val then (1 : ℤ) else 0),
      mem_formalEqVerts_of_e1 i.isLt p.isLt hlt, ?_⟩
    rw [h2y]; unfold evalVec
    have hterm : ∀ j : Fin s,
        (((List.range s).map (fun k => if k = i.val ∨ k = p.val then (1 : ℤ) else 0)).getD j.val 0 : ZMod M) * x j =
        (if j = i then x i else 0) + (if j = p then x p else 0) := by
      intro j
      have hlen : j.val < ((List.range s).map (fun k => if k = i.val ∨ k = p.val then (1 : ℤ) else 0)).length := by
        simp [j.isLt]
      rw [list_getD_eq _ _ hlen, List.getElem_map, List.getElem_range]
      by_cases hji : j = i
      · subst hji; simp [hip]
      · by_cases hjp : j = p
        · subst hjp; simp [hip.symm]
        · have hv1 : j.val ≠ i.val := fun e => hji (Fin.ext e)
          have hv2 : j.val ≠ p.val := fun e => hjp (Fin.ext e)
          simp [hv1, hv2, hji, hjp]
    simp_rw [hterm, Finset.sum_add_distrib]; simp
  have he23 : ∀ (i p q : Fin s), p ≠ q → y = x i + x p - x q →
      ∃ v ∈ formalEqVerts s, (2 : ZMod M) * y = evalVec v x := by
    intro i p q hpq hy_eq
    by_cases hiq : i = q
    · exfalso; apply hynS; rw [hy_eq, hiq]; exact mem_image.mpr ⟨p, mem_univ _, by ring⟩
    · by_cases hip : i = p
      · subst hip
        refine ⟨(List.range s).map (fun j => if j = i.val then (4 : ℤ) else if j = q.val then -2 else 0),
          mem_formalEqVerts_of_e2 i.isLt q.isLt (fun e => hiq (Fin.ext e.symm)), ?_⟩
        rw [hy_eq]; unfold evalVec
        have hterm : ∀ j : Fin s,
            (((List.range s).map (fun k => if k = i.val then (4 : ℤ) else if k = q.val then -2 else 0)).getD j.val 0 : ZMod M) * x j =
            (if j = i then (4 : ZMod M) * x i else 0) + (if j = q then (-2 : ZMod M) * x q else 0) := by
          intro j
          have hlen : j.val < ((List.range s).map (fun k => if k = i.val then (4 : ℤ) else if k = q.val then -2 else 0)).length := by
            simp [j.isLt]
          rw [list_getD_eq _ _ hlen, List.getElem_map, List.getElem_range]
          by_cases hji : j = i
          · subst hji; simp [hiq]
          · by_cases hjq : j = q
            · subst hjq; have hv : j.val ≠ i.val := fun e => hiq (Fin.ext e.symm); simp [hv, Ne.symm hiq]
            · have hv1 : j.val ≠ i.val := fun e => hji (Fin.ext e)
              have hv2 : j.val ≠ q.val := fun e => hjq (Fin.ext e)
              simp [hv1, hv2, hji, hjq]
        simp_rw [hterm, Finset.sum_add_distrib]; simp; ring
      · wlog hlt : i.val < p.val generalizing i p
        · exact this p i hiq (by linear_combination hy_eq) hpq (Ne.symm hip) (by
            have : i.val ≠ p.val := fun e => hip (Fin.ext e); omega)
        refine ⟨(List.range s).map (fun j => if j = i.val ∨ j = p.val then (2 : ℤ) else if j = q.val then -2 else 0),
          mem_formalEqVerts_of_e3 i.isLt p.isLt q.isLt hlt (fun e => hiq (Fin.ext e.symm)) (fun e => hpq (Fin.ext e.symm)), ?_⟩
        rw [hy_eq]; unfold evalVec
        have hterm : ∀ j : Fin s,
            (((List.range s).map (fun k => if k = i.val ∨ k = p.val then (2 : ℤ) else if k = q.val then -2 else 0)).getD j.val 0 : ZMod M) * x j =
            (if j = i then (2 : ZMod M) * x i else 0) + (if j = p then (2 : ZMod M) * x p else 0) +
            (if j = q then (-2 : ZMod M) * x q else 0) := by
          intro j
          have hlen : j.val < ((List.range s).map (fun k => if k = i.val ∨ k = p.val then (2 : ℤ) else if k = q.val then -2 else 0)).length := by
            simp [j.isLt]
          rw [list_getD_eq _ _ hlen, List.getElem_map, List.getElem_range]
          by_cases hji : j = i
          · subst hji; simp [hip, hiq]
          · by_cases hjp : j = p
            · subst hjp; simp [Ne.symm hip, hpq]
            · by_cases hjq : j = q
              · subst hjq
                have hv1 : j.val ≠ i.val := fun e => hiq (Fin.ext e.symm)
                have hv2 : j.val ≠ p.val := fun e => hpq (Fin.ext e.symm)
                simp [hv1, hv2, Ne.symm hiq, Ne.symm hpq]
              · have hv1 : j.val ≠ i.val := fun e => hji (Fin.ext e)
                have hv2 : j.val ≠ p.val := fun e => hjp (Fin.ext e)
                have hv3 : j.val ≠ q.val := fun e => hjq (Fin.ext e)
                simp [hv1, hv2, hv3, hji, hjp, hjq]
        simp_rw [hterm, Finset.sum_add_distrib]; simp; ring
  unfold IsSidon at hnot
  simp only [Set.InjOn, not_forall] at hnot
  rcases hnot with ⟨⟨a, b⟩, hab, ⟨c, d⟩, hcd, hdiff, hne_pair⟩
  have hab' := Finset.mem_offDiag.mp hab
  have hcd' := Finset.mem_offDiag.mp hcd
  have ha : a = y ∨ a ∈ S := mem_insert.mp hab'.1
  have hb : b = y ∨ b ∈ S := mem_insert.mp hab'.2.1
  have hc : c = y ∨ c ∈ S := mem_insert.mp hcd'.1
  have hd : d = y ∨ d ∈ S := mem_insert.mp hcd'.2.1
  rcases ha with rfl | haS <;> rcases hb with rfl | hbS <;>
  rcases hc with rfl | hcS <;> rcases hd with rfl | hdS
  · exact absurd rfl hab'.2.2
  · exact absurd rfl hab'.2.2
  · exact absurd rfl hab'.2.2
  · exact absurd rfl hab'.2.2
  · exact absurd rfl hcd'.2.2
  · exfalso; apply hne_pair; exact Prod.ext rfl (by linear_combination -hdiff)
  · rcases mem_image.mp hbS with ⟨i, _, rfl⟩; rcases mem_image.mp hcS with ⟨p, _, rfl⟩
    have hip : i ≠ p := fun e => by subst e; exact hynS (by rw [h2_cancel d (x i) (by linear_combination hdiff)]; exact mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    exact he1 i p hip (by linear_combination hdiff)
  · rcases mem_image.mp hbS with ⟨i, _, rfl⟩; rcases mem_image.mp hcS with ⟨p, _, rfl⟩; rcases mem_image.mp hdS with ⟨q, _, rfl⟩
    exact he23 i p q (fun e => hcd'.2.2 (by rw [e])) (by linear_combination hdiff)
  · exact absurd rfl hcd'.2.2
  · rcases mem_image.mp haS with ⟨i, _, rfl⟩; rcases mem_image.mp hdS with ⟨p, _, rfl⟩
    have hip : i ≠ p := fun e => by subst e; exact hynS (by rw [h2_cancel c (x i) (by linear_combination -hdiff)]; exact mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    exact he1 i p hip (by linear_combination -hdiff)
  · exfalso; apply hne_pair; exact Prod.ext (by linear_combination hdiff) rfl
  · rcases mem_image.mp haS with ⟨i, _, rfl⟩; rcases mem_image.mp hdS with ⟨p, _, rfl⟩; rcases mem_image.mp hcS with ⟨q, _, rfl⟩
    exact he23 i p q (fun e => hcd'.2.2 (by rw [e])) (by linear_combination -hdiff)
  · exact absurd rfl hcd'.2.2
  · rcases mem_image.mp hdS with ⟨i, _, rfl⟩; rcases mem_image.mp haS with ⟨p, _, rfl⟩; rcases mem_image.mp hbS with ⟨q, _, rfl⟩
    exact he23 i p q (fun e => hab'.2.2 (by rw [e])) (by linear_combination -hdiff)
  · rcases mem_image.mp hcS with ⟨i, _, rfl⟩; rcases mem_image.mp hbS with ⟨p, _, rfl⟩; rcases mem_image.mp haS with ⟨q, _, rfl⟩
    exact he23 i p q (fun e => hab'.2.2 (by rw [e])) (by linear_combination hdiff)
  · exfalso; apply hne_pair
    exact hx_sid (Finset.mem_offDiag.mpr ⟨haS, hbS, hab'.2.2⟩) (Finset.mem_offDiag.mpr ⟨hcS, hdS, hcd'.2.2⟩) hdiff

/-- Power-of-2 check sufficient for all `formalEqVerts` difference combinations (`|c| ≤ 8`). -/
def isPow2Small (n : ℕ) : Bool := n == 1 || n == 2 || n == 4 || n == 8

/-- Structurally recursive insertion sort on `List ℕ` (kernel-reducible for `decide +kernel`). -/
def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNatList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortNatList xs)

private lemma insertNat_perm (x : ℕ) : ∀ (L : List ℕ), (insertNat x L).Perm (x :: L)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertNat; split_ifs
    · exact List.Perm.refl _
    · exact ((insertNat_perm x ys).cons y).trans (List.Perm.swap x y ys)

private lemma sortNatList_perm : ∀ (L : List ℕ), (sortNatList L).Perm L
  | [] => List.Perm.refl _
  | x :: xs => (insertNat_perm x (sortNatList xs)).trans ((sortNatList_perm xs).cons x)

/-- Universal forbidden-zero-vector predicate: `w` is a small `2^k` multiple of `[1,-1]`,
`[1,1,-2]`, or `[1,1,-1,-1]` with coordinate sum `0`. -/
def isForbZeroVec (w : List ℤ) : Bool :=
  if w.sum != 0 then false
  else
    let nz := (w.map Int.natAbs).filter (· != 0)
    match sortNatList nz with
    | [a, b] => a == b && isPow2Small a
    | [a, b, c] => a == b && c == 2 * a && isPow2Small a
    | [a, b, c, d] => a == b && b == c && c == d && isPow2Small a
    | _ => false

/-- Minimum odd part over nonzero entries of `w` (`0` if empty). -/
def minOddPartList : List ℕ → ℕ
  | [] => 0
  | x :: rest => rest.foldl (fun acc y => min acc (oddPart y)) (oddPart x)

/-- Universal odd-`M` upper bound on `|{x : Fin s → ZMod M | evalVec w x = 0, x Sidon}| / M^(s-1)`. -/
def checkVecUniv (w : List ℤ) : ℕ :=
  if isForbZeroVec w then 0
  else minOddPartList ((w.map Int.natAbs).filter (· != 0))

private lemma pow2_eq_of_isPow2Small {a : ℕ} (ha : isPow2Small a = true) :
    ∃ k : ℕ, a = 2 ^ k := by
  unfold isPow2Small at ha
  simp only [Bool.or_eq_true, beq_iff_eq] at ha
  rcases ha with ((rfl | rfl) | rfl) | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩

private lemma evalVec_eq_zero_sidon_contra {M s : ℕ} [NeZero M] (hM : Odd M)
    (w : List ℤ) (hw_len : w.length = s)
    (hforb : isForbZeroVec w = true)
    (x : Fin s → ZMod M) (hx_inj : Function.Injective x)
    (hx_sid : IsSidon M (Finset.univ.image x)) :
    evalVec w x ≠ 0 := by
  classical
  intro hev
  let supp : Finset (Fin s) := Finset.univ.filter (fun i => w.getD i.val 0 ≠ 0)
  have hsum_supp : ∑ i ∈ supp, (w.getD i.val 0 : ZMod M) * x i = 0 := by
    rw [← hev]; unfold evalVec
    refine (Finset.sum_filter_of_ne (s := Finset.univ) (f := fun i : Fin s => (w.getD i.val 0 : ZMod M) * x i)
      (p := fun i : Fin s => w.getD i.val 0 ≠ 0) ?_)
    intro i _ hne h0; apply hne; rw [show w.getD i.val 0 = 0 from h0]; simp
  have hsum_int : ∑ i ∈ supp, w.getD i.val 0 = 0 := by
    have htot : w.sum = ∑ i : Fin s, w.getD i.val 0 := by
      have : ∀ (L : List ℤ), L.sum = ∑ i : Fin L.length, L.getD i.val 0 := fun L => by
        rw [Fin.sum_univ_def, List.sum_eq_foldr]
        have heq : (List.finRange L.length).map (fun i => L.getD i.val 0) = L := by
          apply List.ext_getElem
          · simp
          · intro n h1 h2; simp
        conv_lhs => rw [← heq]
        simp [List.sum_eq_foldr]
      have hs := this w
      rw [hw_len] at hs; exact hs
    have h0 : w.sum = 0 := by
      unfold isForbZeroVec at hforb
      by_cases hs : (w.sum != 0) = true
      · simp [hs] at hforb
      · simpa using hs
    have htot0 : ∑ i : Fin s, w.getD i.val 0 = 0 := htot.symm.trans h0
    exact (Finset.sum_filter_of_ne (s := Finset.univ) (f := fun i : Fin s => w.getD i.val 0)
      (p := fun i : Fin s => w.getD i.val 0 ≠ 0) (fun i _ hne => hne)).trans htot0
  have hnz_len : ((w.map Int.natAbs).filter (· != 0)).length = supp.card := by
    have h1 : supp.card = ((List.range s).filter (fun i => w.getD i 0 != 0)).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
      refine Finset.card_bij (fun i _ => i.val)
        (fun i hi => by
          rw [List.mem_toFinset, List.mem_filter]
          exact ⟨List.mem_range.mpr i.isLt, by simpa using (mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => Fin.ext h)
        (fun n hn => by
          rw [List.mem_toFinset, List.mem_filter] at hn
          exact ⟨⟨n, List.mem_range.mp hn.1⟩, mem_filter.mpr ⟨mem_univ _, by simpa using hn.2⟩, rfl⟩)
    rw [h1]
    have hmap : (w.map Int.natAbs).filter (· != 0) =
        ((List.range s).filter (fun i => w.getD i 0 != 0)).map (fun i => (w.getD i 0).natAbs) := by
      have hw_eq : w = (List.range s).map (fun i => w.getD i 0) := by
        apply List.ext_getElem
        · simp [hw_len]
        · intro n h1 h2; simp [List.getD, h1]
      have hgen : ∀ (L : List ℕ), ((L.map (fun i => w.getD i 0)).map Int.natAbs).filter (· != 0) =
          (L.filter (fun i => w.getD i 0 != 0)).map (fun i => (w.getD i 0).natAbs) := by
        intro L; induction L with
        | nil => rfl
        | cons a rest ih =>
          simp only [List.map_cons, List.filter_cons]
          by_cases h : w.getD a 0 = 0
          · have hb1 : ((w.getD a 0).natAbs != 0) = false := by rw [h]; rfl
            have hb2 : (w.getD a 0 != 0) = false := by rw [h]; rfl
            rw [hb1, hb2]; exact ih
          · have hb1 : ((w.getD a 0).natAbs != 0) = true := by rw [bne_iff_ne, ne_eq, Int.natAbs_eq_zero]; exact h
            have hb2 : (w.getD a 0 != 0) = true := by rw [bne_iff_ne]; exact h
            rw [hb1, hb2]; simp only [List.map_cons, ↓reduceIte, ih]
      conv_lhs => rw [hw_eq]
      exact hgen (List.range s)
    rw [hmap, List.length_map]
  have hnz_perm : ∀ p : ℕ, p ∈ (w.map Int.natAbs).filter (· != 0) ↔
      ∃ i ∈ supp, (w.getD i.val 0).natAbs = p := by
    intro p; rw [List.mem_filter, List.mem_map]; constructor
    · rintro ⟨⟨c, hc, rfl⟩, hp⟩
      rcases List.getElem_of_mem hc with ⟨i, hi, rfl⟩
      have his : i < s := hw_len ▸ hi
      refine ⟨⟨i, his⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [list_getD_eq _ _ hi]; intro h0; simp [h0] at hp
      · rw [list_getD_eq _ _ hi]
    · rintro ⟨i, hi, rfl⟩
      have his : i.val < w.length := hw_len ▸ i.isLt
      have hne : w.getD i.val 0 ≠ 0 := (mem_filter.mp hi).2
      refine ⟨⟨w.getD i.val 0, ?_, rfl⟩, ?_⟩
      · rw [list_getD_eq _ _ his]; exact List.getElem_mem his
      · rw [bne_iff_ne, ne_eq, Int.natAbs_eq_zero]; exact hne
  unfold isForbZeroVec at hforb
  by_cases hs : (w.sum != 0) = true
  · simp [hs] at hforb
  rw [if_neg hs] at hforb
  set nz := (w.map Int.natAbs).filter (· != 0)
  have hperm : (sortNatList nz).Perm nz := sortNatList_perm nz
  have hcard_eq : supp.card = (sortNatList nz).length := by rw [← hnz_len, hperm.length_eq]
  have hmem_snz : ∀ i ∈ supp, (w.getD i.val 0).natAbs ∈ sortNatList nz := fun i hi =>
    hperm.mem_iff.mpr ((hnz_perm _).mpr ⟨i, hi, rfl⟩)
  cases hsnz : sortNatList nz with
  | nil => simp [hsnz] at hforb
  | cons a t1 => cases t1 with
    | nil => simp [hsnz] at hforb
    | cons b t2 => cases t2 with
      | nil =>
        change (match sortNatList nz with
          | [a, b] => a == b && isPow2Small a
          | [a, b, c] => a == b && c == 2 * a && isPow2Small a
          | [a, b, c, d] => a == b && b == c && c == d && isPow2Small a
          | _ => false) = true at hforb
        rw [hsnz] at hforb; simp only [Bool.and_eq_true, beq_iff_eq] at hforb
        rcases hforb with ⟨rfl, hp2⟩
        rcases pow2_eq_of_isPow2Small hp2 with ⟨k, hk⟩
        have hsc : supp.card = 2 := by rw [hcard_eq, hsnz]; rfl
        rcases Finset.card_eq_two.mp hsc with ⟨i, j, hij, hsupp⟩
        have hi_abs : (w.getD i.val 0).natAbs = a := by
          have := hmem_snz i (by rw [hsupp]; simp); rw [hsnz] at this; simpa using this
        have hj_abs : (w.getD j.val 0).natAbs = a := by
          have := hmem_snz j (by rw [hsupp]; simp); rw [hsnz] at this; simpa using this
        rw [hsupp, Finset.sum_pair hij] at hsum_int hsum_supp
        have hsign : w.getD i.val 0 = (a : ℤ) ∨ w.getD i.val 0 = -(a : ℤ) := by
          rcases Int.natAbs_eq (w.getD i.val 0) with h | h <;> rw [hi_abs] at h <;> [exact Or.inl h; exact Or.inr h]
        have hmul0 : ((2 ^ k : ℕ) : ZMod M) * (x i - x j) = 0 := by
          rw [← hk]
          rcases hsign with hi' | hi'
          · have hj' : w.getD j.val 0 = -(a : ℤ) := by omega
            rw [hi', hj'] at hsum_supp; push_cast at hsum_supp; linear_combination hsum_supp
          · have hj' : w.getD j.val 0 = (a : ℤ) := by omega
            rw [hi', hj'] at hsum_supp; push_cast at hsum_supp; linear_combination -hsum_supp
        exact hij (hx_inj (sub_eq_zero.mp (two_pow_mul_cancel_odd hM hmul0)))
      | cons c t3 => cases t3 with
        | nil =>
          change (match sortNatList nz with
            | [a, b] => a == b && isPow2Small a
            | [a, b, c] => a == b && c == 2 * a && isPow2Small a
            | [a, b, c, d] => a == b && b == c && c == d && isPow2Small a
            | _ => false) = true at hforb
          rw [hsnz] at hforb; simp only [Bool.and_eq_true, beq_iff_eq] at hforb
          rcases hforb with ⟨⟨rfl, rfl⟩, hp2⟩
          rcases pow2_eq_of_isPow2Small hp2 with ⟨k, hk⟩
          have hsc : supp.card = 3 := by rw [hcard_eq, hsnz]; rfl
          rcases Finset.card_eq_three.mp hsc with ⟨i1, i2, i3, h12, h13, h23, hsupp⟩
          have ha_pos : 0 < a := by rw [hk]; positivity
          have habs : ∀ i ∈ supp, (w.getD i.val 0).natAbs = a ∨ (w.getD i.val 0).natAbs = 2 * a := by
            intro i hi; have := hmem_snz i hi; rw [hsnz] at this; simpa using this
          have hprod_pos : ∀ i ∈ supp, w.getD i.val 0 = (a : ℤ) ∨ w.getD i.val 0 = -(a : ℤ) ∨
              w.getD i.val 0 = (2 * a : ℤ) ∨ w.getD i.val 0 = -(2 * a : ℤ) := by
            intro i hi
            rcases habs i hi with h | h <;> rcases Int.natAbs_eq (w.getD i.val 0) with hs' | hs' <;> rw [h] at hs'
            · exact Or.inl hs'
            · exact Or.inr (Or.inl hs')
            · exact Or.inr (Or.inr (Or.inl (by omega)))
            · exact Or.inr (Or.inr (Or.inr (by omega)))
          have hsid_bad : ∀ p q r : Fin s, p ≠ q → p ≠ r → q ≠ r →
              x p + x q = (2 : ZMod M) * x r → False := by
            intro p q r hpq hpr hqr heq
            have h1 := @hx_sid (x p, x r)
              (mem_offDiag.mpr ⟨mem_image_of_mem x (mem_univ p), mem_image_of_mem x (mem_univ r), fun e => hpr (hx_inj e)⟩)
              (x r, x q)
              (mem_offDiag.mpr ⟨mem_image_of_mem x (mem_univ r), mem_image_of_mem x (mem_univ q), fun e => hqr.symm (hx_inj e)⟩)
              (by dsimp only; linear_combination heq)
            exact hpr (hx_inj (Prod.mk.inj h1).1)
          rw [hsupp] at hsum_int hsum_supp
          rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton] at hsum_int hsum_supp
          have h1 := hprod_pos i1 (by rw [hsupp]; simp)
          have h2 := hprod_pos i2 (by rw [hsupp]; simp)
          have h3 := hprod_pos i3 (by rw [hsupp]; simp)
          rcases h1 with e1 | e1 | e1 | e1 <;> rcases h2 with e2 | e2 | e2 | e2 <;> rcases h3 with e3 | e3 | e3 | e3 <;>
          try omega
          · exact hsid_bad i1 i2 i3 h12 h13 h23 (sub_eq_zero.mp (two_pow_mul_cancel_odd hM (k := k) (by
              rw [← hk]; rw [e1, e2, e3] at hsum_supp; push_cast at hsum_supp; linear_combination hsum_supp)))
          · exact hsid_bad i1 i3 i2 h13 h12 h23.symm (sub_eq_zero.mp (two_pow_mul_cancel_odd hM (k := k) (by
              rw [← hk]; rw [e1, e2, e3] at hsum_supp; push_cast at hsum_supp; linear_combination hsum_supp)))
          · exact hsid_bad i1 i2 i3 h12 h13 h23 (sub_eq_zero.mp (two_pow_mul_cancel_odd hM (k := k) (by
              rw [← hk]; rw [e1, e2, e3] at hsum_supp; push_cast at hsum_supp; linear_combination -hsum_supp)))
          · exact hsid_bad i1 i3 i2 h13 h12 h23.symm (sub_eq_zero.mp (two_pow_mul_cancel_odd hM (k := k) (by
              rw [← hk]; rw [e1, e2, e3] at hsum_supp; push_cast at hsum_supp; linear_combination -hsum_supp)))
          · exact hsid_bad i2 i3 i1 h23 h12.symm h13.symm (sub_eq_zero.mp (two_pow_mul_cancel_odd hM (k := k) (by
              rw [← hk]; rw [e1, e2, e3] at hsum_supp; push_cast at hsum_supp; linear_combination -hsum_supp)))
          · exact hsid_bad i2 i3 i1 h23 h12.symm h13.symm (sub_eq_zero.mp (two_pow_mul_cancel_odd hM (k := k) (by
              rw [← hk]; rw [e1, e2, e3] at hsum_supp; push_cast at hsum_supp; linear_combination hsum_supp)))
        | cons d t4 => cases t4 with
          | nil =>
            change (match sortNatList nz with
              | [a, b] => a == b && isPow2Small a
              | [a, b, c] => a == b && c == 2 * a && isPow2Small a
              | [a, b, c, d] => a == b && b == c && c == d && isPow2Small a
              | _ => false) = true at hforb
            rw [hsnz] at hforb; simp only [Bool.and_eq_true, beq_iff_eq] at hforb
            rcases hforb with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hp2⟩
            rcases pow2_eq_of_isPow2Small hp2 with ⟨k, hk⟩
            have hsc : supp.card = 4 := by rw [hcard_eq, hsnz]; rfl
            rw [Finset.card_eq_succ] at hsc; rcases hsc with ⟨i1, s1, hi1, hsupp1, hs1c⟩
            rcases Finset.card_eq_three.mp hs1c with ⟨i2, i3, i4, h23, h24, h34, hs1⟩
            have h12 : i1 ≠ i2 := fun e => hi1 (by rw [hs1, e]; simp)
            have h13 : i1 ≠ i3 := fun e => hi1 (by rw [hs1, e]; simp)
            have h14 : i1 ≠ i4 := fun e => hi1 (by rw [hs1, e]; simp)
            have hsupp : supp = {i1, i2, i3, i4} := by rw [← hsupp1, hs1]
            have ha_pos : 0 < a := by rw [hk]; positivity
            have hpm : ∀ i ∈ supp, w.getD i.val 0 = (a : ℤ) ∨ w.getD i.val 0 = -(a : ℤ) := by
              intro i hi
              have hm : (w.getD i.val 0).natAbs = a := by have := hmem_snz i hi; rw [hsnz] at this; simpa using this
              rcases Int.natAbs_eq (w.getD i.val 0) with hs' | hs' <;> rw [hm] at hs' <;> [exact Or.inl hs'; exact Or.inr hs']
            have hsid_4 : ∀ p q r u : Fin s, p ≠ r → p ≠ u → q ≠ r → q ≠ u → r ≠ u →
                x p + x q = x r + x u → False := by
              intro p q r u hpr hpu hqr hqu hru heq
              have h1 := @hx_sid (x p, x r)
                (mem_offDiag.mpr ⟨mem_image_of_mem x (mem_univ p), mem_image_of_mem x (mem_univ r), fun e => hpr (hx_inj e)⟩)
                (x u, x q)
                (mem_offDiag.mpr ⟨mem_image_of_mem x (mem_univ u), mem_image_of_mem x (mem_univ q), fun e => hqu.symm (hx_inj e)⟩)
                (by dsimp only; linear_combination heq)
              exact hpu (hx_inj (Prod.mk.inj h1).1)
            rw [hsupp] at hsum_int hsum_supp
            rw [Finset.sum_insert (by simp [h12, h13, h14]), Finset.sum_insert (by simp [h23, h24]),
                Finset.sum_insert (by simp [h34]), Finset.sum_singleton] at hsum_int hsum_supp
            have h1 := hpm i1 (by rw [hsupp]; simp)
            have h2 := hpm i2 (by rw [hsupp]; simp)
            have h3 := hpm i3 (by rw [hsupp]; simp)
            have h4 := hpm i4 (by rw [hsupp]; simp)
            rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;> rcases h3 with e3 | e3 <;> rcases h4 with e4 | e4 <;>
            try omega
            · exact hsid_4 i1 i2 i3 i4 h13 h14 h23 h24 h34 (sub_eq_zero.mp (two_pow_mul_cancel_odd hM (k := k) (by
                rw [← hk]; rw [e1, e2, e3, e4] at hsum_supp; push_cast at hsum_supp; linear_combination hsum_supp)))
            · exact hsid_4 i1 i3 i2 i4 h12 h14 h23.symm h34 h24 (sub_eq_zero.mp (two_pow_mul_cancel_odd hM (k := k) (by
                rw [← hk]; rw [e1, e2, e3, e4] at hsum_supp; push_cast at hsum_supp; linear_combination hsum_supp)))
            · exact hsid_4 i1 i4 i2 i3 h12 h13 h24.symm h34.symm h23 (sub_eq_zero.mp (two_pow_mul_cancel_odd hM (k := k) (by
                rw [← hk]; rw [e1, e2, e3, e4] at hsum_supp; push_cast at hsum_supp; linear_combination hsum_supp)))
            · exact hsid_4 i1 i4 i2 i3 h12 h13 h24.symm h34.symm h23 (sub_eq_zero.mp (two_pow_mul_cancel_odd hM (k := k) (by
                rw [← hk]; rw [e1, e2, e3, e4] at hsum_supp; push_cast at hsum_supp; linear_combination -hsum_supp)))
            · exact hsid_4 i1 i3 i2 i4 h12 h14 h23.symm h34 h24 (sub_eq_zero.mp (two_pow_mul_cancel_odd hM (k := k) (by
                rw [← hk]; rw [e1, e2, e3, e4] at hsum_supp; push_cast at hsum_supp; linear_combination -hsum_supp)))
            · exact hsid_4 i1 i2 i3 i4 h13 h14 h23 h24 h34 (sub_eq_zero.mp (two_pow_mul_cancel_odd hM (k := k) (by
                rw [← hk]; rw [e1, e2, e3, e4] at hsum_supp; push_cast at hsum_supp; linear_combination -hsum_supp)))
          | cons _ _ =>
            change (match sortNatList nz with
              | [a, b] => a == b && isPow2Small a
              | [a, b, c] => a == b && c == 2 * a && isPow2Small a
              | [a, b, c, d] => a == b && b == c && c == d && isPow2Small a
              | _ => false) = true at hforb
            rw [hsnz] at hforb; simp at hforb

private lemma foldl_min_oddPart_mem (rest : List ℕ) (acc : ℕ) :
    rest.foldl (fun a y => min a (oddPart y)) acc = acc ∨
    ∃ y ∈ rest, rest.foldl (fun a y => min a (oddPart y)) acc = oddPart y := by
  induction rest generalizing acc with
  | nil => left; rfl
  | cons z zs ih =>
    simp only [List.foldl_cons]
    rcases ih (min acc (oddPart z)) with h | ⟨y, hy, h⟩
    · rw [h]
      rcases min_cases acc (oddPart z) with ⟨hm, _⟩ | ⟨hm, _⟩
      · left; exact hm
      · right; exact ⟨z, by simp, hm⟩
    · right; exact ⟨y, by simp [hy], h⟩

/-- Every element `x` of `minOddPartList` occurs in the list. -/
private lemma minOddPartList_mem : ∀ (L : List ℕ), L ≠ [] → ∃ x ∈ L, oddPart x = minOddPartList L
  | [], h => absurd rfl h
  | x :: rest, _ => by
    rcases foldl_min_oddPart_mem rest (oddPart x) with h | ⟨y, hy, h⟩
    · exact ⟨x, by simp, h.symm⟩
    · exact ⟨y, by simp [hy], h.symm⟩

open Classical in
/-- For odd `M` and nonzero vector `w`, the number of Sidon injective `s`-tuples with `evalVec w x = 0`
is at most `M ^ (s - 1) * checkVecUniv w`. -/
theorem card_sidon_evalVec_zero_le_nz {M s : ℕ} [NeZero M] (hM : Odd M) (_hs : 1 ≤ s)
    (w : List ℤ) (hw_len : w.length = s) (hw_nz : vecAllZero w = false) :
    (Finset.univ.filter (fun x : Fin s → ZMod M =>
      Function.Injective x ∧ IsSidon M (Finset.univ.image x) ∧ evalVec w x = 0)).card ≤
    M ^ (s - 1) * checkVecUniv w := by
  by_cases hforb : isForbZeroVec w = true
  · have hemp : Finset.univ.filter (fun x : Fin s → ZMod M =>
        Function.Injective x ∧ IsSidon M (Finset.univ.image x) ∧ evalVec w x = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro x _ ⟨hinj, hsid, hev⟩
      exact evalVec_eq_zero_sidon_contra hM w hw_len hforb x hinj hsid hev
    simp [hemp]
  · unfold checkVecUniv; rw [if_neg hforb]
    set nz := (w.map Int.natAbs).filter (· != 0)
    have hnz : nz ≠ [] := by
      intro h0
      have hall : w.all (· == 0) = true := by
        rw [List.all_eq_true]; intro c hc
        by_contra hne
        have : c.natAbs ∈ nz := by
          rw [List.mem_filter, List.mem_map]
          exact ⟨⟨c, hc, rfl⟩, by
            simp only [bne_iff_ne, ne_eq, Int.natAbs_eq_zero]
            intro hcz; apply hne; simp [hcz]⟩
        simp [h0] at this
      unfold vecAllZero at hw_nz; simp [hall] at hw_nz
    rcases minOddPartList_mem nz hnz with ⟨m, hm_mem, hm_eq⟩
    rw [List.mem_filter, List.mem_map] at hm_mem
    rcases hm_mem with ⟨⟨c, hc_mem, rfl⟩, hm_ne⟩
    rcases List.getElem_of_mem hc_mem with ⟨pi, hpi, hpi_eq⟩
    let p : Fin s := ⟨pi, hw_len ▸ hpi⟩
    have hwp_eq : w.getD p.val 0 = c := by rw [list_getD_eq _ _ hpi, hpi_eq]
    have hwp_ne : w.getD p.val 0 ≠ 0 := by rw [hwp_eq]; intro h0; simp [h0] at hm_ne
    rw [← hm_eq, ← hwp_eq]
    let T := Finset.univ.filter (fun x : Fin s → ZMod M => evalVec w x = 0)
    refine (Finset.card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2.2⟩) : _ ≤ T.card).trans ?_
    have hsum_fib : T.card = ∑ y : {i : Fin s // i ≠ p} → ZMod M,
        (T.filter (fun x => (fun i : {i : Fin s // i ≠ p} => x i.val) = y)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨fun hx => ⟨fun i => x i.val, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
      · intro y1 _ y2 _ hne
        exact Finset.disjoint_left.mpr fun _ h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hsum_fib]
    have hfib : ∀ y : {i : Fin s // i ≠ p} → ZMod M,
        (T.filter (fun x => (fun i : {i : Fin s // i ≠ p} => x i.val) = y)).card ≤
        oddPart (w.getD p.val 0).natAbs := by
      intro y
      let rhs' : ZMod M := -∑ i : {i : Fin s // i ≠ p}, (w.getD i.val.val 0 : ZMod M) * y i
      refine le_trans ?_ (card_mul_int_eq_le_oddPart hM hwp_ne rhs')
      refine Finset.card_le_card_of_injOn (fun x => x p) ?_ ?_
      · intro x hx
        rcases mem_filter.mp hx with ⟨hxT, hxy⟩
        have hev : evalVec w x = 0 := (mem_filter.mp hxT).2
        have hsp : evalVec w x = (w.getD p.val 0 : ZMod M) * x p +
            ∑ i : {i : Fin s // i ≠ p}, (w.getD i.val.val 0 : ZMod M) * y i := by
          unfold evalVec; rw [← Finset.add_sum_erase _ _ (mem_univ p)]; congr 1
          refine Finset.sum_bij (fun i hi => ⟨i, (mem_erase.mp hi).1⟩)
            (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun j _ => ⟨j.val, mem_erase.mpr ⟨j.property, mem_univ _⟩, rfl⟩)
            (fun i hi => by have hyi := congrFun hxy ⟨i, (mem_erase.mp hi).1⟩; dsimp only at hyi; rw [hyi])
        exact mem_filter.mpr ⟨mem_univ _, by dsimp only [rhs']; linear_combination hev - hsp⟩
      · intro x1 hx1 x2 hx2 hxp
        have h1 := (mem_filter.mp hx1).2; have h2 := (mem_filter.mp hx2).2
        funext i; by_cases hip : i = p
        · subst hip; exact hxp
        · have := congrFun (h1.trans h2.symm) ⟨i, hip⟩; simpa using this
    calc _ ≤ ∑ _y : {i : Fin s // i ≠ p} → ZMod M, oddPart (w.getD p.val 0).natAbs := Finset.sum_le_sum fun y _ => hfib y
      _ = Fintype.card ({i : Fin s // i ≠ p} → ZMod M) * oddPart (w.getD p.val 0).natAbs := by simp
      _ = M ^ (s - 1) * oddPart (w.getD p.val 0).natAbs := by
            congr 1; rw [Fintype.card_fun, ZMod.card]; congr 1
            have hcard_sub : Fintype.card {i : Fin s // i ≠ p} = (Finset.univ.erase p).card :=
              Fintype.card_of_subtype (Finset.univ.erase p) fun i => by simp
            rw [hcard_sub, Finset.card_erase_of_mem (mem_univ p), Finset.card_univ, Fintype.card_fin]

/-- Exact finite-list certificate for one formal equation tuple `added ⊆ formalEqVerts s`. -/
def newDiffsOf (s : ℕ) (added : List (List ℤ)) : List (List ℤ) :=
  let bv := baseVerts s
  let bd := baseDiffs s
  let raw1 := added.flatMap fun yv => bv.map fun b => vecCanon (vecSub yv b)
  let raw2 := match added with
    | [y1, y2] => [vecCanon (vecSub y1 y2)]
    | _ => []
  (raw1 ++ raw2).foldl (fun acc d => if bd.contains d || acc.contains d then acc else d :: acc) []

/-- Exact list of collision vectors `(w1 - w2)` and `(w1 + w2)` for `w1 ∈ newDiffs`, `w2 ∈ baseDiffs ∪ newDiffs`. -/
def collisionVecsOf (bd nd : List (List ℤ)) : List (List ℤ) :=
  let p1 := nd.flatMap fun w1 => bd.flatMap fun w2 => [vecSub w1 w2, vecAdd w1 w2]
  let rec pairs : List (List ℤ) → List (List ℤ)
    | [] => []
    | w1 :: rest => (rest.flatMap fun w2 => [vecSub w1 w2, vecAdd w1 w2]) ++ pairs rest
  p1 ++ pairs nd

/-- Unordered pairs from a list. -/
def listPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | x :: rest => (rest.map (fun y => (x, y))) ++ listPairs rest

/-- Tuple validity and exact `(d_gen, sum_g_univ)` contribution. -/
def evalTuple (s : ℕ) (added : List (List ℤ)) : Option (ℕ × ℕ) :=
  let bv := baseVerts s
  let bd := baseDiffs s
  let distinctOk := match added with
    | [y1, y2] => y1 != y2
    | _ => true
  let notBase := added.all fun yv => !bv.contains yv
  let nd := newDiffsOf s added
  let noZero := nd.all fun d => !vecAllZero d
  if !distinctOk || !notBase || !noZero then none
  else
    let d_gen := 2 * (bd.length + nd.length)
    let cvecs := collisionVecsOf bd nd
    let sum_g := cvecs.foldl (fun acc w => acc + checkVecUniv w) 0
    if cvecs.all (fun w => !vecAllZero w) then some (d_gen, sum_g) else none

/-- Full formal generic-degree stratification verifier for `(a, s)` with `a - s ∈ {1, 2}`:
checks that every valid tuple has `d_gen ∈ dGens` with count ≤ `cnt`, and total `sum_g ≤ s_u`. -/
def verifyStratCert (s k_add s_u : ℕ) (dGens : List (ℕ × ℕ)) : Bool :=
  let eqs := formalEqVerts s
  let tups : List (List (List ℤ)) :=
    if k_add == 1 then eqs.map (fun v => [v])
    else if k_add == 2 then (listPairs eqs).map (fun p => [p.1, p.2])
    else []
  let res := tups.filterMap (evalTuple s)
  let sum_g := res.foldl (fun acc p => acc + p.2) 0
  let countsOk := dGens.all fun (dg, cnt) =>
    (res.filter (fun p => p.1 == dg)).length ≤ cnt
  let coverOk := res.all fun p => dGens.any (fun q => q.1 == p.1)
  let allTuplesValid := tups.all fun added =>
    let bv := baseVerts s
    let distinctOk := match added with | [y1, y2] => y1 != y2 | _ => true
    let notBase := added.all fun yv => !bv.contains yv
    let nd := newDiffsOf s added
    let noZero := nd.all fun d => !vecAllZero d
    if !distinctOk || !notBase || !noZero then true
    else (collisionVecsOf (baseDiffs s) nd).all (fun w => !vecAllZero w)
  decide (sum_g ≤ s_u) && countsOk && coverOk && allTuplesValid

private lemma strat_cert_4_2 : verifyStratCert 2 2 60 [(6, 1), (8, 2)] = true := by decide +kernel
private lemma strat_cert_4_3 : verifyStratCert 3 1 81 [(8, 3), (10, 9)] = true := by decide +kernel
private lemma strat_cert_5_3 : verifyStratCert 3 2 1755 [(12, 21), (14, 15), (16, 30)] = true := by decide +kernel
private lemma strat_cert_5_4 : verifyStratCert 4 1 546 [(16, 12), (18, 18)] = true := by decide +kernel

private lemma formalEqVerts_length {s : ℕ} {v : List ℤ} (hv : v ∈ formalEqVerts s) : v.length = s := by
  unfold formalEqVerts at hv
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hv
  rcases hv with (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩ <;> simp

private lemma baseVerts_length {s : ℕ} {v : List ℤ} (hv : v ∈ baseVerts s) : v.length = s := by
  unfold baseVerts at hv
  rcases List.mem_map.mp hv with ⟨_, _, rfl⟩
  simp [basisVec]

private lemma vecSub_length {u v : List ℤ} {s : ℕ} (hu : u.length = s) (hv : v.length = s) :
    (vecSub u v).length = s := by simp [vecSub, hu, hv]

private lemma vecAdd_length {u v : List ℤ} {s : ℕ} (hu : u.length = s) (hv : v.length = s) :
    (vecAdd u v).length = s := by simp [vecAdd, hu, hv]

private lemma vecCanon_length {u : List ℤ} {s : ℕ} (hu : u.length = s) :
    (vecCanon u).length = s := by
  unfold vecCanon
  cases u.find? (· != 0) with
  | none => exact hu
  | some c => by_cases hc : c > 0 <;> simp [hc, vecNeg, hu]

private lemma baseDiffs_length {s : ℕ} {v : List ℤ} (hv : v ∈ baseDiffs s) : v.length = s := by
  unfold baseDiffs at hv
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hv
  rcases hv with ⟨_, _, _, _, rfl⟩
  exact vecCanon_length (vecSub_length (by simp [basisVec]) (by simp [basisVec]))

private lemma basisVec_length (s i : ℕ) (c : ℤ) : (basisVec s i c).length = s := by simp [basisVec]

private lemma mem_newDiffsOf_fold {bd L : List (List ℤ)} :
    ∀ acc, ∀ d, d ∈ L.foldl (fun a x => if bd.contains x || a.contains x then a else x :: a) acc ↔
      d ∈ acc ∨ (d ∈ L ∧ d ∉ bd) := by
  induction L with
  | nil => intro acc d; simp
  | cons x xs ih =>
    intro acc d; simp only [List.foldl_cons, ih]; split_ifs with h
    · simp only [Bool.or_eq_true, List.contains_iff_mem] at h
      constructor
      · rintro (ha | ⟨hxs, hnb⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨List.mem_cons_of_mem _ hxs, hnb⟩
      · rintro (ha | ⟨hx, hnb⟩)
        · exact Or.inl ha
        · rcases List.mem_cons.mp hx with rfl | hxs
          · rcases h with hbd | hacc
            · exact absurd hbd hnb
            · exact Or.inl hacc
          · exact Or.inr ⟨hxs, hnb⟩
    · simp only [Bool.or_eq_true, not_or] at h
      have h1 : x ∉ bd := fun hm => by have := List.contains_iff_mem.mpr hm; rw [Bool.eq_false_iff.mpr h.1] at this; exact Bool.noConfusion this
      have h2 : x ∉ acc := fun hm => by have := List.contains_iff_mem.mpr hm; rw [Bool.eq_false_iff.mpr h.2] at this; exact Bool.noConfusion this
      constructor
      · rintro (ha | ⟨hxs, hnb⟩)
        · rcases List.mem_cons.mp ha with rfl | ha'
          · exact Or.inr ⟨List.mem_cons_self .., h1⟩
          · exact Or.inl ha'
        · exact Or.inr ⟨List.mem_cons_of_mem _ hxs, hnb⟩
      · rintro (ha | ⟨hx, hnb⟩)
        · exact Or.inl (List.mem_cons_of_mem _ ha)
        · rcases List.mem_cons.mp hx with rfl | hxs
          · exact Or.inl (List.mem_cons_self ..)
          · exact Or.inr ⟨hxs, hnb⟩

private lemma newDiffsOf_length {s : ℕ} {added : List (List ℤ)}
    (ha : ∀ v ∈ added, v.length = s) {d : List ℤ} (hd : d ∈ newDiffsOf s added) : d.length = s := by
  unfold newDiffsOf at hd
  rcases (mem_newDiffsOf_fold [] d).mp hd with h | ⟨hv, _⟩
  · simp at h
  · rcases List.mem_append.mp hv with h1 | h2
    · simp only [List.mem_flatMap, List.mem_map] at h1
      rcases h1 with ⟨yv, hyv, bv, hbv, rfl⟩
      exact vecCanon_length (vecSub_length (ha yv hyv) (baseVerts_length hbv))
    · cases added with
      | nil => simp at h2
      | cons y1 rest => cases rest with
        | nil => simp at h2
        | cons y2 rest2 => cases rest2 with
          | nil =>
            simp only [List.mem_singleton] at h2; subst h2
            exact vecCanon_length (vecSub_length (ha y1 (by simp)) (ha y2 (by simp)))
          | cons _ _ => simp at h2

private lemma nodup_newDiffsOf {s : ℕ} (added : List (List ℤ)) : (newDiffsOf s added).Nodup := by
  unfold newDiffsOf
  have hfold : ∀ (L acc : List (List ℤ)), acc.Nodup →
      (L.foldl (fun a x => if (baseDiffs s).contains x || a.contains x then a else x :: a) acc).Nodup := by
    intro L; induction L with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc h; simp only [List.foldl_cons]; split_ifs with hcond
      · exact ih acc h
      · simp only [Bool.or_eq_true, not_or] at hcond
        have h2 : x ∉ acc := fun hm => by have := List.contains_iff_mem.mpr hm; rw [Bool.eq_false_iff.mpr hcond.2] at this; exact Bool.noConfusion this
        exact ih (x :: acc) (List.nodup_cons.mpr ⟨h2, h⟩)
  exact hfold _ [] List.nodup_nil

private lemma baseDiffs_nodup {s : ℕ} : (baseDiffs s).Nodup := by
  unfold baseDiffs
  have hpair_eq : ∀ i1 j1 i2 j2 : ℕ, i1 < s → j1 < s → i2 < s → j2 < s → i1 < j1 → i2 < j2 →
      vecCanon (vecSub (basisVec s i1 2) (basisVec s j1 2)) =
      vecCanon (vecSub (basisVec s i2 2) (basisVec s j2 2)) → i1 = i2 ∧ j1 = j2 := by
    intro i1 j1 i2 j2 hi1 hj1 hi2 hj2 hlt1 hlt2 heq
    have hcanon : ∀ i j : ℕ, i < s → j < s → i < j →
        vecCanon (vecSub (basisVec s i 2) (basisVec s j 2)) =
        vecSub (basisVec s i 2) (basisVec s j 2) := by
      intro i j hi hj hlt; unfold vecCanon
      have hfind : (vecSub (basisVec s i 2) (basisVec s j 2)).find? (· != 0) = some 2 := by
        let v := vecSub (basisVec s i 2) (basisVec s j 2)
        have hlen : v.length = s := vecSub_length (by simp [basisVec]) (by simp [basisVec])
        have hget : ∀ k, (hk : k < s) → v[k]'(hlen.symm ▸ hk) =
            if k = i then (2 : ℤ) else if k = j then -2 else 0 := fun k hk => by
          dsimp only [v]
          simp only [vecSub, basisVec, List.getElem_zipWith, List.getElem_map, List.getElem_range]
          split_ifs <;> omega
        rw [List.find?_eq_some_iff_getElem]
        refine ⟨by decide, i, hlen.symm ▸ hi, ?_, ?_⟩
        · rw [hget i hi]; simp
        · intro k hk; have hks : k < s := lt_trans hk hi
          rw [hget k hks]; simp [Nat.ne_of_lt hk, Nat.ne_of_lt (lt_trans hk hlt)]
      rw [hfind]; simp
    rw [hcanon i1 j1 hi1 hj1 hlt1, hcanon i2 j2 hi2 hj2 hlt2] at heq
    have hget_eq : ∀ k (hk : k < s),
        (if k = i1 then (2 : ℤ) else if k = j1 then -2 else 0) =
        (if k = i2 then (2 : ℤ) else if k = j2 then -2 else 0) := fun k hk => by
      have h1 := congrArg (fun L : List ℤ => L.getD k 0) heq
      simp only [vecSub, basisVec] at h1
      have hlen1 : k < (List.zipWith (· - ·) ((List.range s).map fun t => if t = i1 then (2 : ℤ) else 0)
          ((List.range s).map fun t => if t = j1 then (2 : ℤ) else 0)).length := by simp [hk]
      have hlen2 : k < (List.zipWith (· - ·) ((List.range s).map fun t => if t = i2 then (2 : ℤ) else 0)
          ((List.range s).map fun t => if t = j2 then (2 : ℤ) else 0)).length := by simp [hk]
      rw [list_getD_eq _ _ hlen1, list_getD_eq _ _ hlen2,
          List.getElem_zipWith, List.getElem_zipWith] at h1
      simp only [List.getElem_map, List.getElem_range] at h1
      split_ifs at h1 ⊢ <;> omega
    have hi_eq := hget_eq i1 hi1
    have hj_eq := hget_eq j1 hj1
    split_ifs at hi_eq hj_eq <;> omega
  refine List.nodup_flatMap.mpr ⟨fun i hi => ?_, ?_⟩
  · refine (List.nodup_range.filter _).map_on fun j1 hj1 j2 hj2 heq => ?_
    exact (hpair_eq i j1 i j2 (List.mem_range.mp hi) (List.mem_range.mp (List.mem_filter.mp hj1).1)
      (List.mem_range.mp hi) (List.mem_range.mp (List.mem_filter.mp hj2).1)
      (by simpa using (List.mem_filter.mp hj1).2) (by simpa using (List.mem_filter.mp hj2).2) heq).2
  · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro i1 i2 hi1 hi2 hne
    dsimp only [Function.onFun]
    rw [List.disjoint_left]; intro d h1 h2
    rcases List.mem_map.mp h1 with ⟨j1, hj1, rfl⟩
    rcases List.mem_map.mp h2 with ⟨j2, hj2, heq⟩
    exact hne (hpair_eq i2 j2 i1 j1 (List.mem_range.mp hi2) (List.mem_range.mp (List.mem_filter.mp hj2).1)
      (List.mem_range.mp hi1) (List.mem_range.mp (List.mem_filter.mp hj1).1)
      (by simpa using (List.mem_filter.mp hj2).2) (by simpa using (List.mem_filter.mp hj1).2) heq).1.symm

private lemma collisionVecsOf_length {s : ℕ} {bd nd : List (List ℤ)}
    (hbd : ∀ w ∈ bd, w.length = s) (hnd : ∀ w ∈ nd, w.length = s)
    {w : List ℤ} (hw : w ∈ collisionVecsOf bd nd) : w.length = s := by
  unfold collisionVecsOf at hw
  rcases List.mem_append.mp hw with h1 | h2
  · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with ⟨w1, hw1, w2, hw2, rfl | rfl⟩
    · exact vecSub_length (hnd w1 hw1) (hbd w2 hw2)
    · exact vecAdd_length (hnd w1 hw1) (hbd w2 hw2)
  · have hpairs : ∀ L : List (List ℤ), (∀ v ∈ L, v.length = s) →
        ∀ u ∈ collisionVecsOf.pairs L, u.length = s := by
      intro L; induction L with
      | nil => intro _ _ hu; simp [collisionVecsOf.pairs] at hu
      | cons a rest ih =>
        intro hL u hu; simp only [collisionVecsOf.pairs, List.mem_append] at hu
        rcases hu with h | h
        · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with ⟨b, hb, rfl | rfl⟩
          · exact vecSub_length (hL a (List.mem_cons_self ..)) (hL b (List.mem_cons_of_mem _ hb))
          · exact vecAdd_length (hL a (List.mem_cons_self ..)) (hL b (List.mem_cons_of_mem _ hb))
        · exact ih (fun v hv => hL v (List.mem_cons_of_mem _ hv)) u h
    exact hpairs nd hnd w h2

private lemma mem_collisionVecsOf_of_pairs {bd nd : List (List ℤ)} {w1 w2 : List ℤ}
    (hw1 : w1 ∈ nd) (hw2 : w2 ∈ bd) :
    vecSub w1 w2 ∈ collisionVecsOf bd nd ∧ vecAdd w1 w2 ∈ collisionVecsOf bd nd := by
  unfold collisionVecsOf
  constructor <;> (apply List.mem_append_left; rw [List.mem_flatMap]; exact ⟨w1, hw1, by rw [List.mem_flatMap]; exact ⟨w2, hw2, by simp⟩⟩)

private lemma mem_collisionVecsOf_pairs {L : List (List ℤ)} {w1 w2 : List ℤ}
    (hw1 : w1 ∈ L) (hw2 : w2 ∈ L) (hne : w1 ≠ w2) :
    (vecSub w1 w2 ∈ collisionVecsOf.pairs L ∧ vecAdd w1 w2 ∈ collisionVecsOf.pairs L) ∨
    (vecSub w2 w1 ∈ collisionVecsOf.pairs L ∧ vecAdd w2 w1 ∈ collisionVecsOf.pairs L) := by
  induction L with
  | nil => simp at hw1
  | cons a rest ih =>
    rcases List.mem_cons.mp hw1 with rfl | h1 <;> rcases List.mem_cons.mp hw2 with rfl | h2
    · exact absurd rfl hne
    · left; constructor <;> (simp only [collisionVecsOf.pairs, List.mem_append]; left; rw [List.mem_flatMap]; exact ⟨w2, h2, by simp⟩)
    · right; constructor <;> (simp only [collisionVecsOf.pairs, List.mem_append]; left; rw [List.mem_flatMap]; exact ⟨w1, h1, by simp⟩)
    · rcases ih h1 h2 with h | h
      · left; exact ⟨by simp only [collisionVecsOf.pairs, List.mem_append]; right; exact h.1,
                     by simp only [collisionVecsOf.pairs, List.mem_append]; right; exact h.2⟩
      · right; exact ⟨by simp only [collisionVecsOf.pairs, List.mem_append]; right; exact h.1,
                      by simp only [collisionVecsOf.pairs, List.mem_append]; right; exact h.2⟩

open Classical in
private lemma foldl_checkVecUniv_sum_ge {M s : ℕ} [NeZero M] (hM : Odd M) (hs : 1 ≤ s)
    (cvecs : List (List ℤ)) (hlen : ∀ w ∈ cvecs, w.length = s)
    (hnz : ∀ w ∈ cvecs, vecAllZero w = false) :
    (Finset.univ.filter (fun x : Fin s → ZMod M =>
      Function.Injective x ∧ IsSidon M (Finset.univ.image x) ∧
      ∃ w ∈ cvecs, evalVec w x = 0)).card ≤
    M ^ (s - 1) * cvecs.foldl (fun acc w => acc + checkVecUniv w) 0 := by
  have hsum_fold : ∀ (init : ℕ) (L : List (List ℤ)),
      L.foldl (fun acc w => acc + checkVecUniv w) init = init + (L.map checkVecUniv).sum := by
    intro init L; induction L generalizing init with
    | nil => simp
    | cons a rest ih => simp [ih, add_assoc]
  rw [hsum_fold, zero_add]
  induction cvecs with
  | nil => simp
  | cons w rest ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    have hsub : Finset.univ.filter (fun x : Fin s → ZMod M =>
        Function.Injective x ∧ IsSidon M (Finset.univ.image x) ∧
        ∃ u ∈ w :: rest, evalVec u x = 0) ⊆
      Finset.univ.filter (fun x : Fin s → ZMod M =>
        Function.Injective x ∧ IsSidon M (Finset.univ.image x) ∧ evalVec w x = 0) ∪
      Finset.univ.filter (fun x : Fin s → ZMod M =>
        Function.Injective x ∧ IsSidon M (Finset.univ.image x) ∧
        ∃ u ∈ rest, evalVec u x = 0) := by
      intro x hx
      rcases (mem_filter.mp hx).2 with ⟨hinj, hsid, u, hu, hev⟩
      rcases List.mem_cons.mp hu with rfl | hrest
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hinj, hsid, hev⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hinj, hsid, u, hrest, hev⟩)
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add
        (card_sidon_evalVec_zero_le_nz hM hs w (hlen w (List.mem_cons_self ..)) (hnz w (List.mem_cons_self ..)))
        (ih (fun u hu => hlen u (List.mem_cons_of_mem _ hu)) (fun u hu => hnz u (List.mem_cons_of_mem _ hu))))

/-- Scaled difference set `2 * diffSet M A`: same cardinality as `diffSet M A` for odd `M`! -/
private lemma card_two_mul_diffSet {M : ℕ} [NeZero M] (hM : Odd M) (A : Finset (ZMod M)) :
    ((diffSet M A).image (fun d => (2 : ZMod M) * d)).card = (diffSet M A).card :=
  Finset.card_image_of_injective _ fun u v h =>
    sub_eq_zero.mp (two_pow_mul_cancel_odd hM (k := 1) (by push_cast; linear_combination h))

/-- Lower bound on `|diffSet M A|` from non-vanishing collision vectors (via `2 * diffSet M A`). -/
lemma card_diffSet_ge_of_no_coll {M s : ℕ} [NeZero M] (hM : Odd M)
    (x : Fin s → ZMod M) (hx_inj : Function.Injective x) (hx_sid : IsSidon M (Finset.univ.image x))
    (added : List (List ℤ)) (hadd_len : ∀ v ∈ added, v.length = s)
    (ys : List (ZMod M)) (hys_eq : ys.length = added.length)
    (hys_eval : ∀ k (hk : k < added.length), (2 : ZMod M) * ys[k]'(hys_eq ▸ hk) = evalVec added[k] x)
    (hys_notS : ∀ y ∈ ys, y ∉ Finset.univ.image x)
    (hys_nodup : ys.Nodup)
    (A : Finset (ZMod M)) (hsub_A : ∀ i : Fin s, x i ∈ A) (hys_A : ∀ y ∈ ys, y ∈ A)
    (hno_coll : ∀ w ∈ collisionVecsOf (baseDiffs s) (newDiffsOf s added), evalVec w x ≠ 0) :
    2 * ((baseDiffs s).length + (newDiffsOf s added).length) ≤ (diffSet M A).card := by
  rw [← card_two_mul_diffSet hM A]
  set D2 := (diffSet M A).image (fun d => (2 : ZMod M) * d)
  have h2_cancel : ∀ u : ZMod M, (2 : ZMod M) * u = 0 → u = 0 := fun u hu =>
    two_pow_mul_cancel_odd hM (k := 1) (by push_cast; exact hu)
  have hmem_D2 : ∀ u v : ZMod M, u ∈ A → v ∈ A → u ≠ v →
      (2 : ZMod M) * (u - v) ∈ D2 ∧ -((2 : ZMod M) * (u - v)) ∈ D2 := by
    intro u v hu hv hne; constructor
    · exact mem_image.mpr ⟨u - v, mem_image.mpr ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, hne⟩, rfl⟩, rfl⟩
    · exact mem_image.mpr ⟨v - u, mem_image.mpr ⟨(v, u), mem_filter.mpr ⟨mem_product.mpr ⟨hv, hu⟩, hne.symm⟩, rfl⟩, by ring⟩
  let bd := baseDiffs s
  let nd := newDiffsOf s added
  let allD := bd ++ nd
  have hall_len : ∀ w ∈ allD, w.length = s := fun w hw => by
    rcases List.mem_append.mp hw with h | h
    · exact baseDiffs_length h
    · exact newDiffsOf_length hadd_len h
  have hall_nodup : allD.Nodup := by
    rw [List.nodup_append]
    refine ⟨baseDiffs_nodup, nodup_newDiffsOf added, fun d h1 h2 h2' heq => ?_⟩
    subst heq
    rcases (mem_newDiffsOf_fold [] d).mp h2' with h | ⟨_, hnb⟩
    · simp at h
    · exact hnb h1
  have hmem_all : ∀ w ∈ allD, evalVec w x ∈ D2 ∧ -evalVec w x ∈ D2 ∧ evalVec w x ≠ 0 := by
    intro w hw
    have hcanon_sym : ∀ u : List ℤ, u.length = s →
        (evalVec u x ∈ D2 ∧ -evalVec u x ∈ D2 ∧ evalVec u x ≠ 0) →
        (evalVec (vecCanon u) x ∈ D2 ∧ -evalVec (vecCanon u) x ∈ D2 ∧ evalVec (vecCanon u) x ≠ 0) := by
      intro u hu ⟨h1, h2, hne⟩
      rcases evalVec_canon_eq_or_neg hu x with he | he <;> rw [he]
      · exact ⟨h1, h2, hne⟩
      · exact ⟨h2, by simpa using h1, neg_ne_zero.mpr hne⟩
    rcases List.mem_append.mp hw with hbd | hnd
    · dsimp only [bd, baseDiffs] at hbd; simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hbd
      rcases hbd with ⟨i, hi, j, hj, rfl⟩
      have hij : (⟨i, List.mem_range.mp hi⟩ : Fin s) ≠ ⟨j, List.mem_range.mp hj.1⟩ :=
        fun e => by
          have hlt : i < j := by simpa using hj.2
          have hev : i = j := congrArg Fin.val e
          omega
      refine hcanon_sym _ (vecSub_length (by simp [basisVec]) (by simp [basisVec])) ?_
      rw [evalVec_sub (by simp [basisVec]) (by simp [basisVec]),
          evalVec_basisVec (List.mem_range.mp hi), evalVec_basisVec (List.mem_range.mp hj.1)]
      have heq : ((2 : ℤ) : ZMod M) * x ⟨i, List.mem_range.mp hi⟩ -
          ((2 : ℤ) : ZMod M) * x ⟨j, List.mem_range.mp hj.1⟩ =
          (2 : ZMod M) * (x ⟨i, List.mem_range.mp hi⟩ - x ⟨j, List.mem_range.mp hj.1⟩) := by push_cast; ring
      rw [heq]
      have hne_x : x ⟨i, List.mem_range.mp hi⟩ ≠ x ⟨j, List.mem_range.mp hj.1⟩ := fun e => hij (hx_inj e)
      obtain ⟨hp1, hp2⟩ := hmem_D2 _ _ (hsub_A _) (hsub_A _) hne_x
      exact ⟨hp1, hp2, fun h0 => hne_x (sub_eq_zero.mp (h2_cancel _ h0))⟩
    · dsimp only [nd, newDiffsOf] at hnd
      rcases (mem_newDiffsOf_fold [] w).mp hnd with h | ⟨hraw, _⟩
      · simp at h
      rcases List.mem_append.mp hraw with h1 | h2
      · simp only [List.mem_flatMap, List.mem_map] at h1
        rcases h1 with ⟨yv, hyv, bv, hbv, rfl⟩
        rcases List.getElem_of_mem hyv with ⟨k, hk, rfl⟩
        unfold baseVerts at hbv; rcases List.mem_map.mp hbv with ⟨i, hi, rfl⟩
        have his : i < s := List.mem_range.mp hi
        refine hcanon_sym _ (vecSub_length (hadd_len _ hyv) (by simp [basisVec])) ?_
        rw [evalVec_sub (hadd_len _ hyv) (by simp [basisVec]), ← hys_eval k hk, evalVec_basisVec his]
        have heq : (2 : ZMod M) * ys[k]'(hys_eq ▸ hk) - ((2 : ℤ) : ZMod M) * x ⟨i, his⟩ =
            (2 : ZMod M) * (ys[k]'(hys_eq ▸ hk) - x ⟨i, his⟩) := by push_cast; ring
        rw [heq]
        have hy_mem : ys[k]'(hys_eq ▸ hk) ∈ ys := List.getElem_mem (hys_eq ▸ hk)
        have hne_yx : ys[k]'(hys_eq ▸ hk) ≠ x ⟨i, his⟩ := fun e =>
          hys_notS _ hy_mem (e ▸ mem_image_of_mem x (mem_univ _))
        obtain ⟨hp1, hp2⟩ := hmem_D2 _ _ (hys_A _ hy_mem) (hsub_A _) hne_yx
        exact ⟨hp1, hp2, fun h0 => hne_yx (sub_eq_zero.mp (h2_cancel _ h0))⟩
      · cases added with
        | nil => simp at h2
        | cons y1 rest => cases rest with
          | nil => simp at h2
          | cons y2 rest2 => cases rest2 with
            | nil =>
              simp only [List.mem_singleton] at h2; subst h2
              have hlen_ys : ys.length = 2 := by simpa using hys_eq
              rcases List.length_eq_two.mp hlen_ys with ⟨z1, z2, hz_eq⟩
              have hne_z : z1 ≠ z2 := by rw [hz_eq] at hys_nodup; simpa using hys_nodup
              have he1 : (2 : ZMod M) * z1 = evalVec y1 x := by
                have := hys_eval 0 (by simp); simpa [hz_eq] using this
              have he2 : (2 : ZMod M) * z2 = evalVec y2 x := by
                have := hys_eval 1 (by simp); simpa [hz_eq] using this
              refine hcanon_sym _ (vecSub_length (hadd_len y1 (by simp)) (hadd_len y2 (by simp))) ?_
              rw [evalVec_sub (hadd_len y1 (by simp)) (hadd_len y2 (by simp)), ← he1, ← he2, ← mul_sub]
              obtain ⟨hp1, hp2⟩ := hmem_D2 z1 z2 (hys_A z1 (by rw [hz_eq]; simp)) (hys_A z2 (by rw [hz_eq]; simp)) hne_z
              exact ⟨hp1, hp2, fun h0 => hne_z (sub_eq_zero.mp (h2_cancel _ h0))⟩
            | cons _ _ => simp at h2
  have hbase_no_coll : ∀ w1 ∈ bd, ∀ w2 ∈ bd, w1 ≠ w2 →
      evalVec w1 x ≠ evalVec w2 x ∧ evalVec w1 x ≠ -evalVec w2 x := by
    intro w1 hw1 w2 hw2 hne
    dsimp only [bd, baseDiffs] at hw1 hw2
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hw1 hw2
    rcases hw1 with ⟨i1, hi1, j1, hj1, rfl⟩
    rcases hw2 with ⟨i2, hi2, j2, hj2, rfl⟩
    have hij1 : i1 < j1 := by simpa using hj1.2
    have hij2 : i2 < j2 := by simpa using hj2.2
    have hf1 : i1 < s := List.mem_range.mp hi1
    have hf1' : j1 < s := List.mem_range.mp hj1.1
    have hf2 : i2 < s := List.mem_range.mp hi2
    have hf2' : j2 < s := List.mem_range.mp hj2.1
    have hval_c : ∀ i j (hi : i < s) (hj : j < s),
        evalVec (vecCanon (vecSub (basisVec s i 2) (basisVec s j 2))) x =
          (2 : ZMod M) * (x ⟨i, hi⟩ - x ⟨j, hj⟩) ∨
        evalVec (vecCanon (vecSub (basisVec s i 2) (basisVec s j 2))) x =
          (2 : ZMod M) * (x ⟨j, hj⟩ - x ⟨i, hi⟩) := by
      intro i j hi hj
      rcases evalVec_canon_eq_or_neg (vecSub_length (basisVec_length s i 2) (basisVec_length s j 2)) x with h | h
      · left; rw [h, evalVec_sub (basisVec_length s i 2) (basisVec_length s j 2),
          evalVec_basisVec hi, evalVec_basisVec hj]; ring
      · right; rw [h, evalVec_sub (basisVec_length s i 2) (basisVec_length s j 2),
          evalVec_basisVec hi, evalVec_basisVec hj]; ring
    have hpair_ne : (i1, j1) ≠ (i2, j2) := fun e => by
      rcases Prod.mk.inj e with ⟨rfl, rfl⟩; exact hne rfl
    have hbad : ∀ a1 b1 a2 b2 : Fin s, a1 ≠ b1 → a2 ≠ b2 →
        x a1 - x b1 = x a2 - x b2 → a1 = a2 ∧ b1 = b2 := fun a1 b1 a2 b2 h1 h2 he => by
      have hp := @hx_sid (x a1, x b1)
        (mem_offDiag.mpr ⟨mem_image_of_mem x (mem_univ a1), mem_image_of_mem x (mem_univ b1), fun e => h1 (hx_inj e)⟩)
        (x a2, x b2)
        (mem_offDiag.mpr ⟨mem_image_of_mem x (mem_univ a2), mem_image_of_mem x (mem_univ b2), fun e => h2 (hx_inj e)⟩)
        he
      exact ⟨hx_inj (Prod.mk.inj hp).1, hx_inj (Prod.mk.inj hp).2⟩
    have hne1 : (⟨i1, hf1⟩ : Fin s) ≠ ⟨j1, hf1'⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
    have hne2 : (⟨i2, hf2⟩ : Fin s) ≠ ⟨j2, hf2'⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
    have hcheck : ∀ u1 v1 u2 v2 : Fin s, u1 ≠ v1 → u2 ≠ v2 →
        ((u1.val = i1 ∧ v1.val = j1) ∨ (u1.val = j1 ∧ v1.val = i1)) →
        ((u2.val = i2 ∧ v2.val = j2) ∨ (u2.val = j2 ∧ v2.val = i2)) →
        (2 : ZMod M) * (x u1 - x v1) ≠ (2 : ZMod M) * (x u2 - x v2) := by
      intro u1 v1 u2 v2 hu1 hu2 hp1 hp2 he
      obtain ⟨ha, hb⟩ := hbad u1 v1 u2 v2 hu1 hu2 (sub_eq_zero.mp (h2_cancel _ (by linear_combination he)))
      have hva := congrArg Fin.val ha; have hvb := congrArg Fin.val hb
      rcases hp1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases hp2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
      · exact hpair_ne (Prod.ext (by omega) (by omega))
      · omega
      · omega
      · exact hpair_ne (Prod.ext (by omega) (by omega))
    rcases hval_c i1 j1 hf1 hf1' with h1 | h1 <;> rcases hval_c i2 j2 hf2 hf2' with h2 | h2 <;>
      rw [h1, h2] <;> constructor
    · exact hcheck _ _ _ _ hne1 hne2 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    · rw [show -((2 : ZMod M) * (x ⟨i2, hf2⟩ - x ⟨j2, hf2'⟩)) = (2 : ZMod M) * (x ⟨j2, hf2'⟩ - x ⟨i2, hf2⟩) by ring]
      exact hcheck _ _ _ _ hne1 hne2.symm (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    · exact hcheck _ _ _ _ hne1 hne2.symm (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    · rw [show -((2 : ZMod M) * (x ⟨j2, hf2'⟩ - x ⟨i2, hf2⟩)) = (2 : ZMod M) * (x ⟨i2, hf2⟩ - x ⟨j2, hf2'⟩) by ring]
      exact hcheck _ _ _ _ hne1 hne2 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    · exact hcheck _ _ _ _ hne1.symm hne2 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    · rw [show -((2 : ZMod M) * (x ⟨i2, hf2⟩ - x ⟨j2, hf2'⟩)) = (2 : ZMod M) * (x ⟨j2, hf2'⟩ - x ⟨i2, hf2⟩) by ring]
      exact hcheck _ _ _ _ hne1.symm hne2.symm (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    · exact hcheck _ _ _ _ hne1.symm hne2.symm (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    · rw [show -((2 : ZMod M) * (x ⟨j2, hf2'⟩ - x ⟨i2, hf2⟩)) = (2 : ZMod M) * (x ⟨i2, hf2⟩ - x ⟨j2, hf2'⟩) by ring]
      exact hcheck _ _ _ _ hne1.symm hne2 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
  have hpair_distinct : ∀ w1 ∈ allD, ∀ w2 ∈ allD, w1 ≠ w2 →
      evalVec w1 x ≠ evalVec w2 x ∧ evalVec w1 x ≠ -evalVec w2 x := by
    intro w1 hw1 w2 hw2 hne
    rcases List.mem_append.mp hw1 with h1 | h1 <;> rcases List.mem_append.mp hw2 with h2 | h2
    · exact hbase_no_coll w1 h1 w2 h2 hne
    · obtain ⟨hsub, hadd⟩ := mem_collisionVecsOf_of_pairs h2 h1
      have h1' := hno_coll _ hsub; have h2' := hno_coll _ hadd
      rw [evalVec_sub (newDiffsOf_length hadd_len h2) (baseDiffs_length h1)] at h1'
      rw [evalVec_add (newDiffsOf_length hadd_len h2) (baseDiffs_length h1)] at h2'
      exact ⟨fun e => h1' (by linear_combination -e), fun e => h2' (by linear_combination e)⟩
    · obtain ⟨hsub, hadd⟩ := mem_collisionVecsOf_of_pairs h1 h2
      have h1' := hno_coll _ hsub; have h2' := hno_coll _ hadd
      rw [evalVec_sub (newDiffsOf_length hadd_len h1) (baseDiffs_length h2)] at h1'
      rw [evalVec_add (newDiffsOf_length hadd_len h1) (baseDiffs_length h2)] at h2'
      exact ⟨fun e => h1' (by linear_combination e), fun e => h2' (by linear_combination e)⟩
    · rcases mem_collisionVecsOf_pairs h1 h2 hne with ⟨hsub, hadd⟩ | ⟨hsub, hadd⟩
      · have h1' := hno_coll _ (List.mem_append_right _ hsub)
        have h2' := hno_coll _ (List.mem_append_right _ hadd)
        rw [evalVec_sub (newDiffsOf_length hadd_len h1) (newDiffsOf_length hadd_len h2)] at h1'
        rw [evalVec_add (newDiffsOf_length hadd_len h1) (newDiffsOf_length hadd_len h2)] at h2'
        exact ⟨fun e => h1' (by linear_combination e), fun e => h2' (by linear_combination e)⟩
      · have h1' := hno_coll _ (List.mem_append_right _ hsub)
        have h2' := hno_coll _ (List.mem_append_right _ hadd)
        rw [evalVec_sub (newDiffsOf_length hadd_len h2) (newDiffsOf_length hadd_len h1)] at h1'
        rw [evalVec_add (newDiffsOf_length hadd_len h2) (newDiffsOf_length hadd_len h1)] at h2'
        exact ⟨fun e => h1' (by linear_combination -e), fun e => h2' (by linear_combination e)⟩
  let S_pos : Finset (ZMod M) := allD.toFinset.image (fun w => evalVec w x)
  let S_neg : Finset (ZMod M) := allD.toFinset.image (fun w => -evalVec w x)
  have hS_pos_c : S_pos.card = allD.length := by
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hall_nodup]
    intro w1 hw1 w2 hw2 heq
    by_contra hne
    exact (hpair_distinct w1 (List.mem_toFinset.mp hw1) w2 (List.mem_toFinset.mp hw2) hne).1 heq
  have hS_neg_c : S_neg.card = allD.length := by
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hall_nodup]
    intro w1 hw1 w2 hw2 heq
    by_contra hne
    exact (hpair_distinct w1 (List.mem_toFinset.mp hw1) w2 (List.mem_toFinset.mp hw2) hne).1
      (neg_injective heq)
  have hdisj : Disjoint S_pos S_neg := Finset.disjoint_left.mpr fun z h1 h2 => by
    rcases mem_image.mp h1 with ⟨w1, hw1, rfl⟩
    rcases mem_image.mp h2 with ⟨w2, hw2, heq⟩
    by_cases h12 : w1 = w2
    · subst h12
      exact (hmem_all w1 (List.mem_toFinset.mp hw1)).2.2
        (h2_cancel _ (by linear_combination heq.symm))
    · exact (hpair_distinct w1 (List.mem_toFinset.mp hw1) w2 (List.mem_toFinset.mp hw2) h12).2 heq.symm
  have hsub_D2 : S_pos ∪ S_neg ⊆ D2 := fun z hz => by
    rcases mem_union.mp hz with h | h
    · rcases mem_image.mp h with ⟨w, hw, rfl⟩; exact (hmem_all w (List.mem_toFinset.mp hw)).1
    · rcases mem_image.mp h with ⟨w, hw, rfl⟩; exact (hmem_all w (List.mem_toFinset.mp hw)).2.1
  calc 2 * (bd.length + nd.length)
      = allD.length + allD.length := by simp [allD]; ring
    _ = S_pos.card + S_neg.card := by rw [hS_pos_c, hS_neg_c]
    _ = (S_pos ∪ S_neg).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ D2.card := Finset.card_le_card hsub_D2

open Classical in
/-- **Generic-Degree Stratification Theorem**: For odd `M` and verified certificate
`verifyStratCert s (a - s) s_u dGens = true` (`a - s ∈ {1, 2}`), the number of `a`-subsets `A ⊆ ZMod M`
with a maximal Sidon subset of size `s` and `|diffSet M A| ≤ d_th` is at most
`ceilDiv (M^(s-1) * s_u) s! + Σ_{dg ≤ d_th} cnt(dg) * C(M, s)`. -/
theorem card_maxSidon_low_diff_le {M a s s_u d_th : ℕ} [NeZero M] (hM : Odd M)
    (hs : 1 ≤ s) (hk : a - s = 1 ∨ a - s = 2) (hsa : s ≤ a)
    (dGens : List (ℕ × ℕ)) (hnd_keys : (dGens.map Prod.fst).Nodup)
    (hcert : verifyStratCert s (a - s) s_u dGens = true) :
    ((univ.powersetCard a).filter (fun A : Finset (ZMod M) =>
      (∃ S ⊆ A, S.card = s ∧ IsSidon M S ∧ ∀ y ∈ A \ S, ¬ IsSidon M (insert y S)) ∧
      (diffSet M A).card ≤ d_th)).card ≤
    ceilDivW8 (M ^ (s - 1) * s_u) s.factorial +
      ((dGens.filter (fun p => p.1 ≤ d_th)).map (fun p => p.2 * M.choose s)).sum := by
  let k_add := a - s
  let eqs := formalEqVerts s
  let tups : List (List (List ℤ)) :=
    if k_add == 1 then eqs.map (fun v => [v])
    else if k_add == 2 then (listPairs eqs).map (fun p => [p.1, p.2])
    else []
  let Stratum := (univ.powersetCard a).filter (fun A : Finset (ZMod M) =>
    (∃ S ⊆ A, S.card = s ∧ IsSidon M S ∧ ∀ y ∈ A \ S, ¬ IsSidon M (insert y S)) ∧
    (diffSet M A).card ≤ d_th)
  let OrdSid := (univ : Finset (Fin s → ZMod M)).filter
    (fun x => Function.Injective x ∧ IsSidon M (Finset.univ.image x))
  have h2_cancel : ∀ u v : ZMod M, (2 : ZMod M) * u = (2 : ZMod M) * v → u = v := fun u v h =>
    sub_eq_zero.mp (two_pow_mul_cancel_odd hM (k := 1) (by push_cast; linear_combination h))
  have h2inv : ∀ z : ZMod M, (2 : ZMod M) * (invTwoZ M * z) = z := fun z => by
    rcases hM with ⟨m, rfl⟩
    unfold invTwoZ
    have hd : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hd, ← mul_assoc]
    have : (2 : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1)) = 1 := by
      calc (2 : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1))
          = ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) + 1 := by push_cast; ring
        _ = 1 := by rw [ZMod.natCast_self, zero_add]
    rw [this, one_mul]
  -- Extract conjuncts from `hcert`
  unfold verifyStratCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨hsum_g_le, hcounts_ok⟩, hcover_ok⟩, hall_valid⟩
  -- Map each valid tuple to the set of ordered pairs `(x, A)` it produces
  let validOf (added : List (List ℤ)) : Finset ((Fin s → ZMod M) × Finset (ZMod M)) :=
    (OrdSid.filter (fun x =>
      let ys := added.map (fun v => invTwoZ M * evalVec v x)
      ys.Nodup ∧ (∀ y ∈ ys, y ∉ Finset.univ.image x))).image
      (fun x => (x, Finset.univ.image x ∪ (added.map (fun v => invTwoZ M * evalVec v x)).toFinset))
  let Pairs := OrdSid.biUnion fun x =>
    (Stratum.filter (fun A =>
      Finset.univ.image x ⊆ A ∧ ∀ y ∈ A \ Finset.univ.image x, ¬ IsSidon M (insert y (Finset.univ.image x)))).image
      (fun A => (x, A))
  have hPairs_card : Pairs.card = ∑ x ∈ OrdSid, (Stratum.filter (fun A =>
      Finset.univ.image x ⊆ A ∧ ∀ y ∈ A \ Finset.univ.image x, ¬ IsSidon M (insert y (Finset.univ.image x)))).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro x1 _ x2 _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases mem_image.mp h1 with ⟨_, _, e1⟩; rcases mem_image.mp h2 with ⟨_, _, e2⟩
        exact hne ((Prod.mk.inj e1).1.trans (Prod.mk.inj e2).1.symm)
  have hsum_ord : Stratum.card * s.factorial ≤ Pairs.card := by
    rw [hPairs_card]
    have hcount_pair :
        ∑ A ∈ Stratum, (OrdSid.filter (fun x =>
          Finset.univ.image x ⊆ A ∧ ∀ y ∈ A \ Finset.univ.image x, ¬ IsSidon M (insert y (Finset.univ.image x)))).card =
        ∑ x ∈ OrdSid, (Stratum.filter (fun A =>
          Finset.univ.image x ⊆ A ∧ ∀ y ∈ A \ Finset.univ.image x, ¬ IsSidon M (insert y (Finset.univ.image x)))).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [← hcount_pair]
    calc Stratum.card * s.factorial
        = ∑ _A ∈ Stratum, s.factorial := by simp
      _ ≤ _ := Finset.sum_le_sum fun A hA => by
          rcases (mem_filter.mp hA).2.1 with ⟨S, hSA, hSc, hSid, hmax⟩
          let eS : Fin s ≃ S := Fintype.equivOfCardEq (by simp [hSc])
          let mkX (σ : Equiv.Perm (Fin s)) : Fin s → ZMod M := fun i => (eS (σ i)).val
          have hsub_x : (univ : Finset (Equiv.Perm (Fin s))).image mkX ⊆
              OrdSid.filter (fun x =>
                Finset.univ.image x ⊆ A ∧ ∀ y ∈ A \ Finset.univ.image x, ¬ IsSidon M (insert y (Finset.univ.image x))) := by
            intro x hx; rcases mem_image.mp hx with ⟨σ, _, rfl⟩
            have hinj : Function.Injective (mkX σ) := fun i j h =>
              σ.injective (eS.injective (Subtype.ext h))
            have himg : Finset.univ.image (mkX σ) = S := by
              ext z; simp only [mem_image, mem_univ, true_and]; constructor
              · rintro ⟨i, rfl⟩; exact (eS (σ i)).property
              · intro hz; exact ⟨σ.symm (eS.symm ⟨z, hz⟩), by simp [mkX]⟩
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hinj, himg ▸ hSid⟩, himg ▸ hSA, himg ▸ hmax⟩
          have hmk_inj : Function.Injective mkX := fun σ1 σ2 heq => by
            ext i; exact congrArg Fin.val (eS.injective (Subtype.ext (congrFun heq i)))
          calc s.factorial = (univ : Finset (Equiv.Perm (Fin s))).card := by simp [Fintype.card_perm]
            _ = ((univ : Finset (Equiv.Perm (Fin s))).image mkX).card := (Finset.card_image_of_injective _ hmk_inj).symm
            _ ≤ _ := Finset.card_le_card hsub_x
  -- Helper: any `(x, A) ∈ Pairs` is hit by some `added ∈ tups` with `evalTuple s added = some (dg, sg)`
  -- and either `dg ≤ d_th` or `∃ w ∈ cvecs, evalVec w x = 0`.
  have hmem_tups_pair : ∀ {v1 v2 : List ℤ}, v1 ∈ eqs → v2 ∈ eqs → v1 ≠ v2 →
      [v1, v2] ∈ (listPairs eqs).map (fun p => [p.1, p.2]) ∨
      [v2, v1] ∈ (listPairs eqs).map (fun p => [p.1, p.2]) := by
    intro v1 v2 h1 h2 hne
    have hlp : ∀ (L : List (List ℤ)), v1 ∈ L → v2 ∈ L → v1 ≠ v2 →
        (v1, v2) ∈ listPairs L ∨ (v2, v1) ∈ listPairs L := by
      intro L; induction L with
      | nil => intro h; simp at h
      | cons a rest ih =>
        intro ha hb hne'
        rcases List.mem_cons.mp ha with rfl | h1' <;> rcases List.mem_cons.mp hb with rfl | h2'
        · exact absurd rfl hne'
        · left; simp [listPairs, h2']
        · right; simp [listPairs, h1']
        · rcases ih h1' h2' hne' with h | h
          · left; exact List.mem_append_right _ h
          · right; exact List.mem_append_right _ h
    rcases hlp eqs h1 h2 hne with h | h
    · left; exact List.mem_map.mpr ⟨(v1, v2), h, rfl⟩
    · right; exact List.mem_map.mpr ⟨(v2, v1), h, rfl⟩
  let GenPairs (added : List (List ℤ)) : Finset ((Fin s → ZMod M) × Finset (ZMod M)) :=
    (OrdSid.filter (fun _ => match evalTuple s added with | some (dg, _) => dg ≤ d_th | none => false)).image
      (fun x => (x, Finset.univ.image x ∪ (added.map (fun v => invTwoZ M * evalVec v x)).toFinset))
  let AccPairs (added : List (List ℤ)) : Finset ((Fin s → ZMod M) × Finset (ZMod M)) :=
    (OrdSid.filter (fun x =>
      (evalTuple s added).isSome ∧
      ∃ w ∈ collisionVecsOf (baseDiffs s) (newDiffsOf s added), evalVec w x = 0)).image
      (fun x => (x, Finset.univ.image x ∪ (added.map (fun v => invTwoZ M * evalVec v x)).toFinset))
  have hPairs_sub : Pairs ⊆ (tups.toFinset.biUnion GenPairs) ∪ (tups.toFinset.biUnion AccPairs) := by
    intro ⟨x, A⟩ hp
    rcases mem_biUnion.mp hp with ⟨x', hx', hAimg⟩
    rcases mem_image.mp hAimg with ⟨A', hA', heq_p⟩
    rcases Prod.mk.inj heq_p with ⟨hx_eq, hA_eq⟩
    subst x'; subst A'
    rcases mem_filter.mp hA' with ⟨hAS, hSA, hmax⟩
    rcases mem_filter.mp hAS with ⟨hAa, _, hdiff_le⟩
    rcases mem_filter.mp hx' with ⟨_, hx_inj, hx_sid⟩
    have hA_card : A.card = a := (mem_powersetCard.mp hAa).2
    have hS_card : (Finset.univ.image x).card = s := by
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
    have hsd_card : (A \ Finset.univ.image x).card = a - s := by
      have := Finset.card_sdiff_add_card_eq_card hSA; omega
    have hmem_add : ∃ added ∈ tups, ∃ ys : List (ZMod M),
        ∃ (hyl : ys.length = added.length), ys.Nodup ∧
        (∀ k (hk : k < added.length), (2 : ZMod M) * ys[k]'(hyl.symm ▸ hk) = evalVec added[k] x) ∧
        (∀ y ∈ ys, y ∈ A \ Finset.univ.image x) ∧
        Finset.univ.image x ∪ ys.toFinset = A := by
      rcases hk with hk1 | hk2
      · have htups_eq : tups = eqs.map (fun v => [v]) := by simp [tups, k_add, hk1]
        rw [show a - s = 1 from hk1] at hsd_card
        rcases Finset.card_eq_one.mp hsd_card with ⟨y, hy_eq⟩
        have hy_sd : y ∈ A \ Finset.univ.image x := by rw [hy_eq]; simp
        have hy_bad : y ∈ badSidonExt M (Finset.univ.image x) :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hy_sd).2⟩, hmax y hy_sd⟩
        rcases mem_badSidonExt_exists_formalEq hM x hx_inj hx_sid hy_bad with ⟨v, hv, hev⟩
        refine ⟨[v], by rw [htups_eq]; exact List.mem_map.mpr ⟨v, hv, rfl⟩, [y], rfl, by simp, ?_, ?_, ?_⟩
        · intro k hk'; have hk0 : k = 0 := by simp at hk'; omega
          subst hk0; simpa using hev
        · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact hy_sd
        · have : ([y] : List (ZMod M)).toFinset = A \ Finset.univ.image x := by simp [hy_eq]
          rw [this, Finset.union_sdiff_of_subset hSA]
      · have htups_eq : tups = (listPairs eqs).map (fun p => [p.1, p.2]) := by simp [tups, k_add, hk2]
        rw [show a - s = 2 from hk2] at hsd_card
        rcases Finset.card_eq_two.mp hsd_card with ⟨y1, y2, hy12, hy_eq⟩
        have hy1_sd : y1 ∈ A \ Finset.univ.image x := by rw [hy_eq]; simp
        have hy2_sd : y2 ∈ A \ Finset.univ.image x := by rw [hy_eq]; simp
        have hy1_bad : y1 ∈ badSidonExt M (Finset.univ.image x) :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hy1_sd).2⟩, hmax y1 hy1_sd⟩
        have hy2_bad : y2 ∈ badSidonExt M (Finset.univ.image x) :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hy2_sd).2⟩, hmax y2 hy2_sd⟩
        rcases mem_badSidonExt_exists_formalEq hM x hx_inj hx_sid hy1_bad with ⟨v1, hv1, hev1⟩
        rcases mem_badSidonExt_exists_formalEq hM x hx_inj hx_sid hy2_bad with ⟨v2, hv2, hev2⟩
        have hv12 : v1 ≠ v2 := fun e => by subst e; exact hy12 (h2_cancel y1 y2 (hev1.trans hev2.symm))
        rcases hmem_tups_pair hv1 hv2 hv12 with hm | hm
        · refine ⟨[v1, v2], by rw [htups_eq]; exact hm, [y1, y2], rfl, by simp [hy12], ?_, ?_, ?_⟩
          · intro k hk'; simp at hk'; interval_cases k
            · simpa using hev1
            · simpa using hev2
          · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> assumption
          · have : ([y1, y2] : List (ZMod M)).toFinset = A \ Finset.univ.image x := by
              rw [hy_eq]; ext z; simp
            rw [this, Finset.union_sdiff_of_subset hSA]
        · refine ⟨[v2, v1], by rw [htups_eq]; exact hm, [y2, y1], rfl, by simp [hy12.symm], ?_, ?_, ?_⟩
          · intro k hk'; simp at hk'; interval_cases k
            · simpa using hev2
            · simpa using hev1
          · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> assumption
          · have : ([y2, y1] : List (ZMod M)).toFinset = A \ Finset.univ.image x := by
              rw [hy_eq]; ext z; simp [or_comm]
            rw [this, Finset.union_sdiff_of_subset hSA]
    rcases hmem_add with ⟨added, hadd_mem, ys, hys_len, hys_nd, hys_ev, hys_sd, hys_un⟩
    have hadd_len : ∀ v ∈ added, v.length = s := by
      intro v hv
      have htups_mem : ∀ u ∈ tups, ∀ w ∈ u, w ∈ eqs := by
        intro u hu w hw
        by_cases h1 : k_add = 1
        · simp [tups, h1] at hu; rcases hu with ⟨vv, hvv, rfl⟩; simp at hw; exact hw ▸ hvv
        · have h2 : k_add = 2 := by omega
          simp [tups, h2] at hu; rcases hu with ⟨p1, p2, hp, rfl⟩
          have hmem_p : ∀ L : List (List ℤ), (p1, p2) ∈ listPairs L → p1 ∈ L ∧ p2 ∈ L := fun L => by
            induction L with
            | nil => simp [listPairs]
            | cons a rest ih =>
              intro hm; simp only [listPairs, List.mem_append, List.mem_map] at hm
              rcases hm with ⟨b, hb, he⟩ | hm'
              · rcases Prod.mk.inj he with ⟨rfl, rfl⟩; exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hb⟩
              · rcases ih hm' with ⟨ha, hb⟩; exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩
          rcases hmem_p eqs hp with ⟨hp1, hp2⟩
          simp at hw; rcases hw with rfl | rfl <;> assumption
      exact formalEqVerts_length (htups_mem added hadd_mem v hv)
    have hys_map : added.map (fun v => invTwoZ M * evalVec v x) = ys := by
      apply List.ext_getElem
      · simp [hys_len]
      · intro k h1 h2; simp only [List.getElem_map]
        exact h2_cancel _ _ (by rw [h2inv, hys_ev k (by simpa using h1)])
    have hdist_ok : (match (generalizing := false) added with | [y1, y2] => y1 != y2 | _ => true) = true := by
      cases added with
      | nil => rfl
      | cons y1 r1 => cases r1 with
        | nil => rfl
        | cons y2 r2 => cases r2 with
          | nil =>
            simp only [bne_iff_ne, ne_eq]; intro heq; subst heq
            have hl : ys.length = 2 := by simpa using hys_len
            rcases List.length_eq_two.mp hl with ⟨z1, z2, hz⟩
            have hne : z1 ≠ z2 := by rw [hz] at hys_nd; simpa using hys_nd
            have e1 := hys_ev 0 (by simp); have e2 := hys_ev 1 (by simp)
            simp [hz] at e1 e2
            exact hne (h2_cancel z1 z2 (e1.trans e2.symm))
          | cons _ _ => rfl
    have hnot_base : (added.all fun yv => !(baseVerts s).contains yv) = true := by
      rw [List.all_eq_true]; intro yv hyv
      cases hc : (baseVerts s).contains yv
      · rfl
      · exfalso
        have hbv : yv ∈ baseVerts s := List.contains_iff_mem.mp hc
        unfold baseVerts at hbv
        rcases List.mem_map.mp hbv with ⟨i, hi, rfl⟩
        rcases List.getElem_of_mem hyv with ⟨k, hk, hkyv⟩
        have hev := hys_ev k hk
        rw [hkyv, evalVec_basisVec (List.mem_range.mp hi)] at hev
        have hy_eq_xi : ys[k]'(hys_len ▸ hk) = x ⟨i, List.mem_range.mp hi⟩ :=
          h2_cancel _ _ (by simpa using hev)
        have hns := (mem_sdiff.mp (hys_sd _ (List.getElem_mem (hys_len ▸ hk)))).2
        exact hns (hy_eq_xi ▸ mem_image_of_mem x (mem_univ _))
    have hno_zero : ((newDiffsOf s added).all fun d => !vecAllZero d) = true := by
      rw [List.all_eq_true]; intro d hd
      cases hdz' : vecAllZero d
      · rfl
      · exfalso
        have hdz : vecAllZero d = true := hdz'
        have h0 : evalVec d x = 0 := by
          unfold evalVec; refine Finset.sum_eq_zero fun i _ => ?_
          have hi : i.val < d.length := (newDiffsOf_length hadd_len hd) ▸ i.isLt
          unfold vecAllZero at hdz
          have hgi := List.all_eq_true.mp hdz (d.getD i.val 0) (by rw [list_getD_eq _ _ hi]; exact List.getElem_mem hi)
          simp only [beq_iff_eq] at hgi; rw [hgi]; simp
        unfold newDiffsOf at hd
        rcases (mem_newDiffsOf_fold [] d).mp hd with h | ⟨hraw, _⟩
        · simp at h
        rcases List.mem_append.mp hraw with h1 | h2
        · simp only [List.mem_flatMap, List.mem_map] at h1
          rcases h1 with ⟨yv, hyv, bv, hbv, rfl⟩
          rcases List.getElem_of_mem hyv with ⟨k, hk, rfl⟩
          unfold baseVerts at hbv; rcases List.mem_map.mp hbv with ⟨i, hi, rfl⟩
          have hsub0 : evalVec (vecSub added[k] (basisVec s i 2)) x = 0 := by
            rcases evalVec_canon_eq_or_neg (vecSub_length (hadd_len _ hyv) (basisVec_length s i 2)) x with he | he
            · rw [← he]; exact h0
            · exact neg_eq_zero.mp (he ▸ h0)
          rw [evalVec_sub (hadd_len _ hyv) (basisVec_length s i 2), ← hys_ev k hk, evalVec_basisVec (List.mem_range.mp hi)] at hsub0
          have heq_yx : ys[k]'(hys_len ▸ hk) = x ⟨i, List.mem_range.mp hi⟩ :=
            h2_cancel _ _ (by push_cast at hsub0; linear_combination hsub0)
          exact (mem_sdiff.mp (hys_sd _ (List.getElem_mem (hys_len ▸ hk)))).2 (heq_yx ▸ mem_image_of_mem x (mem_univ _))
        · cases added with
          | nil => simp at h2
          | cons y1 r1 => cases r1 with
            | nil => simp at h2
            | cons y2 r2 => cases r2 with
              | nil =>
                simp only [List.mem_singleton] at h2; subst h2
                have hl : ys.length = 2 := by simpa using hys_len
                rcases List.length_eq_two.mp hl with ⟨z1, z2, hz⟩
                have hne : z1 ≠ z2 := by rw [hz] at hys_nd; simpa using hys_nd
                have hsub0 : evalVec (vecSub y1 y2) x = 0 := by
                  rcases evalVec_canon_eq_or_neg (vecSub_length (hadd_len y1 (by simp)) (hadd_len y2 (by simp))) x with he | he
                  · rw [← he]; exact h0
                  · exact neg_eq_zero.mp (he ▸ h0)
                have e1 := hys_ev 0 (by simp); have e2 := hys_ev 1 (by simp)
                simp [hz] at e1 e2
                rw [evalVec_sub (hadd_len y1 (by simp)) (hadd_len y2 (by simp)), ← e1, ← e2] at hsub0
                exact hne (h2_cancel z1 z2 (by linear_combination hsub0))
              | cons _ _ => simp at h2
    have hcv_nz : (collisionVecsOf (baseDiffs s) (newDiffsOf s added)).all (fun w => !vecAllZero w) = true := by
      have hv := List.all_eq_true.mp hall_valid added hadd_mem
      have hcond : (!((match (generalizing := false) added with | [y1, y2] => y1 != y2 | _ => true)) || !added.all (fun yv => !(baseVerts s).contains yv) ||
          !(newDiffsOf s added).all (fun d => !vecAllZero d)) = false := by
        rw [hdist_ok, hnot_base, hno_zero]; rfl
      rw [hcond] at hv; simpa using hv
    have heval_some : evalTuple s added = some (2 * ((baseDiffs s).length + (newDiffsOf s added).length),
        (collisionVecsOf (baseDiffs s) (newDiffsOf s added)).foldl (fun acc w => acc + checkVecUniv w) 0) := by
      unfold evalTuple
      dsimp only
      have hcond : (!((match (generalizing := false) added with | [y1, y2] => y1 != y2 | _ => true)) || !added.all (fun yv => !(baseVerts s).contains yv) ||
          !(newDiffsOf s added).all (fun d => !vecAllZero d)) = false := by
        rw [hdist_ok, hnot_base, hno_zero]; rfl
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte, hcv_nz]
    by_cases hcoll : ∃ w ∈ collisionVecsOf (baseDiffs s) (newDiffsOf s added), evalVec w x = 0
    · refine mem_union_right _ (mem_biUnion.mpr ⟨added, List.mem_toFinset.mpr hadd_mem,
        mem_image.mpr ⟨x, mem_filter.mpr ⟨hx', by rw [heval_some]; rfl, hcoll⟩, ?_⟩⟩)
      rw [hys_map, hys_un]
    · push Not at hcoll
      have hdg_le : 2 * ((baseDiffs s).length + (newDiffsOf s added).length) ≤ d_th :=
        (card_diffSet_ge_of_no_coll hM x hx_inj hx_sid added hadd_len ys hys_len hys_ev
          (fun y hy => (mem_sdiff.mp (hys_sd y hy)).2) hys_nd A
          (fun i => hSA (mem_image_of_mem x (mem_univ i)))
          (fun y hy => (mem_sdiff.mp (hys_sd y hy)).1) hcoll).trans hdiff_le
      refine mem_union_left _ (mem_biUnion.mpr ⟨added, List.mem_toFinset.mpr hadd_mem,
        mem_image.mpr ⟨x, mem_filter.mpr ⟨hx', by rw [heval_some]; exact hdg_le⟩, ?_⟩⟩)
      rw [hys_map, hys_un]
  -- Bound `OrdSid.card ≤ M.choose s * s.factorial`
  have hOrd_le : OrdSid.card ≤ M.choose s * s.factorial := by
    have hinj_le : ((univ : Finset (Fin s → ZMod M)).filter Function.Injective).card =
        s.factorial * M.choose s := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      have he := Fintype.card_embedding_eq (α := Fin s) (β := ZMod M)
      rw [Fintype.card_fin, ZMod.card] at he
      rw [← he, ← Finset.card_univ]
      exact Finset.card_bij (fun f hf => ⟨f, (mem_filter.mp hf).2⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg DFunLike.coe h)
        (fun g _ => ⟨g.toFun, mem_filter.mpr ⟨mem_univ _, g.injective⟩, rfl⟩)
    calc OrdSid.card
        ≤ ((univ : Finset (Fin s → ZMod M)).filter Function.Injective).card :=
            Finset.card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩
      _ = M.choose s * s.factorial := by rw [hinj_le, mul_comm]
  -- Helper: every element of every tuple in `tups` has length `s`
  have htups_len : ∀ added ∈ tups, ∀ v ∈ added, v.length = s := by
    intro added hu v hv
    by_cases h1 : k_add = 1
    · simp [tups, h1] at hu; rcases hu with ⟨vv, hvv, rfl⟩; simp at hv; exact formalEqVerts_length (hv ▸ hvv)
    · have h2 : k_add = 2 := by omega
      simp [tups, h2] at hu; rcases hu with ⟨p1, p2, hp, rfl⟩
      have hmem_p : ∀ L : List (List ℤ), (p1, p2) ∈ listPairs L → p1 ∈ L ∧ p2 ∈ L := fun L => by
        induction L with
        | nil => simp [listPairs]
        | cons a rest ih =>
          intro hm; simp only [listPairs, List.mem_append, List.mem_map] at hm
          rcases hm with ⟨b, hb, he⟩ | hm'
          · rcases Prod.mk.inj he with ⟨rfl, rfl⟩; exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hb⟩
          · rcases ih hm' with ⟨ha, hb⟩; exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩
      rcases hmem_p eqs hp with ⟨hp1, hp2⟩
      simp at hv; rcases hv with rfl | rfl
      · exact formalEqVerts_length hp1
      · exact formalEqVerts_length hp2
  -- Bound accidental union
  have hAcc_le : (tups.toFinset.biUnion AccPairs).card ≤ M ^ (s - 1) * s_u := by
    have hfold_eq : ∀ (init : ℕ) (R : List (ℕ × ℕ)), R.foldl (fun a p => a + p.2) init = init + (R.map Prod.snd).sum := by
      intro init R; induction R generalizing init with
      | nil => simp
      | cons a rest ih => simp [ih, add_assoc]
    have hsum_fold_list : ∀ (L : List (List (List ℤ))),
        (∀ added ∈ L, ∀ v ∈ added, v.length = s) →
        (L.toFinset.biUnion AccPairs).card ≤
        M ^ (s - 1) * (L.filterMap (evalTuple s)).foldl (fun acc p => acc + p.2) 0 := by
      intro L hL
      rw [hfold_eq, zero_add]
      induction L with
      | nil => simp
      | cons added rest ih =>
        rw [List.toFinset_cons, Finset.biUnion_insert]
        have hih := ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))
        have hstep := (Finset.card_union_le (AccPairs added) (rest.toFinset.biUnion AccPairs)).trans (Nat.add_le_add_left hih _)
        refine hstep.trans ?_
        cases hev : evalTuple s added with
        | none =>
          simp only [List.filterMap_cons, hev]
          have hemp : AccPairs added = ∅ := by
            simp [AccPairs, hev]
          simp [hemp]
        | some p =>
          rcases p with ⟨dg, sg⟩
          simp only [List.filterMap_cons, hev, List.map_cons, List.sum_cons, mul_add]
          refine Nat.add_le_add_right ?_ _
          have hadd_l := hL added (List.mem_cons_self ..)
          have hev_unfold := hev
          unfold evalTuple at hev_unfold
          dsimp only at hev_unfold
          split_ifs at hev_unfold with hbad hcv
          simp only [Option.some.injEq, Prod.mk.injEq] at hev_unfold
          rcases hev_unfold with ⟨_, rfl⟩
          have hclen : ∀ w ∈ collisionVecsOf (baseDiffs s) (newDiffsOf s added), w.length = s :=
            fun w hw => collisionVecsOf_length (fun _ => baseDiffs_length) (fun _ => newDiffsOf_length hadd_l) hw
          have hcnz : ∀ w ∈ collisionVecsOf (baseDiffs s) (newDiffsOf s added), vecAllZero w = false :=
            fun w hw => by
              have := List.all_eq_true.mp hcv w hw
              simpa using this
          calc (AccPairs added).card
                ≤ (OrdSid.filter (fun x =>
                    (evalTuple s added).isSome ∧
                    ∃ w ∈ collisionVecsOf (baseDiffs s) (newDiffsOf s added), evalVec w x = 0)).card :=
                      Finset.card_image_le
              _ ≤ (Finset.univ.filter (fun x : Fin s → ZMod M =>
                    Function.Injective x ∧ IsSidon M (Finset.univ.image x) ∧
                    ∃ w ∈ collisionVecsOf (baseDiffs s) (newDiffsOf s added), evalVec w x = 0)).card :=
                      Finset.card_le_card fun x hx => by
                        rcases mem_filter.mp hx with ⟨hxO, _, hw⟩
                        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxO).2.1, (mem_filter.mp hxO).2.2, hw⟩
              _ ≤ M ^ (s - 1) * (collisionVecsOf (baseDiffs s) (newDiffsOf s added)).foldl
                    (fun acc w => acc + checkVecUniv w) 0 :=
                      foldl_checkVecUniv_sum_ge hM hs _ hclen hcnz
    exact (hsum_fold_list tups htups_len).trans (Nat.mul_le_mul_left _ hsum_g_le)
  -- Bound generic union
  have hGen_le : (tups.toFinset.biUnion GenPairs).card ≤
      ((dGens.filter (fun p => p.1 ≤ d_th)).map (fun p => p.2 * M.choose s)).sum * s.factorial := by
    let hit := tups.filter (fun added =>
      match evalTuple s added with | some (dg, _) => decide (dg ≤ d_th) | none => false)
    have hsub_gen : tups.toFinset.biUnion GenPairs ⊆ hit.toFinset.biUnion GenPairs := by
      intro p hp
      rcases mem_biUnion.mp hp with ⟨added, hmem, hp'⟩
      rcases mem_image.mp hp' with ⟨x, hx, rfl⟩
      have hdg := (mem_filter.mp hx).2
      refine mem_biUnion.mpr ⟨added, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp hmem, ?_⟩), hp'⟩
      cases h : evalTuple s added with
      | none => simp [h] at hdg
      | some q => simp [h] at hdg ⊢; exact hdg
    have hhit_len : hit.length ≤ ((dGens.filter (fun p => p.1 ≤ d_th)).map Prod.snd).sum := by
      let res := tups.filterMap (evalTuple s)
      have h1 : hit.length = (res.filter (fun q => decide (q.1 ≤ d_th))).length := by
        have hfm : (tups.filterMap (evalTuple s)).filter (fun q => decide (q.1 ≤ d_th)) =
            hit.filterMap (evalTuple s) := by
          unfold hit; induction tups with
          | nil => simp
          | cons a rest ih =>
            cases h : evalTuple s a with
            | none => simp [h, ih]
            | some q =>
              by_cases hd : q.1 ≤ d_th
              · simp [h, hd, ih]
              · simp [h, hd, ih]
        rw [hfm]
        have hlen_all : ∀ (L : List (List (List ℤ))),
            (∀ a ∈ L, (evalTuple s a).isSome = true) → (L.filterMap (evalTuple s)).length = L.length := by
          intro L; induction L with
          | nil => simp
          | cons a rest ih =>
            intro hL
            cases h : evalTuple s a with
            | none => have := hL a (List.mem_cons_self ..); simp [h] at this
            | some q => simp [h, ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))]
        exact (hlen_all hit fun a ha => by
          have := (List.mem_filter.mp ha).2
          cases h : evalTuple s a <;> simp [h] at this ⊢).symm
      rw [h1]
      have hbucket : ∀ (R : List (ℕ × ℕ)) (G : List (ℕ × ℕ)),
          (G.map Prod.fst).Nodup →
          (∀ p ∈ R, G.any (fun q => q.1 == p.1) = true) →
          (∀ q ∈ G, (R.filter (fun p => p.1 == q.1)).length ≤ q.2) →
          (R.filter (fun p => decide (p.1 ≤ d_th))).length ≤
          ((G.filter (fun q => decide (q.1 ≤ d_th))).map Prod.snd).sum := by
        intro R G; induction G generalizing R with
        | nil =>
          intro _ hcov _
          have hR0 : R = [] := by
            cases R with
            | nil => rfl
            | cons a _ => have := hcov a (List.mem_cons_self ..); simp at this
          simp [hR0]
        | cons g gs ih =>
          intro hnd hcov hcnt
          rw [List.map_cons, List.nodup_cons] at hnd
          rcases hnd with ⟨hg_notin, hgs_nd⟩
          let R1 := R.filter (fun p => p.1 == g.1)
          let R2 := R.filter (fun p => !(p.1 == g.1))
          have hpart : (R.filter (fun p => decide (p.1 ≤ d_th))).length =
              (R1.filter (fun p => decide (p.1 ≤ d_th))).length +
              (R2.filter (fun p => decide (p.1 ≤ d_th))).length := by
            have : ∀ L : List (ℕ × ℕ), L.length =
                (L.filter (fun p => p.1 == g.1)).length + (L.filter (fun p => !(p.1 == g.1))).length := by
              intro L; induction L with
              | nil => simp
              | cons a rest ih' =>
                by_cases h : (a.1 == g.1) = true <;> simp [h, ih'] <;> omega
            have := this (R.filter (fun p => decide (p.1 ≤ d_th)))
            simpa only [R1, R2, List.filter_filter, Bool.and_comm] using this
          rw [hpart]
          have hcov2 : ∀ p ∈ R2, gs.any (fun q => q.1 == p.1) = true := by
            intro p hp
            have h1' := (List.mem_filter.mp hp).1
            have h2' : p.1 ≠ g.1 := by simpa using (List.mem_filter.mp hp).2
            have ha := List.any_eq_true.mp (hcov p h1')
            rcases ha with ⟨q, hq, hqp⟩
            rw [List.any_eq_true]
            rcases List.mem_cons.mp hq with rfl | hgs
            · exact absurd (beq_iff_eq.mp hqp).symm h2'
            · exact ⟨q, hgs, hqp⟩
          have hcnt2 : ∀ q ∈ gs, (R2.filter (fun p => p.1 == q.1)).length ≤ q.2 := by
            intro q hq
            have hsub : (R2.filter (fun p => p.1 == q.1)).length ≤ (R.filter (fun p => p.1 == q.1)).length := by
              rw [show R2.filter (fun p => p.1 == q.1) = (R.filter (fun p => p.1 == q.1)).filter (fun p => !(p.1 == g.1)) by
                simp [R2, List.filter_filter, Bool.and_comm]]
              exact List.length_filter_le _ _
            exact hsub.trans (hcnt q (List.mem_cons_of_mem _ hq))
          have hih := ih R2 hgs_nd hcov2 hcnt2
          by_cases hg_le : g.1 ≤ d_th
          · simp only [List.filter_cons, decide_eq_true hg_le, ↓reduceIte, List.map_cons, List.sum_cons]
            have hR1 : (R1.filter (fun p => decide (p.1 ≤ d_th))).length ≤ g.2 :=
              (List.length_filter_le _ _).trans (hcnt g (List.mem_cons_self ..))
            exact Nat.add_le_add hR1 hih
          · simp only [List.filter_cons, decide_eq_false hg_le, Bool.false_eq_true, ↓reduceIte]
            have hR1_0 : R1.filter (fun p => decide (p.1 ≤ d_th)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro p hp
              have : p.1 = g.1 := beq_iff_eq.mp (List.mem_filter.mp hp).2
              simp [this, hg_le]
            simpa [hR1_0] using hih
      exact hbucket res dGens hnd_keys
        (fun p hp => List.all_eq_true.mp hcover_ok p hp)
        (fun q hq => by
          have := List.all_eq_true.mp hcounts_ok q hq
          simpa only [res, tups, eqs, k_add, decide_eq_true_eq] using this)
    have hmap_sum : ((dGens.filter (fun p => p.1 ≤ d_th)).map (fun p => p.2 * M.choose s)).sum =
        ((dGens.filter (fun p => p.1 ≤ d_th)).map Prod.snd).sum * M.choose s := by
      generalize dGens.filter (fun p => p.1 ≤ d_th) = G
      induction G with
      | nil => simp
      | cons g gs ih => simp [ih, add_mul]
    rw [hmap_sum]
    calc (tups.toFinset.biUnion GenPairs).card
        ≤ (hit.toFinset.biUnion GenPairs).card := Finset.card_le_card hsub_gen
      _ ≤ ∑ added ∈ hit.toFinset, (GenPairs added).card := Finset.card_biUnion_le
      _ ≤ ∑ _added ∈ hit.toFinset, OrdSid.card := Finset.sum_le_sum fun added _ =>
            (Finset.card_image_le).trans (Finset.card_filter_le _ _)
      _ = hit.toFinset.card * OrdSid.card := by simp
      _ ≤ hit.length * (M.choose s * s.factorial) :=
            Nat.mul_le_mul (List.toFinset_card_le hit) hOrd_le
      _ ≤ ((dGens.filter (fun p => p.1 ≤ d_th)).map Prod.snd).sum * (M.choose s * s.factorial) :=
            Nat.mul_le_mul_right _ hhit_len
      _ = ((dGens.filter (fun p => p.1 ≤ d_th)).map Prod.snd).sum * M.choose s * s.factorial := by ring
  have htot : Stratum.card * s.factorial ≤
      ceilDivW8 (M ^ (s - 1) * s_u) s.factorial * s.factorial +
      ((dGens.filter (fun p => p.1 ≤ d_th)).map (fun p => p.2 * M.choose s)).sum * s.factorial := by
    have hc : s.factorial * ceilDivW8 (M ^ (s - 1) * s_u) s.factorial ≥ M ^ (s - 1) * s_u := by
      unfold ceilDivW8
      have hpos : 0 < s.factorial := Nat.factorial_pos s
      have := Nat.div_add_mod (M ^ (s - 1) * s_u + s.factorial - 1) s.factorial
      have := Nat.mod_lt (M ^ (s - 1) * s_u + s.factorial - 1) hpos
      omega
    have hP_le : Pairs.card ≤ (tups.toFinset.biUnion GenPairs).card + (tups.toFinset.biUnion AccPairs).card :=
      (Finset.card_le_card hPairs_sub).trans (Finset.card_union_le _ _)
    linarith
  rw [← add_mul] at htot
  exact Nat.le_of_mul_le_mul_right htot (Nat.factorial_pos s)

/-! ### Section 2: Parameterized-`λ` CC-Occupancy & Odd `K_{5,b}` (`b = 43..57`) -/

/-- Exact pure-`Nat` checker for `exp(15 * left_riemann(bal(a, d), lamNum/1000, steps)) ≤ ENum/100000`. -/
def checkPolyOccParam (a d lamNum ENum steps : ℕ) : Bool :=
  let D : ℕ := 1000000
  let acc : ℕ :=
    if a == 5 then (Finset.range steps).sum (fun j => occFCeilNumBal5 d (j * lamNum) (steps * 1000) D)
    else (Finset.range steps).sum (fun j => occFCeilNumBal4 d (j * lamNum) (steps * 1000) D)
  let uQ : ℚ := (15 : ℚ) * (acc : ℚ) * (lamNum : ℚ) / ((D : ℚ) * (steps : ℚ) * (1000 : ℚ))
  decide (uQ ≤ 2 ∧ expHalfUpperQ uQ 10 ≤ (ENum : ℚ) / 100000)

/-- Exact `E_num` lookup (denominator `100000`) for `(a, d, isStar)`. -/
def lamTable (a d : ℕ) (isStar : Bool) : ℕ :=
  let base := match a, d with
    | 4, 6 => 110 | 4, 8 => 135 | 4, 10 => 160 | 4, 12 => 175
    | 5, 8 => 120 | 5, 10 => 135 | 5, 12 => 150 | 5, 14 => 165
    | 5, 16 => 175 | 5, 18 => 185 | 5, 20 => 190
    | _, _ => 100
  base - if isStar then 5 else 0

def ETable (a d : ℕ) (isStar : Bool) : ℕ :=
  match a, d, isStar with
  | 4, 6, false => 351706 | 4, 6, true => 335869
  | 4, 8, false => 405780 | 4, 8, true => 390021
  | 4, 10, false => 453336 | 4, 10, true => 437959
  | 4, 12, false => 468164 | 4, 12, true => 453675
  | 5, 8, false => 360776 | 5, 8, true => 346057
  | 5, 10, false => 383164 | 5, 10, true => 369031
  | 5, 12, false => 402660 | 5, 12, true => 389138
  | 5, 14, false => 421769 | 5, 14, true => 408692
  | 5, 16, false => 427192 | 5, 16, true => 414739
  | 5, 18, false => 432509 | 5, 18, true => 420612
  | 5, 20, false => 427278 | 5, 20, true => 416003
  | _, _, _ => 1000000

private lemma occ_param_check_4_0 :
    ([6, 8, 10, 12].all fun d0 =>
      (List.range (12 - d0 + 1)).all fun j =>
        checkPolyOccParam 4 (d0 + j) (lamTable 4 d0 false) (ETable 4 d0 false) 120) = true := by
  decide +kernel

private lemma occ_param_check_4_1 :
    ([6, 8, 10, 12].all fun d0 =>
      (List.range (12 - d0 + 1)).all fun j =>
        checkPolyOccParam 4 (d0 + j) (lamTable 4 d0 true) (ETable 4 d0 true) 120) = true := by
  decide +kernel

private lemma occ_param_check_5_0 :
    ([8, 10, 12, 14, 16, 18, 20].all fun d0 =>
      (List.range (20 - d0 + 1)).all fun j =>
        checkPolyOccParam 5 (d0 + j) (lamTable 5 d0 false) (ETable 5 d0 false) 120) = true := by
  decide +kernel

private lemma occ_param_check_5_1 :
    ([8, 10, 12, 14, 16, 18, 20].all fun d0 =>
      (List.range (20 - d0 + 1)).all fun j =>
        checkPolyOccParam 5 (d0 + j) (lamTable 5 d0 true) (ETable 5 d0 true) 120) = true := by
  decide +kernel

/-- Exact `pairBoundQ` for `K_{5,b}` with formal generic-degree stratification (zero SNF!). -/
def pairBoundW8Q (b k : ℕ) (isStar : Bool) : ℚ :=
  let M : ℕ := 15 * b
  let term (ae ke : ℕ) : ℚ :=
    let d_min := 2 * (ae - 1)
    let strat (s : ℕ) : ℚ :=
      let lt := 3 * (s + 1).choose 3
      if ae - s > lt then 0
      else
        let d_s := max d_min (s * (s - 1))
        let ln_s := lamTable ae d_s isStar
        let E_s := ETable ae d_s isStar
        let c_gen : ℚ := (M.choose s : ℚ) * (lt.choose (ae - s) : ℚ)
        match ae, s with
        | 4, 2 =>
          let c_acc : ℚ := min c_gen (ceilDivW8 (M * 60) 2 : ℚ)
          c_acc * ((E_s : ℚ) / 100000) ^ b / ((ln_s : ℚ) / 1000) ^ ke +
          (1 * M.choose 2 : ℚ) * ((ETable 4 6 isStar : ℚ) / 100000) ^ b / ((lamTable 4 6 isStar : ℚ) / 1000) ^ ke +
          (2 * M.choose 2 : ℚ) * ((ETable 4 8 isStar : ℚ) / 100000) ^ b / ((lamTable 4 8 isStar : ℚ) / 1000) ^ ke
        | 4, 3 =>
          let c_acc : ℚ := min c_gen (ceilDivW8 (M ^ 2 * 81) 6 : ℚ)
          c_acc * ((E_s : ℚ) / 100000) ^ b / ((ln_s : ℚ) / 1000) ^ ke +
          (3 * M.choose 3 : ℚ) * ((ETable 4 8 isStar : ℚ) / 100000) ^ b / ((lamTable 4 8 isStar : ℚ) / 1000) ^ ke +
          (9 * M.choose 3 : ℚ) * ((ETable 4 10 isStar : ℚ) / 100000) ^ b / ((lamTable 4 10 isStar : ℚ) / 1000) ^ ke
        | 5, 3 =>
          let c_acc : ℚ := min c_gen (ceilDivW8 (M ^ 2 * 1755) 6 : ℚ)
          c_acc * ((E_s : ℚ) / 100000) ^ b / ((ln_s : ℚ) / 1000) ^ ke +
          (21 * M.choose 3 : ℚ) * ((ETable 5 12 isStar : ℚ) / 100000) ^ b / ((lamTable 5 12 isStar : ℚ) / 1000) ^ ke +
          (15 * M.choose 3 : ℚ) * ((ETable 5 14 isStar : ℚ) / 100000) ^ b / ((lamTable 5 14 isStar : ℚ) / 1000) ^ ke +
          (30 * M.choose 3 : ℚ) * ((ETable 5 16 isStar : ℚ) / 100000) ^ b / ((lamTable 5 16 isStar : ℚ) / 1000) ^ ke
        | 5, 4 =>
          let c_acc : ℚ := min c_gen (ceilDivW8 (M ^ 3 * 546) 24 : ℚ)
          c_acc * ((E_s : ℚ) / 100000) ^ b / ((ln_s : ℚ) / 1000) ^ ke +
          (12 * M.choose 4 : ℚ) * ((ETable 5 16 isStar : ℚ) / 100000) ^ b / ((lamTable 5 16 isStar : ℚ) / 1000) ^ ke +
          (18 * M.choose 4 : ℚ) * ((ETable 5 18 isStar : ℚ) / 100000) ^ b / ((lamTable 5 18 isStar : ℚ) / 1000) ^ ke
        | _, _ =>
          let cA : ℚ := min (M.choose ae : ℚ) c_gen
          cA * ((E_s : ℚ) / 100000) ^ b / ((ln_s : ℚ) / 1000) ^ ke
    let sSum : ℚ := (Finset.Icc 2 ae).sum strat
    let bad5 : ℕ := 3 * b + if 7 ∣ M then (M / 7) * 21 else 0
    let badC : ℕ := if ae == 5 then bad5 else M
    sSum + (badC : ℚ) * (M : ℚ) ^ ke / (ke.factorial : ℚ)
  term 5 k + term 4 k + term 5 (k - 1)

def checkK5bWave8Exact (b : ℕ) : Bool :=
  let m : ℕ := 5 * b
  let lhs : ℚ := pairBoundW8Q b b false * (3 : ℚ) ^ m +
    5 * pairBoundW8Q b (b - 1) true * (2 * m + 1 : ℚ) * (3 : ℚ) ^ (m - 1)
  let rhs : ℚ := (choose3mNum m : ℚ) / (choose3mDen m : ℚ)
  decide (lhs < rhs)

private lemma K5b_w8_check_43 : checkK5bWave8Exact 43 = true := by decide +kernel
private lemma K5b_w8_check_45 : checkK5bWave8Exact 45 = true := by decide +kernel
private lemma K5b_w8_check_47 : checkK5bWave8Exact 47 = true := by decide +kernel
private lemma K5b_w8_check_49 : checkK5bWave8Exact 49 = true := by decide +kernel
private lemma K5b_w8_check_51 : checkK5bWave8Exact 51 = true := by decide +kernel
private lemma K5b_w8_check_53 : checkK5bWave8Exact 53 = true := by decide +kernel
private lemma K5b_w8_check_55 : checkK5bWave8Exact 55 = true := by decide +kernel
private lemma K5b_w8_check_57 : checkK5bWave8Exact 57 = true := by decide +kernel

/-! ### Section 3: Exact Bridge from `pairBoundW8Q` to `not_hasBalancedRainbowProperty_K5b_odd_ge_43` -/

private lemma abel_sum_2 {a1 a2 b1 b2 w1 w2 : ℚ}
    (hw12 : w2 ≤ w1) (hw2 : 0 ≤ w2)
    (h1 : a1 ≤ b1) (h12 : a1 + a2 ≤ b1 + b2) :
    a1 * w1 + a2 * w2 ≤ b1 * w1 + b2 * w2 := by
  have : a1 * (w1 - w2) + (a1 + a2) * w2 ≤ b1 * (w1 - w2) + (b1 + b2) * w2 :=
    add_le_add (mul_le_mul_of_nonneg_right h1 (by linarith)) (mul_le_mul_of_nonneg_right h12 hw2)
  linarith

private lemma abel_sum_3 {a1 a2 a3 b1 b2 b3 w1 w2 w3 : ℚ}
    (hw12 : w2 ≤ w1) (hw23 : w3 ≤ w2) (hw3 : 0 ≤ w3)
    (h1 : a1 ≤ b1) (h12 : a1 + a2 ≤ b1 + b2) (h123 : a1 + a2 + a3 ≤ b1 + b2 + b3) :
    a1 * w1 + a2 * w2 + a3 * w3 ≤ b1 * w1 + b2 * w2 + b3 * w3 := by
  have : a1 * (w1 - w2) + (a1 + a2) * (w2 - w3) + (a1 + a2 + a3) * w3 ≤
      b1 * (w1 - w2) + (b1 + b2) * (w2 - w3) + (b1 + b2 + b3) * w3 :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 (by linarith))
      (mul_le_mul_of_nonneg_right h12 (by linarith)))
      (mul_le_mul_of_nonneg_right h123 hw3)
  linarith

private lemma sum_div_eq_w8 {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i / c) = (∑ i ∈ s, f i) / c := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]

private lemma occF_bal5_le_ceil_w8 {d tNum tDen D : ℕ} (hd : 1 ≤ d) (htd : 1 ≤ tDen) (hD : 1 ≤ D) :
    occF (fun i => (balProfile 5 d i : ℝ)) (d : ℝ) ((tNum : ℝ) / (tDen : ℝ)) ≤
    (occFCeilNumBal5 d tNum tDen D : ℝ) / (D : ℝ) := by
  have htD_pos : (0 : ℝ) < (tDen : ℝ) := Nat.cast_pos.mpr htd
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  by_cases h0 : tNum = 0
  · subst h0; simp [occFCeilNumBal5, occF, hD_pos.ne']
  · have ht_ne : (tNum : ℝ) / (tDen : ℝ) ≠ 0 := (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) htD_pos).ne'
    let s := balProfile 5 d
    have hs0_pos : 0 < s ⟨0, by decide⟩ := balProfile_pos (by decide) hd
    let p0 := tDen + s ⟨0, by decide⟩ * tNum
    let p1 := tDen + s ⟨1, by decide⟩ * tNum
    let p2 := tDen + s ⟨2, by decide⟩ * tNum
    let p3 := tDen + s ⟨3, by decide⟩ * tNum
    let p4 := tDen + s ⟨4, by decide⟩ * tNum
    let Qden := tDen ^ 5
    let Qnum := p0 * p1 * p2 * p3 * p4
    let Lnum := tDen * (s ⟨0, by decide⟩ * p1 * p2 * p3 * p4 + s ⟨1, by decide⟩ * p0 * p2 * p3 * p4 +
      s ⟨2, by decide⟩ * p0 * p1 * p3 * p4 + s ⟨3, by decide⟩ * p0 * p1 * p2 * p4 + s ⟨4, by decide⟩ * p0 * p1 * p2 * p3)
    let gDen := Lnum * tDen
    let gNum := d * (Qnum - Qden) * tDen + (tDen + tNum) * Lnum
    have hQden_le : Qden ≤ Qnum := by
      calc tDen ^ 5 = tDen * tDen * tDen * tDen * tDen := by ring
        _ ≤ p0 * p1 * p2 * p3 * p4 := by gcongr <;> exact Nat.le_add_right _ _
    have hLnum_pos : 0 < Lnum := by
      have : 0 < s ⟨0, by decide⟩ * p1 * p2 * p3 * p4 := by positivity
      positivity
    have hgNum_pos : 0 < gNum := by positivity
    have hQ_eq : occQ (fun i => (s i : ℝ)) ((tNum : ℝ) / (tDen : ℝ)) = (Qnum : ℝ) / (Qden : ℝ) := by
      unfold occQ; rw [Fin.prod_univ_five]
      have hfac : ∀ i : Fin 5, 1 + (s i : ℝ) * ((tNum : ℝ) / (tDen : ℝ)) =
          ((tDen + s i * tNum : ℕ) : ℝ) / (tDen : ℝ) := fun i => by push_cast; field_simp [htD_pos.ne']
      simp_rw [hfac]; simp only [Qnum, Qden, p0, p1, p2, p3, p4]; push_cast; field_simp [htD_pos.ne']
    have hL_eq : occL (fun i => (s i : ℝ)) ((tNum : ℝ) / (tDen : ℝ)) = (Lnum : ℝ) / (Qnum : ℝ) := by
      unfold occL; rw [Fin.sum_univ_five]
      have hfac : ∀ i : Fin 5, (s i : ℝ) / (1 + (s i : ℝ) * ((tNum : ℝ) / (tDen : ℝ))) =
          ((s i * tDen : ℕ) : ℝ) / ((tDen + s i * tNum : ℕ) : ℝ) := fun i => by push_cast; field_simp [htD_pos.ne']
      simp_rw [hfac]
      have hp_pos : ∀ i : Fin 5, (0 : ℝ) < ((tDen + s i * tNum : ℕ) : ℝ) := fun i => Nat.cast_pos.mpr (by omega)
      simp only [Lnum, Qnum, p0, p1, p2, p3, p4]; push_cast
      field_simp [(hp_pos 0).ne', (hp_pos 1).ne', (hp_pos 2).ne', (hp_pos 3).ne', (hp_pos 4).ne']
    have hoccF_eq : occF (fun i => (s i : ℝ)) (d : ℝ) ((tNum : ℝ) / (tDen : ℝ)) = (gDen : ℝ) / (gNum : ℝ) := by
      simp only [occF, ht_ne, ↓reduceIte, hQ_eq, hL_eq]
      have hQnum_p : (0 : ℝ) < (Qnum : ℝ) := Nat.cast_pos.mpr (by have : 0 < Qden := pow_pos htd 5; omega)
      have hQden_p : (0 : ℝ) < (Qden : ℝ) := Nat.cast_pos.mpr (pow_pos htd 5)
      have hLnum_p : (0 : ℝ) < (Lnum : ℝ) := Nat.cast_pos.mpr hLnum_pos
      have hgNum_p : (0 : ℝ) < (gNum : ℝ) := Nat.cast_pos.mpr hgNum_pos
      have hsub_cast : ((Qnum - Qden : ℕ) : ℝ) = (Qnum : ℝ) - (Qden : ℝ) := Nat.cast_sub hQden_le
      simp only [gDen, gNum, Nat.cast_add, Nat.cast_mul, hsub_cast]
      field_simp [hQnum_p.ne', hQden_p.ne', hLnum_p.ne', htD_pos.ne', hgNum_p.ne']
    rw [show balProfile 5 d = s from rfl, hoccF_eq]
    have hceil : D * gDen ≤ ((D * gDen + gNum - 1) / gNum) * gNum := by
      have hdm := Nat.div_add_mod (D * gDen + gNum - 1) gNum
      have hmod := Nat.mod_lt (D * gDen + gNum - 1) hgNum_pos
      have := mul_comm ((D * gDen + gNum - 1) / gNum) gNum
      omega
    have hceil_r : (D : ℝ) * (gDen : ℝ) ≤ ((occFCeilNumBal5 d tNum tDen D : ℕ) : ℝ) * (gNum : ℝ) := by
      simp only [occFCeilNumBal5, h0, ↓reduceIte]; exact_mod_cast hceil
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hgNum_pos) hD_pos]; linarith

private lemma occF_bal4_le_ceil_w8 {d tNum tDen D : ℕ} (hd : 1 ≤ d) (htd : 1 ≤ tDen) (hD : 1 ≤ D) :
    occF (fun i => (balProfile 4 d i : ℝ)) (d : ℝ) ((tNum : ℝ) / (tDen : ℝ)) ≤
    (occFCeilNumBal4 d tNum tDen D : ℝ) / (D : ℝ) := by
  have htD_pos : (0 : ℝ) < (tDen : ℝ) := Nat.cast_pos.mpr htd
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  by_cases h0 : tNum = 0
  · subst h0; simp [occFCeilNumBal4, occF, hD_pos.ne']
  · have ht_ne : (tNum : ℝ) / (tDen : ℝ) ≠ 0 := (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) htD_pos).ne'
    let s := balProfile 4 d
    have hs0_pos : 0 < s ⟨0, by decide⟩ := balProfile_pos (by decide) hd
    let p0 := tDen + s ⟨0, by decide⟩ * tNum
    let p1 := tDen + s ⟨1, by decide⟩ * tNum
    let p2 := tDen + s ⟨2, by decide⟩ * tNum
    let p3 := tDen + s ⟨3, by decide⟩ * tNum
    let Qden := tDen ^ 4
    let Qnum := p0 * p1 * p2 * p3
    let Lnum := tDen * (s ⟨0, by decide⟩ * p1 * p2 * p3 + s ⟨1, by decide⟩ * p0 * p2 * p3 +
      s ⟨2, by decide⟩ * p0 * p1 * p3 + s ⟨3, by decide⟩ * p0 * p1 * p2)
    let gDen := Lnum * tDen
    let gNum := d * (Qnum - Qden) * tDen + (tDen + tNum) * Lnum
    have hQden_le : Qden ≤ Qnum := by
      calc tDen ^ 4 = tDen * tDen * tDen * tDen := by ring
        _ ≤ p0 * p1 * p2 * p3 := by gcongr <;> exact Nat.le_add_right _ _
    have hLnum_pos : 0 < Lnum := by
      have : 0 < s ⟨0, by decide⟩ * p1 * p2 * p3 := by positivity
      positivity
    have hgNum_pos : 0 < gNum := by positivity
    have hQ_eq : occQ (fun i => (s i : ℝ)) ((tNum : ℝ) / (tDen : ℝ)) = (Qnum : ℝ) / (Qden : ℝ) := by
      unfold occQ; rw [Fin.prod_univ_four]
      have hfac : ∀ i : Fin 4, 1 + (s i : ℝ) * ((tNum : ℝ) / (tDen : ℝ)) =
          ((tDen + s i * tNum : ℕ) : ℝ) / (tDen : ℝ) := fun i => by push_cast; field_simp [htD_pos.ne']
      simp_rw [hfac]; simp only [Qnum, Qden, p0, p1, p2, p3]; push_cast; field_simp [htD_pos.ne']
    have hL_eq : occL (fun i => (s i : ℝ)) ((tNum : ℝ) / (tDen : ℝ)) = (Lnum : ℝ) / (Qnum : ℝ) := by
      unfold occL; rw [Fin.sum_univ_four]
      have hfac : ∀ i : Fin 4, (s i : ℝ) / (1 + (s i : ℝ) * ((tNum : ℝ) / (tDen : ℝ))) =
          ((s i * tDen : ℕ) : ℝ) / ((tDen + s i * tNum : ℕ) : ℝ) := fun i => by push_cast; field_simp [htD_pos.ne']
      simp_rw [hfac]
      have hp_pos : ∀ i : Fin 4, (0 : ℝ) < ((tDen + s i * tNum : ℕ) : ℝ) := fun i => Nat.cast_pos.mpr (by omega)
      simp only [Lnum, Qnum, p0, p1, p2, p3]; push_cast
      field_simp [(hp_pos 0).ne', (hp_pos 1).ne', (hp_pos 2).ne', (hp_pos 3).ne']
    have hoccF_eq : occF (fun i => (s i : ℝ)) (d : ℝ) ((tNum : ℝ) / (tDen : ℝ)) = (gDen : ℝ) / (gNum : ℝ) := by
      simp only [occF, ht_ne, ↓reduceIte, hQ_eq, hL_eq]
      have hQnum_p : (0 : ℝ) < (Qnum : ℝ) := Nat.cast_pos.mpr (by have : 0 < Qden := pow_pos htd 4; omega)
      have hQden_p : (0 : ℝ) < (Qden : ℝ) := Nat.cast_pos.mpr (pow_pos htd 4)
      have hLnum_p : (0 : ℝ) < (Lnum : ℝ) := Nat.cast_pos.mpr hLnum_pos
      have hgNum_p : (0 : ℝ) < (gNum : ℝ) := Nat.cast_pos.mpr hgNum_pos
      have hsub_cast : ((Qnum - Qden : ℕ) : ℝ) = (Qnum : ℝ) - (Qden : ℝ) := Nat.cast_sub hQden_le
      simp only [gDen, gNum, Nat.cast_add, Nat.cast_mul, hsub_cast]
      field_simp [hQnum_p.ne', hQden_p.ne', hLnum_p.ne', htD_pos.ne', hgNum_p.ne']
    rw [show balProfile 4 d = s from rfl, hoccF_eq]
    have hceil : D * gDen ≤ ((D * gDen + gNum - 1) / gNum) * gNum := by
      have hdm := Nat.div_add_mod (D * gDen + gNum - 1) gNum
      have hmod := Nat.mod_lt (D * gDen + gNum - 1) hgNum_pos
      have := mul_comm ((D * gDen + gNum - 1) / gNum) gNum
      omega
    have hceil_r : (D : ℝ) * (gDen : ℝ) ≤ ((occFCeilNumBal4 d tNum tDen D : ℕ) : ℝ) * (gNum : ℝ) := by
      simp only [occFCeilNumBal4, h0, ↓reduceIte]; exact_mod_cast hceil
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hgNum_pos) hD_pos]; linarith

private lemma card_indep_param_q {b k a_eff d0 : ℕ} {isStar : Bool} [NeZero (15 * b)]
    (A : Finset (ZMod (15 * b))) (hA : A.card = a_eff)
    (hae : a_eff = 4 ∨ a_eff = 5)
    (hd0 : d0 ∈ (if a_eff = 5 then [8, 10, 12, 14, 16, 18, 20] else [6, 8, 10, 12]))
    (hd : d0 ≤ (diffSet (15 * b) A).card) :
    (((indepSets (polyConflictGraph (15 * b) A)).filter (fun I => I.card = k)).card : ℚ) ≤
    ((ETable a_eff d0 isStar : ℚ) / 100000) ^ b / ((lamTable a_eff d0 isStar : ℚ) / 1000) ^ k := by
  set d := (diffSet (15 * b) A).card
  have hd_hi : d ≤ a_eff * (a_eff - 1) := (card_diffSet_le_mul_w8 A).trans (by rw [hA])
  have hchk : checkPolyOccParam a_eff d (lamTable a_eff d0 isStar) (ETable a_eff d0 isStar) 120 = true := by
    rcases hae with rfl | rfl <;> cases isStar
    · have hj : d - d0 ∈ List.range (12 - d0 + 1) := List.mem_range.mpr (by omega)
      have hall := List.all_eq_true.mp (List.all_eq_true.mp occ_param_check_4_0 d0 (by simpa using hd0)) (d - d0) hj
      simpa [Nat.add_sub_cancel' hd] using hall
    · have hj : d - d0 ∈ List.range (12 - d0 + 1) := List.mem_range.mpr (by omega)
      have hall := List.all_eq_true.mp (List.all_eq_true.mp occ_param_check_4_1 d0 (by simpa using hd0)) (d - d0) hj
      simpa [Nat.add_sub_cancel' hd] using hall
    · have hj : d - d0 ∈ List.range (20 - d0 + 1) := List.mem_range.mpr (by omega)
      have hall := List.all_eq_true.mp (List.all_eq_true.mp occ_param_check_5_0 d0 (by simpa using hd0)) (d - d0) hj
      simpa [Nat.add_sub_cancel' hd] using hall
    · have hj : d - d0 ∈ List.range (20 - d0 + 1) := List.mem_range.mpr (by omega)
      have hall := List.all_eq_true.mp (List.all_eq_true.mp occ_param_check_5_1 d0 (by simpa using hd0)) (d - d0) hj
      simpa [Nat.add_sub_cancel' hd] using hall
  unfold checkPolyOccParam at hchk; simp only [decide_eq_true_eq] at hchk
  set lamNum := lamTable a_eff d0 isStar
  set ENum := ETable a_eff d0 isStar
  have hlamNum_pos : 0 < lamNum := by
    rcases hae with rfl | rfl <;> simp [lamNum, lamTable] at hd0 ⊢ <;>
      rcases hd0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases isStar <;> decide
  have hd_pos : 1 ≤ d := by
    rcases hae with rfl | rfl <;> simp at hd0 <;> rcases hd0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  let D : ℕ := 1000000
  let steps : ℕ := 120
  let lam : ℝ := (lamNum : ℝ) / 1000
  let h : ℝ := lam / (steps : ℝ)
  let acc : ℕ :=
    if a_eff == 5 then (Finset.range steps).sum (fun j => occFCeilNumBal5 d (j * lamNum) (steps * 1000) D)
    else (Finset.range steps).sum (fun j => occFCeilNumBal4 d (j * lamNum) (steps * 1000) D)
  let uQ : ℚ := (15 : ℚ) * (acc : ℚ) * (lamNum : ℚ) / ((D : ℚ) * (steps : ℚ) * (1000 : ℚ))
  have hs_pos : (0 : ℝ) < (steps : ℝ) := by norm_num [steps]
  have hD_pos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hlam_pos : 0 < lam := div_pos (Nat.cast_pos.mpr hlamNum_pos) (by norm_num)
  have hsum_le : ∑ j ∈ range steps, occF (fun i => (balProfile a_eff d i : ℝ)) (d : ℝ) ((j : ℝ) * h) ≤
      (acc : ℝ) / (D : ℝ) := by
    rcases hae with rfl | rfl
    · calc _ ≤ ∑ j ∈ range steps, (occFCeilNumBal4 d (j * lamNum) (steps * 1000) D : ℝ) / (D : ℝ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have harg : (j : ℝ) * h = ((j * lamNum : ℕ) : ℝ) / ((steps * 1000 : ℕ) : ℝ) := by
                simp only [h, lam, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hs_pos.ne']
              rw [harg]; exact occF_bal4_le_ceil_w8 hd_pos (by norm_num [steps]) (by norm_num [D])
        _ = (acc : ℝ) / (D : ℝ) := by
              rw [sum_div_eq_w8]
              have hacc : acc = (Finset.range steps).sum (fun j => occFCeilNumBal4 d (j * lamNum) (steps * 1000) D) := rfl
              rw [hacc]; push_cast; rfl
    · calc _ ≤ ∑ j ∈ range steps, (occFCeilNumBal5 d (j * lamNum) (steps * 1000) D : ℝ) / (D : ℝ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have harg : (j : ℝ) * h = ((j * lamNum : ℕ) : ℝ) / ((steps * 1000 : ℕ) : ℝ) := by
                simp only [h, lam, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hs_pos.ne']
              rw [harg]; exact occF_bal5_le_ceil_w8 hd_pos (by norm_num [steps]) (by norm_num [D])
        _ = (acc : ℝ) / (D : ℝ) := by
              rw [sum_div_eq_w8]
              have hacc : acc = (Finset.range steps).sum (fun j => occFCeilNumBal5 d (j * lamNum) (steps * 1000) D) := rfl
              rw [hacc]; push_cast; rfl
  have harg_le : (15 : ℝ) * h * ∑ j ∈ range steps, occF (fun i => (balProfile a_eff d i : ℝ)) (d : ℝ) ((j : ℝ) * h) ≤
      (uQ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (15 : ℝ) * h)
    refine this.trans_eq ?_
    have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
    have hs_ne : (steps : ℝ) ≠ 0 := hs_pos.ne'
    have hlam_eq : lam = (lamNum : ℝ) / 1000 := rfl
    have hh_eq : h = lam / (steps : ℝ) := rfl
    have huQ_eq : (uQ : ℝ) = 15 * (acc : ℝ) * (lamNum : ℝ) / ((D : ℝ) * (steps : ℝ) * 1000) := by
      dsimp only [uQ]; push_cast; rfl
    rw [huQ_eq, hh_eq, hlam_eq]; field_simp [hD_ne, hs_ne]
  have hexp1 : Real.exp ((15 : ℝ) * h * ∑ j ∈ range steps, occF (fun i => (balProfile a_eff d i : ℝ)) (d : ℝ) ((j : ℝ) * h)) ≤
      (ENum : ℝ) / 100000 := by
    refine (Real.exp_le_exp.mpr harg_le).trans ?_
    have huQ_nn : 0 ≤ uQ :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num))
    refine (real_exp_le_expHalfUpperQ huQ_nn hchk.1 (n := 10) (by decide)).trans ?_
    have h2 : ((expHalfUpperQ uQ 10 : ℚ) : ℝ) ≤ (((ENum : ℚ) / 100000 : ℚ) : ℝ) := Rat.cast_le.mpr hchk.2
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h2
  have hae_pos : 1 ≤ a_eff := by rcases hae with rfl | rfl <;> decide
  have hI := polyConflictGraph_indepPoly_le A hae_pos hA hd_pos hlam_pos (by norm_num [steps] : 1 ≤ steps)
  have hM_eq : ((15 * b : ℕ) : ℝ) * h * ∑ j ∈ range steps, occF (fun i => (balProfile a_eff d i : ℝ)) (d : ℝ) ((j : ℝ) * h) =
      (b : ℝ) * ((15 : ℝ) * h * ∑ j ∈ range steps, occF (fun i => (balProfile a_eff d i : ℝ)) (d : ℝ) ((j : ℝ) * h)) := by
    push_cast; ring
  have hpow : (((indepSets (polyConflictGraph (15 * b) A)).filter (fun I => I.card = k)).card : ℝ) * lam ^ k ≤
      ((ENum : ℝ) / 100000) ^ b := by
    refine (card_indepSets_mul_pow_le _ k hlam_pos).trans (hI.trans ?_)
    rw [show lam / (steps : ℝ) = h from rfl, hM_eq, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp1 b
  have hreal : (((indepSets (polyConflictGraph (15 * b) A)).filter (fun I => I.card = k)).card : ℝ) ≤
      ((ENum : ℝ) / 100000) ^ b / lam ^ k := (le_div_iff₀ (pow_pos hlam_pos k)).mpr hpow
  have : ((((indepSets (polyConflictGraph (15 * b) A)).filter (fun I => I.card = k)).card : ℚ) : ℝ) ≤
      ((((ENum : ℚ) / 100000) ^ b / ((lamNum : ℚ) / 1000) ^ k : ℚ) : ℝ) := by
    simpa [lam] using hreal
  exact_mod_cast this

private lemma exists_maxSidon_of_card_ge_2 {M : ℕ} [NeZero M] (hM : Odd M)
    (A : Finset (ZMod M)) (hA : 2 ≤ A.card) :
    ∃ s : ℕ, 2 ≤ s ∧ s ≤ A.card ∧
      ∃ S ⊆ A, S.card = s ∧ IsSidon M S ∧ ∀ y ∈ A \ S, ¬ IsSidon M (insert y S) := by
  classical
  have h2_cancel : ∀ z : ZMod M, (2 : ZMod M) * z = 0 → z = 0 := fun z hz =>
    two_pow_mul_cancel_odd hM (k := 1) (by push_cast; exact hz)
  let sidSubs := A.powerset.filter (IsSidon M)
  have hne : sidSubs.Nonempty := by
    rcases Finset.one_lt_card.mp (by omega : 1 < A.card) with ⟨u, hu, v, hv, huv⟩
    refine ⟨{u, v}, mem_filter.mpr ⟨mem_powerset.mpr fun z hz => by
      simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption, ?_⟩⟩
    intro p1 hp1 p2 hp2 heq
    have h1 := mem_offDiag.mp hp1; have h2 := mem_offDiag.mp hp2
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1.1 with h11 | h11 <;> rcases h1.2.1 with h12 | h12 <;>
    rcases h2.1 with h21 | h21 <;> rcases h2.2.1 with h22 | h22
    · exact absurd (h11.trans h12.symm) h1.2.2
    · exact absurd (h11.trans h12.symm) h1.2.2
    · exact absurd (h11.trans h12.symm) h1.2.2
    · exact absurd (h11.trans h12.symm) h1.2.2
    · exact absurd (h21.trans h22.symm) h2.2.2
    · exact Prod.ext (h11.trans h21.symm) (h12.trans h22.symm)
    · exfalso; dsimp only at heq; rw [h11, h12, h21, h22] at heq
      exact huv (sub_eq_zero.mp (h2_cancel _ (by linear_combination heq)))
    · exact absurd (h21.trans h22.symm) h2.2.2
    · exact absurd (h21.trans h22.symm) h2.2.2
    · exfalso; dsimp only at heq; rw [h11, h12, h21, h22] at heq
      exact huv (sub_eq_zero.mp (h2_cancel _ (by linear_combination -heq)))
    · exact Prod.ext (h11.trans h21.symm) (h12.trans h22.symm)
    · exact absurd (h21.trans h22.symm) h2.2.2
    · exact absurd (h11.trans h12.symm) h1.2.2
    · exact absurd (h11.trans h12.symm) h1.2.2
    · exact absurd (h11.trans h12.symm) h1.2.2
    · exact absurd (h11.trans h12.symm) h1.2.2
  rcases Finset.exists_max_image sidSubs Finset.card hne with ⟨S, hS_mem, hS_max⟩
  rcases mem_filter.mp hS_mem with ⟨hS_pow, hS_sid⟩
  have hSA : S ⊆ A := mem_powerset.mp hS_pow
  have hS_ge2 : 2 ≤ S.card := by
    rcases Finset.one_lt_card.mp (by omega : 1 < A.card) with ⟨u, hu, v, hv, huv⟩
    have hpair_mem : ({u, v} : Finset (ZMod M)) ∈ sidSubs := mem_filter.mpr
      ⟨mem_powerset.mpr fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption,
       fun p1 hp1 p2 hp2 heq => by
         have h1 := mem_offDiag.mp hp1; have h2 := mem_offDiag.mp hp2
         simp only [mem_insert, mem_singleton] at h1 h2
         rcases h1.1 with h11 | h11 <;> rcases h1.2.1 with h12 | h12 <;>
         rcases h2.1 with h21 | h21 <;> rcases h2.2.1 with h22 | h22 <;>
         first
         | exact absurd (h11.trans h12.symm) h1.2.2
         | exact absurd (h21.trans h22.symm) h2.2.2
         | exact Prod.ext (h11.trans h21.symm) (h12.trans h22.symm)
         | (exfalso; dsimp only at heq; rw [h11, h12, h21, h22] at heq; exact huv (sub_eq_zero.mp (h2_cancel _ (by linear_combination heq))))
         | (exfalso; dsimp only at heq; rw [h11, h12, h21, h22] at heq; exact huv (sub_eq_zero.mp (h2_cancel _ (by linear_combination -heq))))⟩
    have := hS_max {u, v} hpair_mem
    rwa [Finset.card_pair huv] at this
  refine ⟨S.card, hS_ge2, Finset.card_le_card hSA, S, hSA, rfl, hS_sid, fun y hy hsid_ins => ?_⟩
  have hyA : y ∈ A := (mem_sdiff.mp hy).1
  have hyS : y ∉ S := (mem_sdiff.mp hy).2
  have hins_mem : insert y S ∈ sidSubs := mem_filter.mpr
    ⟨mem_powerset.mpr (Finset.insert_subset hyA hSA), hsid_ins⟩
  have hle := hS_max (insert y S) hins_mem
  rw [Finset.card_insert_of_notMem hyS] at hle
  omega

private lemma card_badA4_le_w8 {M : ℕ} [NeZero M] (hodd : Odd M) (h5 : 5 ∣ M) :
    ((univ.powersetCard 4).filter (fun A : Finset (ZMod M) => (diffSet M A).card < 6)).card ≤ M := by
  let coset (c : ℕ) : Finset (ZMod M) := (Finset.range 5).image (fun j : ℕ => ((c + j * (M / 5) : ℕ) : ZMod M))
  have hsub : (univ.powersetCard 4).filter (fun A : Finset (ZMod M) => (diffSet M A).card < 6) ⊆
      (Finset.range (M / 5)).biUnion (fun c => (coset c).powersetCard 4) := by
    intro A hA
    have hAc : A.card = 4 := (mem_powersetCard.mp (mem_filter.mp hA).1).2
    obtain ⟨_, c, hc, hAs⟩ := small_diffSet_card_4 hodd A hAc (mem_filter.mp hA).2
    exact mem_biUnion.mpr ⟨c, mem_range.mpr hc, mem_powersetCard.mpr ⟨hAs, hAc⟩⟩
  calc _ ≤ ∑ c ∈ range (M / 5), ((coset c).powersetCard 4).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ range (M / 5), 5 := Finset.sum_le_sum fun c _ => by
          rw [Finset.card_powersetCard]
          exact (Nat.choose_le_choose 4 (Finset.card_image_le.trans (by simp : (Finset.range 5).card ≤ 5))).trans (by decide)
    _ = (M / 5) * 5 := by simp
    _ = M := Nat.div_mul_cancel h5

private lemma card_badA5_le_w8 {M : ℕ} [NeZero M] (hodd : Odd M) :
    ((univ.powersetCard 5).filter (fun A : Finset (ZMod M) => (diffSet M A).card < 8)).card ≤
    M / 5 + if 7 ∣ M then (M / 7) * 21 else 0 := by
  let coset5 (c : ℕ) : Finset (ZMod M) := (Finset.range 5).image (fun j : ℕ => ((c + j * (M / 5) : ℕ) : ZMod M))
  let coset7 (c : ℕ) : Finset (ZMod M) := (Finset.range 7).image (fun j : ℕ => ((c + j * (M / 7) : ℕ) : ZMod M))
  let S5 := (Finset.range (M / 5)).biUnion (fun c => (coset5 c).powersetCard 5)
  let S7 := if 7 ∣ M then (Finset.range (M / 7)).biUnion (fun c => (coset7 c).powersetCard 5) else ∅
  have hsub : (univ.powersetCard 5).filter (fun A : Finset (ZMod M) => (diffSet M A).card < 8) ⊆ S5 ∪ S7 := by
    intro A hA
    have hAc : A.card = 5 := (mem_powersetCard.mp (mem_filter.mp hA).1).2
    rcases small_diffSet_card_5 hodd A hAc (mem_filter.mp hA).2 with ⟨_, c, hc, hAs⟩ | ⟨h7, c, hc, hAs⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_range.mpr hc, mem_powersetCard.mpr ⟨hAs, hAc⟩⟩)
    · exact mem_union_right _ (by simp only [S7, h7, ↓reduceIte]; exact mem_biUnion.mpr ⟨c, mem_range.mpr hc, mem_powersetCard.mpr ⟨hAs, hAc⟩⟩)
  have hS5_le : S5.card ≤ M / 5 := by
    calc S5.card ≤ ∑ c ∈ range (M / 5), ((coset5 c).powersetCard 5).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ range (M / 5), 1 := Finset.sum_le_sum fun c _ => by
            rw [Finset.card_powersetCard]
            exact (Nat.choose_le_choose 5 (Finset.card_image_le.trans (by simp : (Finset.range 5).card ≤ 5))).trans (by decide)
      _ = M / 5 := by simp
  have hS7_le : S7.card ≤ if 7 ∣ M then (M / 7) * 21 else 0 := by
    by_cases h7 : 7 ∣ M
    · simp only [S7, h7, ↓reduceIte]
      calc _ ≤ ∑ c ∈ range (M / 7), ((coset7 c).powersetCard 5).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ range (M / 7), 21 := Finset.sum_le_sum fun c _ => by
              rw [Finset.card_powersetCard]
              exact (Nat.choose_le_choose 5 (Finset.card_image_le.trans (by simp : (Finset.range 7).card ≤ 7))).trans (by decide)
        _ = (M / 7) * 21 := by simp
    · simp [S7, h7]
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (add_le_add hS5_le hS7_le)

private lemma polyFacIdx_eq_iff_zmod_w8 {M : ℕ} [NeZero M] (hM : 1 ≤ M) (hodd : M % 2 = 1)
    {u₁ u₂ v₁ v₂ : Fin (M + 1)} (hu₁ : u₁.val < M) (hu₂ : u₂.val < M)
    (hv₁ : v₁.val < M) (hv₂ : v₂.val < M) :
    polyFacIdx M hM u₁ v₁ = polyFacIdx M hM u₂ v₂ ↔
    (u₁.val : ZMod M) + (v₁.val : ZMod M) = (u₂.val : ZMod M) + (v₂.val : ZMod M) := by
  have h1 : (polyFacIdx M hM u₁ v₁).val = ((u₁.val + v₁.val) * ((M + 1) / 2)) % M := by
    unfold polyFacIdx; simp [Nat.ne_of_lt hu₁, Nat.ne_of_lt hv₁]
  have h2 : (polyFacIdx M hM u₂ v₂).val = ((u₂.val + v₂.val) * ((M + 1) / 2)) % M := by
    unfold polyFacIdx; simp [Nat.ne_of_lt hu₂, Nat.ne_of_lt hv₂]
  have h2inv : (2 : ZMod M) * (((M + 1) / 2 : ℕ) : ZMod M) = 1 := by
    have : 2 * ((M + 1) / 2) = M + 1 := by omega
    rw [show (2 : ZMod M) * (((M + 1) / 2 : ℕ) : ZMod M) = ((2 * ((M + 1) / 2) : ℕ) : ZMod M) by push_cast; ring, this]
    push_cast; simp
  constructor
  · intro h; have hv := congrArg Fin.val h; rw [h1, h2] at hv
    have hz : (((u₁.val + v₁.val) * ((M + 1) / 2) : ℕ) : ZMod M) =
        (((u₂.val + v₂.val) * ((M + 1) / 2) : ℕ) : ZMod M) := by
      apply ZMod.val_injective M; rw [ZMod.val_natCast, ZMod.val_natCast]; exact hv
    push_cast at hz
    have hm := congrArg (fun x => (2 : ZMod M) * x) hz
    have hL : (2 : ZMod M) * (((u₁.val : ZMod M) + (v₁.val : ZMod M)) * (((M + 1) / 2 : ℕ) : ZMod M)) =
        (u₁.val : ZMod M) + (v₁.val : ZMod M) := by
      calc _ = ((u₁.val : ZMod M) + (v₁.val : ZMod M)) * ((2 : ZMod M) * (((M + 1) / 2 : ℕ) : ZMod M)) := by ring
        _ = _ := by rw [h2inv, mul_one]
    have hR : (2 : ZMod M) * (((u₂.val : ZMod M) + (v₂.val : ZMod M)) * (((M + 1) / 2 : ℕ) : ZMod M)) =
        (u₂.val : ZMod M) + (v₂.val : ZMod M) := by
      calc _ = ((u₂.val : ZMod M) + (v₂.val : ZMod M)) * ((2 : ZMod M) * (((M + 1) / 2 : ℕ) : ZMod M)) := by ring
        _ = _ := by rw [h2inv, mul_one]
    rw [← hL, ← hR, hm]
  · intro hz; apply Fin.ext; rw [h1, h2]
    have hm : ((u₁.val : ZMod M) + (v₁.val : ZMod M)) * (((M + 1) / 2 : ℕ) : ZMod M) =
        ((u₂.val : ZMod M) + (v₂.val : ZMod M)) * (((M + 1) / 2 : ℕ) : ZMod M) := by rw [hz]
    have hv := congrArg ZMod.val hm
    have hc : ∀ (x y : ℕ), (((x : ZMod M) + (y : ZMod M)) * (((M + 1) / 2 : ℕ) : ZMod M)).val =
        ((x + y) * ((M + 1) / 2)) % M := fun x y => by
      rw [show ((x : ZMod M) + (y : ZMod M)) * (((M + 1) / 2 : ℕ) : ZMod M) =
        (((x + y) * ((M + 1) / 2) : ℕ) : ZMod M) by push_cast; ring, ZMod.val_natCast]
    rwa [hc, hc] at hv

private lemma stratum_sum_2_le {α : Type*} [DecidableEq α] (S : Finset α)
    (d : α → ℕ) (f : α → ℚ) (d1 d2 : ℕ) (b1 b2 : ℕ) (w1 w2 : ℚ)
    (_hf_nn : ∀ x ∈ S, 0 ≤ f x)
    (_hd_lo : ∀ x ∈ S, d1 ≤ d x)
    (hw12 : w2 ≤ w1) (hw2 : 0 ≤ w2)
    (hf1 : ∀ x ∈ S, d x < d2 → f x ≤ w1)
    (hf2 : ∀ x ∈ S, d2 ≤ d x → f x ≤ w2)
    (hc1 : (S.filter (fun x => d x < d2)).card ≤ b1)
    (hc12 : S.card ≤ b1 + b2) :
    ∑ x ∈ S, f x ≤ (b1 : ℚ) * w1 + (b2 : ℚ) * w2 := by
  let S1 := S.filter (fun x => d x < d2)
  let S2 := S.filter (fun x => d2 ≤ d x)
  have hpart : ∑ x ∈ S, f x = ∑ x ∈ S1, f x + ∑ x ∈ S2, f x := by
    have := (Finset.sum_filter_add_sum_filter_not S (fun x => d x < d2) f).symm
    have h2 : S.filter (fun x => ¬ d x < d2) = S2 := by ext x; simp [S2]
    rwa [h2] at this
  have hcp : S1.card + S2.card = S.card := by
    have := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => d x < d2)
    have h2 : S.filter (fun x => ¬ d x < d2) = S2 := by ext x; simp [S2]
    rwa [h2] at this
  have hs1 : ∑ x ∈ S1, f x ≤ (S1.card : ℚ) * w1 :=
    (Finset.sum_le_sum fun x hx => hf1 x (mem_filter.mp hx).1 (mem_filter.mp hx).2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hs2 : ∑ x ∈ S2, f x ≤ (S2.card : ℚ) * w2 :=
    (Finset.sum_le_sum fun x hx => hf2 x (mem_filter.mp hx).1 (mem_filter.mp hx).2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  rw [hpart]
  refine (add_le_add hs1 hs2).trans (abel_sum_2 hw12 hw2 (by exact_mod_cast hc1) ?_)
  have : S1.card + S2.card ≤ b1 + b2 := hcp.trans_le hc12
  exact_mod_cast this

private lemma stratum_sum_3_le {α : Type*} [DecidableEq α] (S : Finset α)
    (d : α → ℕ) (f : α → ℚ) (d2 d3 : ℕ) (b1 b2 b3 : ℕ) (w1 w2 w3 : ℚ)
    (hd23 : d2 ≤ d3)
    (hw12 : w2 ≤ w1) (hw23 : w3 ≤ w2) (hw3 : 0 ≤ w3)
    (hf1 : ∀ x ∈ S, d x < d2 → f x ≤ w1)
    (hf2 : ∀ x ∈ S, d2 ≤ d x → d x < d3 → f x ≤ w2)
    (hf3 : ∀ x ∈ S, d3 ≤ d x → f x ≤ w3)
    (hc1 : (S.filter (fun x => d x < d2)).card ≤ b1)
    (hc12 : (S.filter (fun x => d x < d3)).card ≤ b1 + b2)
    (hc123 : S.card ≤ b1 + b2 + b3) :
    ∑ x ∈ S, f x ≤ (b1 : ℚ) * w1 + (b2 : ℚ) * w2 + (b3 : ℚ) * w3 := by
  let S1 := S.filter (fun x => d x < d2)
  let S2 := S.filter (fun x => d2 ≤ d x ∧ d x < d3)
  let S3 := S.filter (fun x => d3 ≤ d x)
  have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun _ h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; omega
  have hdisj12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun _ h1 h2 => by
    have h3 := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with ha | hb
    · have := (mem_filter.mp ha).2; omega
    · have := (mem_filter.mp hb).2.2; omega
  have hu12 : S1 ∪ S2 = S.filter (fun x => d x < d3) := by
    ext x; simp only [S1, S2, mem_union, mem_filter]; constructor
    · rintro (⟨hx, h⟩ | ⟨hx, _, h⟩) <;> exact ⟨hx, by omega⟩
    · rintro ⟨hx, h⟩; by_cases h' : d x < d2
      · exact Or.inl ⟨hx, h'⟩
      · exact Or.inr ⟨hx, by omega, h⟩
  have hu : (S1 ∪ S2) ∪ S3 = S := by
    ext x; simp only [hu12, S3, mem_union, mem_filter]; constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; by_cases h : d x < d3
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, by omega⟩
  have hpart : ∑ x ∈ S, f x = ∑ x ∈ S1, f x + ∑ x ∈ S2, f x + ∑ x ∈ S3, f x := by
    conv_lhs => rw [← hu]
    rw [Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
  have hs1 : ∑ x ∈ S1, f x ≤ (S1.card : ℚ) * w1 :=
    (Finset.sum_le_sum fun x hx => hf1 x (mem_filter.mp hx).1 (mem_filter.mp hx).2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hs2 : ∑ x ∈ S2, f x ≤ (S2.card : ℚ) * w2 :=
    (Finset.sum_le_sum fun x hx => hf2 x (mem_filter.mp hx).1 (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hs3 : ∑ x ∈ S3, f x ≤ (S3.card : ℚ) * w3 :=
    (Finset.sum_le_sum fun x hx => hf3 x (mem_filter.mp hx).1 (mem_filter.mp hx).2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hcp12 : S1.card + S2.card = (S.filter (fun x => d x < d3)).card := by
    rw [← hu12, Finset.card_union_of_disjoint hdisj12]
  have hcp123 : S1.card + S2.card + S3.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj12_3, hu]
  rw [hpart]
  refine (add_le_add (add_le_add hs1 hs2) hs3).trans (abel_sum_3 hw12 hw23 hw3
    (by exact_mod_cast hc1)
    (by have : S1.card + S2.card ≤ b1 + b2 := hcp12.trans_le hc12; exact_mod_cast this)
    (by have : S1.card + S2.card + S3.card ≤ b1 + b2 + b3 := hcp123.trans_le hc123; exact_mod_cast this))

private lemma abel_sum_4 {a1 a2 a3 a4 b1 b2 b3 b4 w1 w2 w3 w4 : ℚ}
    (hw12 : w2 ≤ w1) (hw23 : w3 ≤ w2) (hw34 : w4 ≤ w3) (hw4 : 0 ≤ w4)
    (h1 : a1 ≤ b1) (h12 : a1 + a2 ≤ b1 + b2)
    (h123 : a1 + a2 + a3 ≤ b1 + b2 + b3) (h1234 : a1 + a2 + a3 + a4 ≤ b1 + b2 + b3 + b4) :
    a1 * w1 + a2 * w2 + a3 * w3 + a4 * w4 ≤ b1 * w1 + b2 * w2 + b3 * w3 + b4 * w4 := by
  have : a1 * (w1 - w2) + (a1 + a2) * (w2 - w3) + (a1 + a2 + a3) * (w3 - w4) + (a1 + a2 + a3 + a4) * w4 ≤
      b1 * (w1 - w2) + (b1 + b2) * (w2 - w3) + (b1 + b2 + b3) * (w3 - w4) + (b1 + b2 + b3 + b4) * w4 :=
    add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right h1 (by linarith))
      (mul_le_mul_of_nonneg_right h12 (by linarith)))
      (mul_le_mul_of_nonneg_right h123 (by linarith)))
      (mul_le_mul_of_nonneg_right h1234 hw4)
  linarith

private lemma stratum_sum_4_le {α : Type*} [DecidableEq α] (S : Finset α)
    (d : α → ℕ) (f : α → ℚ) (d2 d3 d4 : ℕ) (b1 b2 b3 b4 : ℕ) (w1 w2 w3 w4 : ℚ)
    (hd23 : d2 ≤ d3) (hd34 : d3 ≤ d4)
    (hw12 : w2 ≤ w1) (hw23 : w3 ≤ w2) (hw34 : w4 ≤ w3) (hw4 : 0 ≤ w4)
    (hf1 : ∀ x ∈ S, d x < d2 → f x ≤ w1)
    (hf2 : ∀ x ∈ S, d2 ≤ d x → d x < d3 → f x ≤ w2)
    (hf3 : ∀ x ∈ S, d3 ≤ d x → d x < d4 → f x ≤ w3)
    (hf4 : ∀ x ∈ S, d4 ≤ d x → f x ≤ w4)
    (hc1 : (S.filter (fun x => d x < d2)).card ≤ b1)
    (hc12 : (S.filter (fun x => d x < d3)).card ≤ b1 + b2)
    (hc123 : (S.filter (fun x => d x < d4)).card ≤ b1 + b2 + b3)
    (hc1234 : S.card ≤ b1 + b2 + b3 + b4) :
    ∑ x ∈ S, f x ≤ (b1 : ℚ) * w1 + (b2 : ℚ) * w2 + (b3 : ℚ) * w3 + (b4 : ℚ) * w4 := by
  let S1 := S.filter (fun x => d x < d2)
  let S2 := S.filter (fun x => d2 ≤ d x ∧ d x < d3)
  let S3 := S.filter (fun x => d3 ≤ d x ∧ d x < d4)
  let S4 := S.filter (fun x => d4 ≤ d x)
  have d12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun _ h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; omega
  have hu12 : S1 ∪ S2 = S.filter (fun x => d x < d3) := by
    ext x; simp only [S1, S2, mem_union, mem_filter]; constructor
    · rintro (⟨hx, h⟩ | ⟨hx, _, h⟩) <;> exact ⟨hx, by omega⟩
    · rintro ⟨hx, h⟩; by_cases h' : d x < d2
      · exact Or.inl ⟨hx, h'⟩
      · exact Or.inr ⟨hx, by omega, h⟩
  have d123 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun _ h1 h2 => by
    rw [hu12] at h1; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; omega
  have hu123 : (S1 ∪ S2) ∪ S3 = S.filter (fun x => d x < d4) := by
    ext x; simp only [hu12, S3, mem_union, mem_filter]; constructor
    · rintro (⟨hx, h⟩ | ⟨hx, _, h⟩) <;> exact ⟨hx, by omega⟩
    · rintro ⟨hx, h⟩; by_cases h' : d x < d3
      · exact Or.inl ⟨hx, h'⟩
      · exact Or.inr ⟨hx, by omega, h⟩
  have d1234 : Disjoint ((S1 ∪ S2) ∪ S3) S4 := Finset.disjoint_left.mpr fun _ h1 h2 => by
    rw [hu123] at h1; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hu : ((S1 ∪ S2) ∪ S3) ∪ S4 = S := by
    ext x; simp only [hu123, S4, mem_union, mem_filter]; constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; by_cases h : d x < d4
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, by omega⟩
  have hpart : ∑ x ∈ S, f x = ∑ x ∈ S1, f x + ∑ x ∈ S2, f x + ∑ x ∈ S3, f x + ∑ x ∈ S4, f x := by
    conv_lhs => rw [← hu]
    rw [Finset.sum_union d1234, Finset.sum_union d123, Finset.sum_union d12]
  have hs1 : ∑ x ∈ S1, f x ≤ (S1.card : ℚ) * w1 :=
    (Finset.sum_le_sum fun x hx => hf1 x (mem_filter.mp hx).1 (mem_filter.mp hx).2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hs2 : ∑ x ∈ S2, f x ≤ (S2.card : ℚ) * w2 :=
    (Finset.sum_le_sum fun x hx => hf2 x (mem_filter.mp hx).1 (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hs3 : ∑ x ∈ S3, f x ≤ (S3.card : ℚ) * w3 :=
    (Finset.sum_le_sum fun x hx => hf3 x (mem_filter.mp hx).1 (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hs4 : ∑ x ∈ S4, f x ≤ (S4.card : ℚ) * w4 :=
    (Finset.sum_le_sum fun x hx => hf4 x (mem_filter.mp hx).1 (mem_filter.mp hx).2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hcp12 : S1.card + S2.card = (S.filter (fun x => d x < d3)).card := by
    rw [← hu12, Finset.card_union_of_disjoint d12]
  have hcp123 : S1.card + S2.card + S3.card = (S.filter (fun x => d x < d4)).card := by
    rw [← hu123, Finset.card_union_of_disjoint d123, Finset.card_union_of_disjoint d12]
  have hcp1234 : S1.card + S2.card + S3.card + S4.card = S.card := by
    rw [← Finset.card_union_of_disjoint d12, ← Finset.card_union_of_disjoint d123,
        ← Finset.card_union_of_disjoint d1234, hu]
  rw [hpart]
  refine (add_le_add (add_le_add (add_le_add hs1 hs2) hs3) hs4).trans (abel_sum_4 hw12 hw23 hw34 hw4
    (by exact_mod_cast hc1)
    (by have : S1.card + S2.card ≤ b1 + b2 := hcp12.trans_le hc12; exact_mod_cast this)
    (by have : S1.card + S2.card + S3.card ≤ b1 + b2 + b3 := hcp123.trans_le hc123; exact_mod_cast this)
    (by have : S1.card + S2.card + S3.card + S4.card ≤ b1 + b2 + b3 + b4 := hcp1234.trans_le hc1234; exact_mod_cast this))

private def stratBoundW8Q (b k a_eff s : ℕ) (isStar : Bool) : ℚ :=
  let M : ℕ := 15 * b
  let d_min := 2 * (a_eff - 1)
  let lt := 3 * (s + 1).choose 3
  if a_eff - s > lt then 0
  else
    let d_s := max d_min (s * (s - 1))
    let ln_s := lamTable a_eff d_s isStar
    let E_s := ETable a_eff d_s isStar
    let c_gen : ℚ := (M.choose s : ℚ) * (lt.choose (a_eff - s) : ℚ)
    match a_eff, s with
    | 4, 2 =>
      let c_acc : ℚ := min c_gen (ceilDivW8 (M * 60) 2 : ℚ)
      c_acc * ((E_s : ℚ) / 100000) ^ b / ((ln_s : ℚ) / 1000) ^ k +
      (1 * M.choose 2 : ℚ) * ((ETable 4 6 isStar : ℚ) / 100000) ^ b / ((lamTable 4 6 isStar : ℚ) / 1000) ^ k +
      (2 * M.choose 2 : ℚ) * ((ETable 4 8 isStar : ℚ) / 100000) ^ b / ((lamTable 4 8 isStar : ℚ) / 1000) ^ k
    | 4, 3 =>
      let c_acc : ℚ := min c_gen (ceilDivW8 (M ^ 2 * 81) 6 : ℚ)
      c_acc * ((E_s : ℚ) / 100000) ^ b / ((ln_s : ℚ) / 1000) ^ k +
      (3 * M.choose 3 : ℚ) * ((ETable 4 8 isStar : ℚ) / 100000) ^ b / ((lamTable 4 8 isStar : ℚ) / 1000) ^ k +
      (9 * M.choose 3 : ℚ) * ((ETable 4 10 isStar : ℚ) / 100000) ^ b / ((lamTable 4 10 isStar : ℚ) / 1000) ^ k
    | 5, 3 =>
      let c_acc : ℚ := min c_gen (ceilDivW8 (M ^ 2 * 1755) 6 : ℚ)
      c_acc * ((E_s : ℚ) / 100000) ^ b / ((ln_s : ℚ) / 1000) ^ k +
      (21 * M.choose 3 : ℚ) * ((ETable 5 12 isStar : ℚ) / 100000) ^ b / ((lamTable 5 12 isStar : ℚ) / 1000) ^ k +
      (15 * M.choose 3 : ℚ) * ((ETable 5 14 isStar : ℚ) / 100000) ^ b / ((lamTable 5 14 isStar : ℚ) / 1000) ^ k +
      (30 * M.choose 3 : ℚ) * ((ETable 5 16 isStar : ℚ) / 100000) ^ b / ((lamTable 5 16 isStar : ℚ) / 1000) ^ k
    | 5, 4 =>
      let c_acc : ℚ := min c_gen (ceilDivW8 (M ^ 3 * 546) 24 : ℚ)
      c_acc * ((E_s : ℚ) / 100000) ^ b / ((ln_s : ℚ) / 1000) ^ k +
      (12 * M.choose 4 : ℚ) * ((ETable 5 16 isStar : ℚ) / 100000) ^ b / ((lamTable 5 16 isStar : ℚ) / 1000) ^ k +
      (18 * M.choose 4 : ℚ) * ((ETable 5 18 isStar : ℚ) / 100000) ^ b / ((lamTable 5 18 isStar : ℚ) / 1000) ^ k
    | _, _ =>
      let cA : ℚ := min (M.choose a_eff : ℚ) c_gen
      cA * ((E_s : ℚ) / 100000) ^ b / ((ln_s : ℚ) / 1000) ^ k

private lemma card_zmod_pairs_w8_le {b k a_eff : ℕ} {isStar : Bool} [NeZero (15 * b)]
    (hb : 43 ≤ b) (hb_odd : b % 2 = 1) (_hk_lo : b - 2 ≤ k) (_hk_hi : k ≤ b)
    (hae : a_eff = 4 ∨ a_eff = 5)
    (hw_mono : ∀ d1 d2 : ℕ, (a_eff = 4 ∧ ((d1 = 6 ∧ d2 = 8) ∨ (d1 = 8 ∧ d2 = 10))) ∨
      (a_eff = 5 ∧ ((d1 = 8 ∧ d2 = 12) ∨ (d1 = 12 ∧ d2 = 14) ∨ (d1 = 14 ∧ d2 = 16) ∨ (d1 = 16 ∧ d2 = 18))) →
      ((ETable a_eff d2 isStar : ℚ) / 100000) ^ b / ((lamTable a_eff d2 isStar : ℚ) / 1000) ^ k ≤
      ((ETable a_eff d1 isStar : ℚ) / 100000) ^ b / ((lamTable a_eff d1 isStar : ℚ) / 1000) ^ k) :
    ((((univ.powersetCard a_eff) ×ˢ (univ.powersetCard k)).filter
      fun p : Finset (ZMod (15 * b)) × Finset (ZMod (15 * b)) =>
        ∀ u₁ ∈ p.1, ∀ v₁ ∈ p.2, ∀ u₂ ∈ p.1, ∀ v₂ ∈ p.2, u₁ + v₁ = u₂ + v₂ → u₁ = u₂ ∧ v₁ = v₂).card : ℚ) ≤
    (Finset.Icc 2 a_eff).sum (fun s => stratBoundW8Q b k a_eff s isStar) +
      ((if a_eff == 5 then 3 * b + if 7 ∣ 15 * b then (15 * b / 7) * 21 else 0 else 15 * b : ℕ) : ℚ) *
        ((15 * b : ℕ) : ℚ) ^ k / (k.factorial : ℚ) := by
  have hModd : Odd (15 * b) := ⟨(15 * b) / 2, by omega⟩
  have hM_ge : 645 ≤ 15 * b := by omega
  have hw_nn : ∀ ae d, (0 : ℚ) ≤ ((ETable ae d isStar : ℚ) / 100000) ^ b / ((lamTable ae d isStar : ℚ) / 1000) ^ k :=
    fun ae d => div_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) _)
      (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) _)
  let P := ((univ.powersetCard a_eff) ×ˢ (univ.powersetCard k)).filter
    fun p : Finset (ZMod (15 * b)) × Finset (ZMod (15 * b)) =>
      ∀ u₁ ∈ p.1, ∀ v₁ ∈ p.2, ∀ u₂ ∈ p.1, ∀ v₂ ∈ p.2, u₁ + v₁ = u₂ + v₂ → u₁ = u₂ ∧ v₁ = v₂
  let fib (A₀ : Finset (ZMod (15 * b))) := P.filter (fun p => p.1 = A₀)
  have hsum : P.card = ∑ A₀ ∈ univ.powersetCard a_eff, (fib A₀).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp only [mem_biUnion, fib, mem_filter, mem_powersetCard]
      exact ⟨fun hp => ⟨p.1, mem_powersetCard.mp (mem_product.mp (mem_filter.mp hp).1).1, hp, rfl⟩,
        fun ⟨_, _, hp, _⟩ => hp⟩
    · intro A₁ _ A₂ _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hfib_good : ∀ (A₀ : Finset (ZMod (15 * b))) (d0 : ℕ),
      A₀.card = a_eff →
      d0 ∈ (if a_eff = 5 then [8, 10, 12, 14, 16, 18, 20] else [6, 8, 10, 12]) →
      d0 ≤ (diffSet (15 * b) A₀).card →
      ((fib A₀).card : ℚ) ≤ ((ETable a_eff d0 isStar : ℚ) / 100000) ^ b / ((lamTable a_eff d0 isStar : ℚ) / 1000) ^ k := by
    intro A₀ d0 hAc hd0 hd
    have hcard_le : (fib A₀).card ≤ ((indepSets (polyConflictGraph (15 * b) A₀)).filter (fun I => I.card = k)).card := by
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp; rcases mem_filter.mp hp with ⟨hpP, hp1⟩
        rcases mem_filter.mp hpP with ⟨hprod, hdist⟩
        refine mem_filter.mpr ⟨?_, (mem_powersetCard.mp (mem_product.mp hprod).2).2⟩
        simp only [indepSets, mem_filter, mem_powerset, subset_univ, true_and]
        intro v₁ hv₁ v₂ hv₂ hadj
        rcases hadj with ⟨hvne, hdiff⟩
        rcases mem_image.mp hdiff with ⟨⟨u₂, u₁⟩, hu, hsub⟩
        rcases mem_product.mp (mem_filter.mp hu).1 with ⟨hu₂, hu₁⟩
        exact hvne (hdist u₁ (hp1 ▸ hu₁) v₁ hv₁ u₂ (hp1 ▸ hu₂) v₂ hv₂ (by linear_combination -hsub)).2
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm) heq
    exact (Nat.cast_le.mpr hcard_le).trans (card_indep_param_q A₀ hAc hae hd0 hd)
  have hfib_bad : ∀ A₀ : Finset (ZMod (15 * b)),
      ((fib A₀).card : ℚ) ≤ ((15 * b : ℕ) : ℚ) ^ k / (k.factorial : ℚ) := by
    intro A₀
    have hle : (fib A₀).card ≤ (15 * b).choose k := by
      calc (fib A₀).card ≤ (univ.powersetCard k : Finset (Finset (ZMod (15 * b)))).card :=
              Finset.card_le_card_of_injOn Prod.snd
                (fun p hp => (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2)
                (fun p₁ hp₁ p₂ hp₂ h => Prod.ext ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm) h)
        _ = (15 * b).choose k := by rw [Finset.card_powersetCard, Finset.card_univ, ZMod.card]
    have hmul : (fib A₀).card * k.factorial ≤ (15 * b) ^ k := by
      calc _ ≤ (15 * b).choose k * k.factorial := Nat.mul_le_mul_right _ hle
        _ = k.factorial * (15 * b).choose k := mul_comm _ _
        _ = (15 * b).descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
        _ ≤ (15 * b) ^ k := Nat.descFactorial_le_pow _ _
    exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mpr (by exact_mod_cast hmul)
  let M := 15 * b
  let isMaxS (s : ℕ) (A₀ : Finset (ZMod M)) : Prop :=
    ∃ S ⊆ A₀, S.card = s ∧ IsSidon M S ∧ ∀ y ∈ A₀ \ S, ¬ IsSidon M (insert y S)
  let G := (univ.powersetCard a_eff).filter (fun A₀ => 2 * (a_eff - 1) ≤ (diffSet M A₀).card)
  let B := (univ.powersetCard a_eff).filter (fun A₀ => (diffSet M A₀).card < 2 * (a_eff - 1))
  classical
  let stratSet (s : ℕ) := G.filter (isMaxS s)
  have hG_cov : G ⊆ (Finset.Icc 2 a_eff).biUnion stratSet := by
    intro A₀ hA₀
    have hAc : A₀.card = a_eff := (mem_powersetCard.mp (mem_filter.mp hA₀).1).2
    rcases exists_maxSidon_of_card_ge_2 hModd A₀ (by rcases hae with rfl | rfl <;> omega) with ⟨s, hs2, hsa, hS⟩
    exact mem_biUnion.mpr ⟨s, mem_Icc.mpr ⟨hs2, hAc ▸ hsa⟩, mem_filter.mpr ⟨hA₀, hS⟩⟩
  have hsum_G : ∑ A₀ ∈ G, ((fib A₀).card : ℚ) ≤
      ∑ s ∈ Finset.Icc 2 a_eff, ∑ A₀ ∈ stratSet s, ((fib A₀).card : ℚ) := by
    let fw (A₀ : Finset (ZMod M)) : ℚ := (fib A₀).card
    have hfw_nn : ∀ A₀, 0 ≤ fw A₀ := fun _ => Nat.cast_nonneg _
    calc _ ≤ ∑ A₀ ∈ (Finset.Icc 2 a_eff).biUnion stratSet, fw A₀ :=
            Finset.sum_le_sum_of_subset_of_nonneg hG_cov fun A₀ _ _ => hfw_nn A₀
      _ ≤ ∑ s ∈ Finset.Icc 2 a_eff, ∑ A₀ ∈ stratSet s, fw A₀ := by
            have hbi : ∀ (T : Finset ℕ), ∑ A₀ ∈ T.biUnion stratSet, fw A₀ ≤
                ∑ s ∈ T, ∑ A₀ ∈ stratSet s, fw A₀ := fun T => by
              induction T using Finset.induction_on with
              | empty => simp
              | @insert t U ht ih =>
                rw [Finset.biUnion_insert, Finset.sum_insert ht]
                have hu := Finset.sum_union_inter (s₁ := stratSet t) (s₂ := U.biUnion stratSet) (f := fw)
                have hnn : 0 ≤ ∑ A₀ ∈ stratSet t ∩ U.biUnion stratSet, fw A₀ :=
                  Finset.sum_nonneg fun A₀ _ => hfw_nn A₀
                linarith [ih]
            exact hbi _
  have hstratum_bound : ∀ s ∈ Finset.Icc 2 a_eff,
      ∑ A₀ ∈ stratSet s, ((fib A₀).card : ℚ) ≤ stratBoundW8Q b k a_eff s isStar := by
    intro s hs
    have hs_lo := (mem_Icc.mp hs).1; have hs_hi := (mem_Icc.mp hs).2
    have hstr_all : (stratSet s).card ≤ min (M.choose a_eff) (M.choose s * (3 * (s + 1).choose 3).choose (a_eff - s)) := by
      refine le_min ?_ ?_
      · exact (Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans_eq
          (by rw [Finset.card_powersetCard, Finset.card_univ, ZMod.card])
      · refine (Finset.card_le_card fun A₀ hA₀ => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hA₀).1).1, (mem_filter.mp hA₀).2⟩).trans
          (card_maxSidon_stratum_le hModd hs_hi)
    have hsid_d : ∀ A₀ ∈ stratSet s, max (2 * (a_eff - 1)) (s * (s - 1)) ≤ (diffSet M A₀).card := by
      intro A₀ hA₀
      refine max_le (mem_filter.mp (mem_filter.mp hA₀).1).2 ?_
      rcases (mem_filter.mp hA₀).2 with ⟨S, hSA, hSc, hSid, _⟩
      exact hSc ▸ card_diffSet_ge_of_sidon_subset hSA hSid
    have hlow : ∀ d_th s_u (dGens : List (ℕ × ℕ)),
        (a_eff - s = 1 ∨ a_eff - s = 2) → (dGens.map Prod.fst).Nodup →
        verifyStratCert s (a_eff - s) s_u dGens = true →
        ((stratSet s).filter (fun A₀ => (diffSet M A₀).card ≤ d_th)).card ≤
        ceilDivW8 (M ^ (s - 1) * s_u) s.factorial +
          ((dGens.filter (fun p => p.1 ≤ d_th)).map (fun p => p.2 * M.choose s)).sum :=
      fun d_th s_u dGens hk' hnd hcert' =>
        (Finset.card_le_card fun A₀ hA₀ => mem_filter.mpr
          ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).1,
           (mem_filter.mp (mem_filter.mp hA₀).1).2, (mem_filter.mp hA₀).2⟩).trans
          (card_maxSidon_low_diff_le hModd (by omega) hk' hs_hi dGens hnd hcert')
    rcases hae with rfl | rfl
    · have : s = 2 ∨ s = 3 ∨ s = 4 := by omega
      rcases this with rfl | rfl | rfl
      · unfold stratBoundW8Q; dsimp only
        have hlt_f : ¬ (4 - 2 > 3 * (2 + 1).choose 3) := by decide
        rw [if_neg hlt_f]
        have hmin_eq : min ((M.choose 2 : ℚ) * ((3 * (2 + 1).choose 3).choose (4 - 2) : ℚ)) (ceilDivW8 (M * 60) 2 : ℚ) =
            (ceilDivW8 (M * 60) 2 : ℚ) := by
          refine min_eq_right ?_; exact_mod_cast (show ceilDivW8 (M * 60) 2 ≤ M.choose 2 * 3 by
            unfold ceilDivW8; have h2 : 2 * M.choose 2 = M * (M - 1) := by
              have := Nat.descFactorial_eq_factorial_mul_choose M 2
              simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero, Nat.sub_zero] at this
              exact (by ring : 2 * M.choose 2 = 1 * 2 * M.choose 2).trans (this.symm.trans (by ring))
            have hM1 : M = (M - 1) + 1 := by omega
            exact Nat.div_le_of_le_mul (by
              have hle : M * 60 + 2 - 1 ≤ 3 * (M * (M - 1)) := by
                set m' := M - 1
                have hm' : 644 ≤ m' := by omega
                rw [hM1, show (m' + 1) * 60 + 2 - 1 = (m' + 1) * 60 + 1 by omega]
                nlinarith
              calc M * 60 + 2 - 1 ≤ 3 * (M * (M - 1)) := hle
                _ = 2 * (M.choose 2 * 3) := by rw [← h2]; ring))
        have hw12 := hw_mono 6 8 (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
        have hc1 : ((stratSet 2).filter (fun A₀ => (diffSet M A₀).card < 8)).card ≤ ceilDivW8 (M * 60) 2 + 1 * M.choose 2 := by
          have := hlow 7 60 [(6, 1), (8, 2)] (Or.inr rfl) (by decide) strat_cert_4_2
          refine (Finset.card_le_card fun A₀ hA₀ => mem_filter.mpr ⟨(mem_filter.mp hA₀).1, by have := (mem_filter.mp hA₀).2; omega⟩).trans
            (this.trans_eq (by simp [pow_one]))
        have hc12 : (stratSet 2).card ≤ (ceilDivW8 (M * 60) 2 + 1 * M.choose 2) + 2 * M.choose 2 := by
          have := hlow 12 60 [(6, 1), (8, 2)] (Or.inr rfl) (by decide) strat_cert_4_2
          refine (Finset.card_le_card fun A₀ hA₀ => mem_filter.mpr ⟨hA₀,
            (card_diffSet_le_mul_w8 A₀).trans (by rw [(mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2])⟩).trans
            (this.trans_eq (by simp [pow_one]; ring))
        have hst := stratum_sum_2_le (stratSet 2) (fun A₀ => (diffSet M A₀).card) (fun A₀ => ((fib A₀).card : ℚ))
          6 8 (ceilDivW8 (M * 60) 2 + 1 * M.choose 2) (2 * M.choose 2)
          (((ETable 4 6 isStar : ℚ) / 100000) ^ b / ((lamTable 4 6 isStar : ℚ) / 1000) ^ k)
          (((ETable 4 8 isStar : ℚ) / 100000) ^ b / ((lamTable 4 8 isStar : ℚ) / 1000) ^ k)
          (fun _ _ => Nat.cast_nonneg _) (fun A₀ hA₀ => le_trans (by decide) (hsid_d A₀ hA₀))
          hw12 (hw_nn 4 8)
          (fun A₀ hA₀ _ => hfib_good A₀ 6 (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2 (by simp) (le_trans (by decide) (hsid_d A₀ hA₀)))
          (fun A₀ hA₀ hd8 => hfib_good A₀ 8 (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2 (by simp) hd8)
          hc1 hc12
        rw [hmin_eq]; push_cast at hst ⊢
        simp only [show max 6 2 = 6 by decide, mul_div_assoc] at hst ⊢
        linarith
      · unfold stratBoundW8Q; dsimp only
        have hlt_f : ¬ (4 - 3 > 3 * (3 + 1).choose 3) := by decide
        rw [if_neg hlt_f]
        have hmin_eq : min ((M.choose 3 : ℚ) * ((3 * (3 + 1).choose 3).choose (4 - 3) : ℚ)) (ceilDivW8 (M ^ 2 * 81) 6 : ℚ) =
            (ceilDivW8 (M ^ 2 * 81) 6 : ℚ) := by
          refine min_eq_right ?_; exact_mod_cast (show ceilDivW8 (M ^ 2 * 81) 6 ≤ M.choose 3 * 12 by
            unfold ceilDivW8; have h3 : 6 * M.choose 3 = M * (M - 1) * (M - 2) := by
              have := Nat.descFactorial_eq_factorial_mul_choose M 3
              simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero, Nat.sub_zero] at this
              exact (by ring : 6 * M.choose 3 = 1 * 2 * 3 * M.choose 3).trans (this.symm.trans (by ring))
            have hM2 : M = (M - 2) + 2 := by omega
            have hM1 : M - 1 = (M - 2) + 1 := by omega
            exact Nat.div_le_of_le_mul (by
              have hle : M ^ 2 * 81 + 6 - 1 ≤ 12 * (M * (M - 1) * (M - 2)) := by
                have : 643 ≤ M - 2 := by omega
                rw [hM1, hM2]; set m' := M - 2
                have h0 : 81 * (m' + 2) + 5 ≤ 12 * (m' + 1) * m' := by nlinarith
                calc (m' + 2) ^ 2 * 81 + 6 - 1 ≤ (m' + 2) * (81 * (m' + 2) + 5) := by
                      rw [show (m' + 2) ^ 2 * 81 + 6 - 1 = (m' + 2) ^ 2 * 81 + 5 by omega]
                      linarith [show 5 ≤ 5 * (m' + 2) by omega,
                                show (m' + 2) * (81 * (m' + 2) + 5) = (m' + 2) ^ 2 * 81 + 5 * (m' + 2) by ring]
                  _ ≤ (m' + 2) * (12 * (m' + 1) * m') := Nat.mul_le_mul_left _ h0
                  _ = 12 * ((m' + 2) * (m' + 1) * m') := by ring
              calc M ^ 2 * 81 + 6 - 1 ≤ 12 * (M * (M - 1) * (M - 2)) := hle
                _ = 6 * (M.choose 3 * 12) := by rw [← h3]; ring))
        have hw68 := hw_mono 6 8 (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
        have hw12 := hw_mono 8 10 (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
        have hc0 : ((stratSet 3).filter (fun A₀ => (diffSet M A₀).card < 8)).card ≤ ceilDivW8 (M ^ 2 * 81) 6 := by
          have := hlow 7 81 [(8, 3), (10, 9)] (Or.inl rfl) (by decide) strat_cert_4_3
          refine (Finset.card_le_card fun A₀ hA₀ => mem_filter.mpr ⟨(mem_filter.mp hA₀).1, by have := (mem_filter.mp hA₀).2; omega⟩).trans
            (this.trans_eq (by simp [Nat.factorial]))
        have hc1 : ((stratSet 3).filter (fun A₀ => (diffSet M A₀).card < 10)).card ≤ ceilDivW8 (M ^ 2 * 81) 6 + 3 * M.choose 3 := by
          have := hlow 9 81 [(8, 3), (10, 9)] (Or.inl rfl) (by decide) strat_cert_4_3
          refine (Finset.card_le_card fun A₀ hA₀ => mem_filter.mpr ⟨(mem_filter.mp hA₀).1, by have := (mem_filter.mp hA₀).2; omega⟩).trans
            (this.trans_eq (by simp [Nat.factorial]))
        have hc12 : (stratSet 3).card ≤ (ceilDivW8 (M ^ 2 * 81) 6 + 3 * M.choose 3) + 9 * M.choose 3 := by
          have := hlow 12 81 [(8, 3), (10, 9)] (Or.inl rfl) (by decide) strat_cert_4_3
          refine (Finset.card_le_card fun A₀ hA₀ => mem_filter.mpr ⟨hA₀,
            (card_diffSet_le_mul_w8 A₀).trans (by rw [(mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2])⟩).trans
            (this.trans_eq (by simp [Nat.factorial]; ring))
        have hst3 := stratum_sum_3_le (stratSet 3) (fun A₀ => (diffSet M A₀).card) (fun A₀ => ((fib A₀).card : ℚ))
          8 10 (ceilDivW8 (M ^ 2 * 81) 6) (3 * M.choose 3) (9 * M.choose 3)
          (((ETable 4 6 isStar : ℚ) / 100000) ^ b / ((lamTable 4 6 isStar : ℚ) / 1000) ^ k)
          (((ETable 4 8 isStar : ℚ) / 100000) ^ b / ((lamTable 4 8 isStar : ℚ) / 1000) ^ k)
          (((ETable 4 10 isStar : ℚ) / 100000) ^ b / ((lamTable 4 10 isStar : ℚ) / 1000) ^ k)
          (by decide) hw68 hw12 (hw_nn 4 10)
          (fun A₀ hA₀ _ => hfib_good A₀ 6 (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2 (by simp) (le_trans (by decide) (hsid_d A₀ hA₀)))
          (fun A₀ hA₀ hd8 _ => hfib_good A₀ 8 (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2 (by simp) hd8)
          (fun A₀ hA₀ hd10 => hfib_good A₀ 10 (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2 (by simp) hd10)
          hc0 hc1 hc12
        rw [hmin_eq]; push_cast at hst3 ⊢
        simp only [show max 6 6 = 6 by decide, mul_div_assoc] at hst3 ⊢
        linarith
      · unfold stratBoundW8Q; dsimp only
        have hlt_f : ¬ (4 - 4 > 3 * (4 + 1).choose 3) := by decide
        rw [if_neg hlt_f]
        have hc : ((stratSet 4).card : ℚ) ≤ min (M.choose 4 : ℚ) ((M.choose 4 : ℚ) * ((3 * (4 + 1).choose 3).choose 0 : ℚ)) := by
          exact_mod_cast hstr_all
        calc ∑ A₀ ∈ stratSet 4, ((fib A₀).card : ℚ)
            ≤ ∑ _A₀ ∈ stratSet 4, (((ETable 4 12 isStar : ℚ) / 100000) ^ b / ((lamTable 4 12 isStar : ℚ) / 1000) ^ k) :=
                Finset.sum_le_sum fun A₀ hA₀ => hfib_good A₀ 12
                  (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2 (by simp) (le_trans (by decide) (hsid_d A₀ hA₀))
          _ = ((stratSet 4).card : ℚ) * (((ETable 4 12 isStar : ℚ) / 100000) ^ b / ((lamTable 4 12 isStar : ℚ) / 1000) ^ k) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := (mul_le_mul_of_nonneg_right hc (hw_nn 4 12)).trans_eq (by
                rw [show max (2 * (4 - 1)) (4 * (4 - 1)) = 12 by decide]; simp only [mul_div_assoc]; ring)
    · have : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · unfold stratBoundW8Q; dsimp only
        have hlt_f : ¬ (5 - 2 > 3 * (2 + 1).choose 3) := by decide
        rw [if_neg hlt_f]
        have hc : ((stratSet 2).card : ℚ) ≤ min (M.choose 5 : ℚ) ((M.choose 2 : ℚ) * ((3 * (2 + 1).choose 3).choose (5 - 2) : ℚ)) := by
          exact_mod_cast hstr_all
        calc ∑ A₀ ∈ stratSet 2, ((fib A₀).card : ℚ)
            ≤ ∑ _A₀ ∈ stratSet 2, (((ETable 5 8 isStar : ℚ) / 100000) ^ b / ((lamTable 5 8 isStar : ℚ) / 1000) ^ k) :=
                Finset.sum_le_sum fun A₀ hA₀ => hfib_good A₀ 8
                  (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2 (by simp) (le_trans (by decide) (hsid_d A₀ hA₀))
          _ = ((stratSet 2).card : ℚ) * (((ETable 5 8 isStar : ℚ) / 100000) ^ b / ((lamTable 5 8 isStar : ℚ) / 1000) ^ k) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := (mul_le_mul_of_nonneg_right hc (hw_nn 5 8)).trans_eq (by
                rw [show max (2 * (5 - 1)) (2 * (2 - 1)) = 8 by decide]; simp only [mul_div_assoc]; ring)
      · unfold stratBoundW8Q; dsimp only
        have hlt_f : ¬ (5 - 3 > 3 * (3 + 1).choose 3) := by decide
        rw [if_neg hlt_f]
        have hmin_eq : min ((M.choose 3 : ℚ) * ((3 * (3 + 1).choose 3).choose (5 - 3) : ℚ)) (ceilDivW8 (M ^ 2 * 1755) 6 : ℚ) =
            (ceilDivW8 (M ^ 2 * 1755) 6 : ℚ) := by
          refine min_eq_right ?_; exact_mod_cast (show ceilDivW8 (M ^ 2 * 1755) 6 ≤ M.choose 3 * 66 by
            unfold ceilDivW8; have h3 : 6 * M.choose 3 = M * (M - 1) * (M - 2) := by
              have := Nat.descFactorial_eq_factorial_mul_choose M 3
              simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero, Nat.sub_zero] at this
              exact (by ring : 6 * M.choose 3 = 1 * 2 * 3 * M.choose 3).trans (this.symm.trans (by ring))
            have hM2 : M = (M - 2) + 2 := by omega
            have hM1 : M - 1 = (M - 2) + 1 := by omega
            exact Nat.div_le_of_le_mul (by
              have hle : M ^ 2 * 1755 + 6 - 1 ≤ 66 * (M * (M - 1) * (M - 2)) := by
                have : 643 ≤ M - 2 := by omega
                rw [hM1, hM2]; set m' := M - 2
                have h0 : 1755 * (m' + 2) + 5 ≤ 66 * (m' + 1) * m' := by nlinarith
                calc (m' + 2) ^ 2 * 1755 + 6 - 1 ≤ (m' + 2) * (1755 * (m' + 2) + 5) := by
                      rw [show (m' + 2) ^ 2 * 1755 + 6 - 1 = (m' + 2) ^ 2 * 1755 + 5 by omega]
                      linarith [show 5 ≤ 5 * (m' + 2) by omega,
                                show (m' + 2) * (1755 * (m' + 2) + 5) = (m' + 2) ^ 2 * 1755 + 5 * (m' + 2) by ring]
                  _ ≤ (m' + 2) * (66 * (m' + 1) * m') := Nat.mul_le_mul_left _ h0
                  _ = 66 * ((m' + 2) * (m' + 1) * m') := by ring
              calc M ^ 2 * 1755 + 6 - 1 ≤ 66 * (M * (M - 1) * (M - 2)) := hle
                _ = 6 * (M.choose 3 * 66) := by rw [← h3]; ring))
        have hw8_12 := hw_mono 8 12 (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
        have hw12 := hw_mono 12 14 (Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
        have hw23 := hw_mono 14 16 (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
        have hc0 : ((stratSet 3).filter (fun A₀ => (diffSet M A₀).card < 12)).card ≤ ceilDivW8 (M ^ 2 * 1755) 6 := by
          have := hlow 11 1755 [(12, 21), (14, 15), (16, 30)] (Or.inr rfl) (by decide) strat_cert_5_3
          refine (Finset.card_le_card fun A₀ hA₀ => mem_filter.mpr ⟨(mem_filter.mp hA₀).1, by have := (mem_filter.mp hA₀).2; omega⟩).trans
            (this.trans_eq (by simp [Nat.factorial]))
        have hc1 : ((stratSet 3).filter (fun A₀ => (diffSet M A₀).card < 14)).card ≤ ceilDivW8 (M ^ 2 * 1755) 6 + 21 * M.choose 3 := by
          have := hlow 13 1755 [(12, 21), (14, 15), (16, 30)] (Or.inr rfl) (by decide) strat_cert_5_3
          refine (Finset.card_le_card fun A₀ hA₀ => mem_filter.mpr ⟨(mem_filter.mp hA₀).1, by have := (mem_filter.mp hA₀).2; omega⟩).trans
            (this.trans_eq (by simp [Nat.factorial]))
        have hc12 : ((stratSet 3).filter (fun A₀ => (diffSet M A₀).card < 16)).card ≤ ceilDivW8 (M ^ 2 * 1755) 6 + 21 * M.choose 3 + 15 * M.choose 3 := by
          have := hlow 15 1755 [(12, 21), (14, 15), (16, 30)] (Or.inr rfl) (by decide) strat_cert_5_3
          refine (Finset.card_le_card fun A₀ hA₀ => mem_filter.mpr ⟨(mem_filter.mp hA₀).1, by have := (mem_filter.mp hA₀).2; omega⟩).trans
            (this.trans_eq (by simp [Nat.factorial]; ring))
        have hc123 : (stratSet 3).card ≤ ceilDivW8 (M ^ 2 * 1755) 6 + 21 * M.choose 3 + 15 * M.choose 3 + 30 * M.choose 3 := by
          have := hlow 20 1755 [(12, 21), (14, 15), (16, 30)] (Or.inr rfl) (by decide) strat_cert_5_3
          refine (Finset.card_le_card fun A₀ hA₀ => mem_filter.mpr ⟨hA₀,
            (card_diffSet_le_mul_w8 A₀).trans (by rw [(mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2])⟩).trans
            (this.trans_eq (by simp [Nat.factorial]; ring))
        have hst4 := stratum_sum_4_le (stratSet 3) (fun A₀ => (diffSet M A₀).card) (fun A₀ => ((fib A₀).card : ℚ))
          12 14 16 (ceilDivW8 (M ^ 2 * 1755) 6) (21 * M.choose 3) (15 * M.choose 3) (30 * M.choose 3)
          (((ETable 5 8 isStar : ℚ) / 100000) ^ b / ((lamTable 5 8 isStar : ℚ) / 1000) ^ k)
          (((ETable 5 12 isStar : ℚ) / 100000) ^ b / ((lamTable 5 12 isStar : ℚ) / 1000) ^ k)
          (((ETable 5 14 isStar : ℚ) / 100000) ^ b / ((lamTable 5 14 isStar : ℚ) / 1000) ^ k)
          (((ETable 5 16 isStar : ℚ) / 100000) ^ b / ((lamTable 5 16 isStar : ℚ) / 1000) ^ k)
          (by decide) (by decide) hw8_12 hw12 hw23 (hw_nn 5 16)
          (fun A₀ hA₀ _ => hfib_good A₀ 8 (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2 (by simp) (le_trans (by decide) (hsid_d A₀ hA₀)))
          (fun A₀ hA₀ hd12 _ => hfib_good A₀ 12 (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2 (by simp) hd12)
          (fun A₀ hA₀ hd14 _ => hfib_good A₀ 14 (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2 (by simp) hd14)
          (fun A₀ hA₀ hd16 => hfib_good A₀ 16 (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2 (by simp) hd16)
          hc0 hc1 hc12 hc123
        rw [hmin_eq]; push_cast at hst4 ⊢
        simp only [show max 8 6 = 8 by decide, mul_div_assoc] at hst4 ⊢
        linarith
      · unfold stratBoundW8Q; dsimp only
        have hlt_f : ¬ (5 - 4 > 3 * (4 + 1).choose 3) := by decide
        rw [if_neg hlt_f]
        have hmin_eq : min ((M.choose 4 : ℚ) * ((3 * (4 + 1).choose 3).choose (5 - 4) : ℚ)) (ceilDivW8 (M ^ 3 * 546) 24 : ℚ) =
            (ceilDivW8 (M ^ 3 * 546) 24 : ℚ) := by
          refine min_eq_right ?_; exact_mod_cast (show ceilDivW8 (M ^ 3 * 546) 24 ≤ M.choose 4 * 30 by
            unfold ceilDivW8; have h4 : 24 * M.choose 4 = M * (M - 1) * (M - 2) * (M - 3) := by
              have := Nat.descFactorial_eq_factorial_mul_choose M 4
              simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero, Nat.sub_zero] at this
              exact (by ring : 24 * M.choose 4 = 1 * 2 * 3 * 4 * M.choose 4).trans (this.symm.trans (by ring))
            have hM3 : M = (M - 3) + 3 := by omega
            have hM2 : M - 1 = (M - 3) + 2 := by omega
            have hM1 : M - 2 = (M - 3) + 1 := by omega
            exact Nat.div_le_of_le_mul (by
              have hle : M ^ 3 * 546 + 24 - 1 ≤ 30 * (M * (M - 1) * (M - 2) * (M - 3)) := by
                have hgt : 642 ≤ M - 3 := by omega
                rw [hM1, hM2, hM3]; set m' := M - 3
                have hsq : (m' + 3) ^ 2 ≤ 2 * ((m' + 2) * (m' + 1)) := by nlinarith
                have hlin : 547 ≤ 15 * m' := by omega
                have h0 : 546 * (m' + 3) ^ 2 + 23 ≤ 30 * ((m' + 2) * (m' + 1) * m') := by
                  have h23 : 23 ≤ (m' + 3) ^ 2 := by nlinarith
                  calc 546 * (m' + 3) ^ 2 + 23 ≤ 547 * (m' + 3) ^ 2 := by linarith
                    _ ≤ (15 * m') * (2 * ((m' + 2) * (m' + 1))) := Nat.mul_le_mul hlin hsq
                    _ = 30 * ((m' + 2) * (m' + 1) * m') := by ring
                calc (m' + 3) ^ 3 * 546 + 24 - 1 ≤ (m' + 3) * (546 * (m' + 3) ^ 2 + 23) := by
                      rw [show (m' + 3) ^ 3 * 546 + 24 - 1 = (m' + 3) ^ 3 * 546 + 23 by omega]
                      linarith [show 23 ≤ 23 * (m' + 3) by omega,
                                show (m' + 3) * (546 * (m' + 3) ^ 2 + 23) = (m' + 3) ^ 3 * 546 + 23 * (m' + 3) by ring]
                  _ ≤ (m' + 3) * (30 * ((m' + 2) * (m' + 1) * m')) := Nat.mul_le_mul_left _ h0
                  _ = 30 * ((m' + 3) * (m' + 2) * (m' + 1) * m') := by ring
              calc M ^ 3 * 546 + 24 - 1 ≤ 30 * (M * (M - 1) * (M - 2) * (M - 3)) := hle
                _ = 24 * (M.choose 4 * 30) := by rw [← h4]; ring))
        have hw12 := hw_mono 16 18 (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩)
        have hc0 : ((stratSet 4).filter (fun A₀ => (diffSet M A₀).card < 16)).card ≤ ceilDivW8 (M ^ 3 * 546) 24 := by
          have := hlow 15 546 [(16, 12), (18, 18)] (Or.inl rfl) (by decide) strat_cert_5_4
          refine (Finset.card_le_card fun A₀ hA₀ => mem_filter.mpr ⟨(mem_filter.mp hA₀).1, by have := (mem_filter.mp hA₀).2; omega⟩).trans
            (this.trans_eq (by simp [Nat.factorial]))
        have hc1 : ((stratSet 4).filter (fun A₀ => (diffSet M A₀).card < 18)).card ≤ ceilDivW8 (M ^ 3 * 546) 24 + 12 * M.choose 4 := by
          have := hlow 17 546 [(16, 12), (18, 18)] (Or.inl rfl) (by decide) strat_cert_5_4
          refine (Finset.card_le_card fun A₀ hA₀ => mem_filter.mpr ⟨(mem_filter.mp hA₀).1, by have := (mem_filter.mp hA₀).2; omega⟩).trans
            (this.trans_eq (by simp [Nat.factorial]))
        have hc12 : (stratSet 4).card ≤ ceilDivW8 (M ^ 3 * 546) 24 + 12 * M.choose 4 + 18 * M.choose 4 := by
          have := hlow 20 546 [(16, 12), (18, 18)] (Or.inl rfl) (by decide) strat_cert_5_4
          refine (Finset.card_le_card fun A₀ hA₀ => mem_filter.mpr ⟨hA₀,
            (card_diffSet_le_mul_w8 A₀).trans (by rw [(mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2])⟩).trans
            (this.trans_eq (by simp [Nat.factorial]; ring))
        rw [hmin_eq]
        -- Same exact 3-bucket split: d < 16 (wt 12), 16 ≤ d < 18 (wt 16), d ≥ 18 (wt 18)
        have hst3 := stratum_sum_3_le (stratSet 4) (fun A₀ => (diffSet M A₀).card) (fun A₀ => ((fib A₀).card : ℚ))
          16 18 (ceilDivW8 (M ^ 3 * 546) 24) (12 * M.choose 4) (18 * M.choose 4)
          (((ETable 5 12 isStar : ℚ) / 100000) ^ b / ((lamTable 5 12 isStar : ℚ) / 1000) ^ k)
          (((ETable 5 16 isStar : ℚ) / 100000) ^ b / ((lamTable 5 16 isStar : ℚ) / 1000) ^ k)
          (((ETable 5 18 isStar : ℚ) / 100000) ^ b / ((lamTable 5 18 isStar : ℚ) / 1000) ^ k)
          (by decide)
          ((hw_mono 14 16 (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)).trans (hw_mono 12 14 (Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)))
          hw12 (hw_nn 5 18)
          (fun A₀ hA₀ _ => hfib_good A₀ 12 (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2 (by simp) (le_trans (by decide) (hsid_d A₀ hA₀)))
          (fun A₀ hA₀ hd16 _ => hfib_good A₀ 16 (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2 (by simp) hd16)
          (fun A₀ hA₀ hd18 => hfib_good A₀ 18 (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2 (by simp) hd18)
          hc0 hc1 hc12
        push_cast at hst3 ⊢
        simp only [show max 8 12 = 12 by decide, mul_div_assoc] at hst3 ⊢
        linarith
      · unfold stratBoundW8Q; dsimp only
        have hlt_f : ¬ (5 - 5 > 3 * (5 + 1).choose 3) := by decide
        rw [if_neg hlt_f]
        have hc : ((stratSet 5).card : ℚ) ≤ min (M.choose 5 : ℚ) ((M.choose 5 : ℚ) * ((3 * (5 + 1).choose 3).choose 0 : ℚ)) := by
          exact_mod_cast hstr_all
        calc ∑ A₀ ∈ stratSet 5, ((fib A₀).card : ℚ)
            ≤ ∑ _A₀ ∈ stratSet 5, (((ETable 5 20 isStar : ℚ) / 100000) ^ b / ((lamTable 5 20 isStar : ℚ) / 1000) ^ k) :=
                Finset.sum_le_sum fun A₀ hA₀ => hfib_good A₀ 20
                  (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hA₀).1).1).2 (by simp) (le_trans (by decide) (hsid_d A₀ hA₀))
          _ = ((stratSet 5).card : ℚ) * (((ETable 5 20 isStar : ℚ) / 100000) ^ b / ((lamTable 5 20 isStar : ℚ) / 1000) ^ k) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := (mul_le_mul_of_nonneg_right hc (hw_nn 5 20)).trans_eq (by
                rw [show max (2 * (5 - 1)) (5 * (5 - 1)) = 20 by decide]; simp only [mul_div_assoc]; ring)
  -- Combine `hsum_G` and `hsum_B`
  have hpart : ∑ A₀ ∈ univ.powersetCard a_eff, ((fib A₀).card : ℚ) =
      ∑ A₀ ∈ G, ((fib A₀).card : ℚ) + ∑ A₀ ∈ B, ((fib A₀).card : ℚ) := by
    have := (Finset.sum_filter_add_sum_filter_not (univ.powersetCard a_eff)
      (fun A₀ : Finset (ZMod (15 * b)) => 2 * (a_eff - 1) ≤ (diffSet (15 * b) A₀).card)
      (fun A₀ => ((fib A₀).card : ℚ))).symm
    have hBeq : (univ.powersetCard a_eff).filter (fun A₀ : Finset (ZMod (15 * b)) => ¬ 2 * (a_eff - 1) ≤ (diffSet (15 * b) A₀).card) = B := by
      ext A₀; simp only [B, M, mem_filter, not_le]
    rw [this, hBeq]
  have hbad_le : B.card ≤ (if a_eff == 5 then 3 * b + if 7 ∣ 15 * b then (15 * b / 7) * 21 else 0 else 15 * b) := by
    rcases hae with rfl | rfl
    · simpa [B] using card_badA4_le_w8 hModd ⟨3 * b, by ring⟩
    · have := card_badA5_le_w8 (M := 15 * b) hModd
      have hdiv : 15 * b / 5 = 3 * b := by omega
      rw [hdiv] at this; simpa [B] using this
  have hsum_B : ∑ A₀ ∈ B, ((fib A₀).card : ℚ) ≤
      ((if a_eff == 5 then 3 * b + if 7 ∣ 15 * b then (15 * b / 7) * 21 else 0 else 15 * b : ℕ) : ℚ) *
        ((15 * b : ℕ) : ℚ) ^ k / (k.factorial : ℚ) := by
    calc _ ≤ ∑ _A₀ ∈ B, (((15 * b : ℕ) : ℚ) ^ k / (k.factorial : ℚ)) :=
            Finset.sum_le_sum fun A₀ _ => hfib_bad A₀
      _ = (B.card : ℚ) * (((15 * b : ℕ) : ℚ) ^ k / (k.factorial : ℚ)) := by simp
      _ ≤ _ := by
            have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbad_le) (by positivity : (0 : ℚ) ≤ ((15 * b : ℕ) : ℚ) ^ k / (k.factorial : ℚ))
            linarith [show ((if a_eff == 5 then 3 * b + if 7 ∣ 15 * b then (15 * b / 7) * 21 else 0 else 15 * b : ℕ) : ℚ) *
              (((15 * b : ℕ) : ℚ) ^ k / (k.factorial : ℚ)) =
              ((if a_eff == 5 then 3 * b + if 7 ∣ 15 * b then (15 * b / 7) * 21 else 0 else 15 * b : ℕ) : ℚ) *
              ((15 * b : ℕ) : ℚ) ^ k / (k.factorial : ℚ) by ring]
  change (P.card : ℚ) ≤ _
  rw [hsum, Nat.cast_sum, hpart]
  exact add_le_add (hsum_G.trans (Finset.sum_le_sum hstratum_bound)) hsum_B

private lemma check_hw_mono_b {b k : ℕ} (isStar : Bool) (ae : ℕ)
    (h : ae = 4 ∨ ae = 5)
    (hchk : ((if ae == 4 then [(6, 8), (8, 10)] else [(8, 12), (12, 14), (14, 16), (16, 18)]).all
      fun p => decide (((ETable ae p.2 isStar : ℚ) / 100000) ^ b / ((lamTable ae p.2 isStar : ℚ) / 1000) ^ k ≤
        ((ETable ae p.1 isStar : ℚ) / 100000) ^ b / ((lamTable ae p.1 isStar : ℚ) / 1000) ^ k)) = true) :
    ∀ d1 d2 : ℕ, (ae = 4 ∧ ((d1 = 6 ∧ d2 = 8) ∨ (d1 = 8 ∧ d2 = 10))) ∨
      (ae = 5 ∧ ((d1 = 8 ∧ d2 = 12) ∨ (d1 = 12 ∧ d2 = 14) ∨ (d1 = 14 ∧ d2 = 16) ∨ (d1 = 16 ∧ d2 = 18))) →
      ((ETable ae d2 isStar : ℚ) / 100000) ^ b / ((lamTable ae d2 isStar : ℚ) / 1000) ^ k ≤
      ((ETable ae d1 isStar : ℚ) / 100000) ^ b / ((lamTable ae d1 isStar : ℚ) / 1000) ^ k := by
  intro d1 d2 hd
  rcases h with rfl | rfl
  · rcases hd with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h45, _⟩
    · simpa using List.all_eq_true.mp hchk (6, 8) (by decide)
    · simpa using List.all_eq_true.mp hchk (8, 10) (by decide)
    · omega
  · rcases hd with ⟨h45, _⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · omega
    · simpa using List.all_eq_true.mp hchk (8, 12) (by decide)
    · simpa using List.all_eq_true.mp hchk (12, 14) (by decide)
    · simpa using List.all_eq_true.mp hchk (14, 16) (by decide)
    · simpa using List.all_eq_true.mp hchk (16, 18) (by decide)

private lemma hw_mono_all_b (b : ℕ) (hb : b ∈ [43, 45, 47, 49, 51, 53, 55, 57])
    (k : ℕ) (hk : k ∈ [b, b - 1, b - 2]) (isStar : Bool) (ae : ℕ) (hae : ae = 4 ∨ ae = 5) :
    ∀ d1 d2 : ℕ, (ae = 4 ∧ ((d1 = 6 ∧ d2 = 8) ∨ (d1 = 8 ∧ d2 = 10))) ∨
      (ae = 5 ∧ ((d1 = 8 ∧ d2 = 12) ∨ (d1 = 12 ∧ d2 = 14) ∨ (d1 = 14 ∧ d2 = 16) ∨ (d1 = 16 ∧ d2 = 18))) →
      ((ETable ae d2 isStar : ℚ) / 100000) ^ b / ((lamTable ae d2 isStar : ℚ) / 1000) ^ k ≤
      ((ETable ae d1 isStar : ℚ) / 100000) ^ b / ((lamTable ae d1 isStar : ℚ) / 1000) ^ k := by
  have hall : ([43, 45, 47, 49, 51, 53, 55, 57].all fun b' =>
      [b', b' - 1, b' - 2].all fun k' =>
      [false, true].all fun st =>
      [4, 5].all fun a' =>
      (if a' == 4 then [(6, 8), (8, 10)] else [(8, 12), (12, 14), (14, 16), (16, 18)]).all fun p =>
        decide (((ETable a' p.2 st : ℚ) / 100000) ^ b' / ((lamTable a' p.2 st : ℚ) / 1000) ^ k' ≤
          ((ETable a' p.1 st : ℚ) / 100000) ^ b' / ((lamTable a' p.1 st : ℚ) / 1000) ^ k')) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hall b hb
  have h2 := List.all_eq_true.mp h1 k hk
  have h3 := List.all_eq_true.mp h2 isStar (by cases isStar <;> decide)
  have h4 := List.all_eq_true.mp h3 ae (by rcases hae with rfl | rfl <;> decide)
  exact check_hw_mono_b isStar ae hae h4

private lemma card_validBipartitePairs_w8_le {b k : ℕ} (hb : 43 ≤ b) (hb_odd : b % 2 = 1)
    (hb_mem : b ∈ [43, 45, 47, 49, 51, 53, 55, 57])
    (hk_mem : k ∈ [b, b - 1]) (isStar : Bool) :
    ((validBipartitePairs (15 * b) (by omega) k).card : ℚ) ≤ pairBoundW8Q b k isStar := by
  have : NeZero (15 * b) := ⟨by omega⟩
  have hM : 1 ≤ 15 * b := by omega
  have hModd_mod : (15 * b) % 2 = 1 := by omega
  let infV : Fin (15 * b + 1) := ⟨15 * b, by omega⟩
  let toZ (u : Fin (15 * b + 1)) : ZMod (15 * b) := (u.val : ZMod (15 * b))
  have htoZ_inj : ∀ u v : Fin (15 * b + 1), u ≠ infV → v ≠ infV → toZ u = toZ v → u = v := by
    intro u v hu hv heq
    have hu' : u.val < 15 * b := by have := u.isLt; have : u.val ≠ 15 * b := fun e => hu (Fin.ext e); omega
    have hv' : v.val < 15 * b := by have := v.isLt; have : v.val ≠ 15 * b := fun e => hv (Fin.ext e); omega
    have hval := congrArg ZMod.val heq
    simp only [toZ, ZMod.val_natCast, Nat.mod_eq_of_lt hu', Nat.mod_eq_of_lt hv'] at hval
    exact Fin.ext hval
  let VP := validBipartitePairs (15 * b) hM k
  let C1 := VP.filter (fun p => infV ∉ p.1 ∧ infV ∉ p.2)
  let C2 := VP.filter (fun p => infV ∈ p.1)
  let C3 := VP.filter (fun p => infV ∈ p.2)
  have hcov : VP ⊆ C1 ∪ C2 ∪ C3 := fun p hp => by
    by_cases h1 : infV ∈ p.1
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp, h1⟩))
    · by_cases h2 : infV ∈ p.2
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, h2⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp, h1, h2⟩))
  have hle_sum : VP.card ≤ C1.card + C2.card + C3.card :=
    (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  let zp (a_eff k_eff : ℕ) := ((univ.powersetCard a_eff) ×ˢ (univ.powersetCard k_eff)).filter
    fun p : Finset (ZMod (15 * b)) × Finset (ZMod (15 * b)) =>
      ∀ u₁ ∈ p.1, ∀ v₁ ∈ p.2, ∀ u₂ ∈ p.1, ∀ v₂ ∈ p.2, u₁ + v₁ = u₂ + v₂ → u₁ = u₂ ∧ v₁ = v₂
  have map_le : ∀ (S : Finset (Finset (Fin (15 * b + 1)) × Finset (Fin (15 * b + 1))))
      (a_eff k_eff : ℕ) (del1 del2 : Bool),
      S ⊆ VP →
      (∀ p ∈ S, (if del1 then infV ∈ p.1 else infV ∉ p.1)) →
      (∀ p ∈ S, (if del2 then infV ∈ p.2 else infV ∉ p.2)) →
      a_eff = (if del1 then 4 else 5) → k_eff = (if del2 then k - 1 else k) →
      S.card ≤ (zp a_eff k_eff).card := by
    intro S a_eff k_eff del1 del2 hS h1 h2 ha_eq hk_eq
    refine Finset.card_le_card_of_injOn (fun p => ((p.1.erase infV).image toZ, (p.2.erase infV).image toZ)) ?_ ?_
    · intro p hp
      rcases mem_filter.mp (hS hp) with ⟨hprod, _, hdist⟩
      have hAc : p.1.card = 5 := (mem_powersetCard.mp (mem_product.mp hprod).1).2
      have hBc : p.2.card = k := (mem_powersetCard.mp (mem_product.mp hprod).2).2
      have hcard1 : ((p.1.erase infV).image toZ).card = a_eff := by
        rw [Finset.card_image_of_injOn (fun u hu v hv => htoZ_inj u v (mem_erase.mp hu).1 (mem_erase.mp hv).1)]
        cases del1
        · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ha_eq; rw [Finset.erase_eq_of_notMem (h1 p hp), hAc, ha_eq]
        · simp only [↓reduceIte] at h1 ha_eq; rw [Finset.card_erase_of_mem (h1 p hp), hAc, ha_eq]
      have hcard2 : ((p.2.erase infV).image toZ).card = k_eff := by
        rw [Finset.card_image_of_injOn (fun u hu v hv => htoZ_inj u v (mem_erase.mp hu).1 (mem_erase.mp hv).1)]
        cases del2
        · simp only [Bool.false_eq_true, ↓reduceIte] at h2 hk_eq; rw [Finset.erase_eq_of_notMem (h2 p hp), hBc, hk_eq]
        · simp only [↓reduceIte] at h2 hk_eq; rw [Finset.card_erase_of_mem (h2 p hp), hBc, hk_eq]
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard1⟩,
        mem_powersetCard.mpr ⟨subset_univ _, hcard2⟩⟩, ?_⟩
      intro z₁ hz₁ w₁ hw₁ z₂ hz₂ w₂ hw₂ heq
      rcases mem_image.mp hz₁ with ⟨u₁, hu₁, rfl⟩; rcases mem_image.mp hw₁ with ⟨v₁, hv₁, rfl⟩
      rcases mem_image.mp hz₂ with ⟨u₂, hu₂, rfl⟩; rcases mem_image.mp hw₂ with ⟨v₂, hv₂, rfl⟩
      have hlt : ∀ x : Fin (15 * b + 1), x ≠ infV → x.val < 15 * b := fun x hx => by
        have := x.isLt; have : x.val ≠ 15 * b := fun e => hx (Fin.ext e); omega
      obtain ⟨hu_eq, hv_eq⟩ := hdist u₁ (mem_of_mem_erase hu₁) v₁ (mem_of_mem_erase hv₁)
        u₂ (mem_of_mem_erase hu₂) v₂ (mem_of_mem_erase hv₂)
        ((polyFacIdx_eq_iff_zmod_w8 hM hModd_mod (hlt _ (mem_erase.mp hu₁).1) (hlt _ (mem_erase.mp hu₂).1)
          (hlt _ (mem_erase.mp hv₁).1) (hlt _ (mem_erase.mp hv₂).1)).mpr heq)
      exact ⟨congrArg toZ hu_eq, congrArg toZ hv_eq⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have he_eq : ∀ s₁ s₂ : Finset (Fin (15 * b + 1)),
          (s₁.erase infV).image toZ = (s₂.erase infV).image toZ → s₁.erase infV = s₂.erase infV := fun s₁ s₂ h => by
        ext x; constructor
        · intro hx; rcases mem_image.mp (h ▸ mem_image.mpr ⟨x, hx, rfl⟩) with ⟨y, hy, hyx⟩
          exact (htoZ_inj x y (mem_erase.mp hx).1 (mem_erase.mp hy).1 hyx.symm) ▸ hy
        · intro hx; rcases mem_image.mp (h.symm ▸ mem_image.mpr ⟨x, hx, rfl⟩) with ⟨y, hy, hyx⟩
          exact (htoZ_inj x y (mem_erase.mp hx).1 (mem_erase.mp hy).1 hyx.symm) ▸ hy
      have rest : ∀ (s₁ s₂ : Finset (Fin (15 * b + 1))) (del : Bool),
          (if del then infV ∈ s₁ else infV ∉ s₁) →
          (if del then infV ∈ s₂ else infV ∉ s₂) →
          s₁.erase infV = s₂.erase infV → s₁ = s₂ := fun s₁ s₂ del hd1 hd2 h => by
        cases del
        · simp only [Bool.false_eq_true, ↓reduceIte] at hd1 hd2; rwa [Finset.erase_eq_of_notMem hd1, Finset.erase_eq_of_notMem hd2] at h
        · simp only [↓reduceIte] at hd1 hd2; rw [← Finset.insert_erase hd1, ← Finset.insert_erase hd2, h]
      exact Prod.ext (rest p₁.1 p₂.1 del1 (h1 p₁ hp₁) (h1 p₂ hp₂) (he_eq p₁.1 p₂.1 (congrArg Prod.fst heq)))
        (rest p₁.2 p₂.2 del2 (h2 p₁ hp₁) (h2 p₂ hp₂) (he_eq p₁.2 p₂.2 (congrArg Prod.snd heq)))
  have hk_mem' : k = b ∨ k = b - 1 := by simpa using hk_mem
  have hk_lo : b - 2 ≤ k := by rcases hk_mem' with rfl | rfl <;> omega
  have hk_hi : k ≤ b := by rcases hk_mem' with rfl | rfl <;> omega
  have hk_in3 : k ∈ [b, b - 1, b - 2] := by rcases hk_mem' with hk_eq | hk_eq <;> simp [hk_eq]
  have hkm1_in3 : k - 1 ∈ [b, b - 1, b - 2] := by rcases hk_mem' with hk_eq | hk_eq <;> simp [hk_eq, show b - 1 - 1 = b - 2 by omega]
  have hC1 : (C1.card : ℚ) ≤ _ :=
    (Nat.cast_le.mpr (map_le C1 5 k false false (Finset.filter_subset _ _) (fun p hp => (mem_filter.mp hp).2.1) (fun p hp => (mem_filter.mp hp).2.2) rfl rfl)).trans
      (card_zmod_pairs_w8_le hb hb_odd hk_lo hk_hi (Or.inr rfl) (hw_mono_all_b b hb_mem k hk_in3 isStar 5 (Or.inr rfl)))
  have hC2 : (C2.card : ℚ) ≤ _ :=
    (Nat.cast_le.mpr (map_le C2 4 k true false (Finset.filter_subset _ _) (fun p hp => (mem_filter.mp hp).2)
      (fun p hp h => Finset.disjoint_left.mp (mem_filter.mp (mem_filter.mp hp).1).2.1 (mem_filter.mp hp).2 h) rfl rfl)).trans
      (card_zmod_pairs_w8_le hb hb_odd hk_lo hk_hi (Or.inl rfl) (hw_mono_all_b b hb_mem k hk_in3 isStar 4 (Or.inl rfl)))
  have hC3 : (C3.card : ℚ) ≤ _ :=
    (Nat.cast_le.mpr (map_le C3 5 (k - 1) false true (Finset.filter_subset _ _)
      (fun p hp h => Finset.disjoint_left.mp (mem_filter.mp (mem_filter.mp hp).1).2.1 h (mem_filter.mp hp).2)
      (fun p hp => (mem_filter.mp hp).2) rfl rfl)).trans
      (card_zmod_pairs_w8_le hb hb_odd (by omega) (by omega) (Or.inr rfl) (hw_mono_all_b b hb_mem (k - 1) hkm1_in3 isStar 5 (Or.inr rfl)))
  have htot : (VP.card : ℚ) ≤ (C1.card : ℚ) + (C2.card : ℚ) + (C3.card : ℚ) := by exact_mod_cast hle_sum
  exact htot.trans (add_le_add (add_le_add hC1 hC2) hC3)

open Classical in
private lemma card_IdistFac_graphKab_w8_le {b : ℕ} (hb : 1 ≤ b) :
    (IdistFac (by omega : 1 ≤ 5 * b) (by decide : 1 ≤ 3) (graphKab 5 b)).card ≤
    Nat.factorial 5 * Nat.factorial b * (validBipartitePairs (3 * (5 * b)) (by omega) b).card := by
  have hm : 1 ≤ 5 * b := by omega
  have hr : 1 ≤ 3 := by decide
  have hM : 1 ≤ 3 * (5 * b) := by omega
  let A_of (f : Fin (5 + b) → Fin (3 * (5 * b) + 1)) := (univ.filter (fun i : Fin (5 + b) => i.val < 5)).image f
  let B_of (f : Fin (5 + b) → Fin (3 * (5 * b) + 1)) := (univ.filter (fun i : Fin (5 + b) => 5 ≤ i.val)).image f
  let I := IdistFac hm hr (graphKab 5 b)
  let VP := validBipartitePairs (3 * (5 * b)) hM b
  have hL5_c : (univ.filter (fun i : Fin (5 + b) => i.val < 5)).card = 5 := by
    refine Eq.trans ?_ (by simp : (univ : Finset (Fin 5)).card = 5)
    exact Finset.card_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
  have hRb_c : (univ.filter (fun i : Fin (5 + b) => 5 ≤ i.val)).card = b := by
    refine Eq.trans ?_ (by simp : (univ : Finset (Fin b)).card = b)
    exact Finset.card_bij (fun i hi => ⟨i.val - 5, by have := (mem_filter.mp hi).2; have := i.isLt; omega⟩)
      (fun _ _ => mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h => Fin.ext (by have := congrArg Fin.val h; have := (mem_filter.mp hi₁).2; have := (mem_filter.mp hi₂).2; dsimp at *; omega))
      (fun j _ => ⟨⟨5 + j.val, by have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
  have hmem_VP : ∀ f ∈ I, (A_of f, B_of f) ∈ VP := by
    intro f hf; rcases (mem_filter.mp hf).2 with ⟨hinj, hdist⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, (Finset.card_image_of_injective _ hinj).trans hL5_c⟩,
      mem_powersetCard.mpr ⟨subset_univ _, (Finset.card_image_of_injective _ hinj).trans hRb_c⟩⟩,
      Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases mem_image.mp h1 with ⟨i, hi, rfl⟩; rcases mem_image.mp h2 with ⟨j, hj, hij⟩
        have := congrArg Fin.val (hinj hij); have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2; omega,
      fun u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ hfac => by
        rcases mem_image.mp hu₁ with ⟨i₁, hi₁, rfl⟩; rcases mem_image.mp hv₁ with ⟨j₁, hj₁, rfl⟩
        rcases mem_image.mp hu₂ with ⟨i₂, hi₂, rfl⟩; rcases mem_image.mp hv₂ with ⟨j₂, hj₂, rfl⟩
        have h1 : (graphKab 5 b).Adj i₁ j₁ := by change (i₁.val < 5) ≠ (j₁.val < 5); simp [(mem_filter.mp hi₁).2, show ¬ j₁.val < 5 by have := (mem_filter.mp hj₁).2; omega]
        have h2 : (graphKab 5 b).Adj i₂ j₂ := by change (i₂.val < 5) ≠ (j₂.val < 5); simp [(mem_filter.mp hi₂).2, show ¬ j₂.val < 5 by have := (mem_filter.mp hj₂).2; omega]
        rcases Sym2.eq_iff.mp (hdist i₁ j₁ i₂ j₂ h1 h2 hfac) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exfalso; have := (mem_filter.mp hi₁).2; have := (mem_filter.mp hj₂).2; omega⟩
  have hfib_le : ∀ p ∈ VP, (I.filter (fun f => (A_of f, B_of f) = p)).card ≤ Nat.factorial 5 * Nat.factorial b := by
    intro ⟨A, B⟩ hAB
    have hAc : A.card = 5 := (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hAB).1).1).2
    have hBc : B.card = b := (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hAB).1).2).2
    let L5 := univ.filter (fun i : Fin (5 + b) => i.val < 5)
    let Rb := univ.filter (fun i : Fin (5 + b) => 5 ≤ i.val)
    let eL : L5 ≃ A := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hL5_c, Fintype.card_coe, hAc])
    let eR : Rb ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hRb_c, Fintype.card_coe, hBc])
    let mkF (pq : (L5 ≃ A) × (Rb ≃ B)) (i : Fin (5 + b)) : Fin (3 * (5 * b) + 1) :=
      if hi : i.val < 5 then (pq.1 ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩).val
      else (pq.2 ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩).val
    have hsub : I.filter (fun f => (A_of f, B_of f) = (A, B)) ⊆ (univ : Finset ((L5 ≃ A) × (Rb ≃ B))).image mkF := by
      intro f hf; rcases mem_filter.mp hf with ⟨hfI, hfp⟩
      have hinj := (mem_filter.mp hfI).2.1
      have hA_eq : A_of f = A := congrArg Prod.fst hfp
      have hB_eq : B_of f = B := congrArg Prod.snd hfp
      let fL : L5 → A := fun i => ⟨f i.val, hA_eq ▸ mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
      let fR : Rb → B := fun i => ⟨f i.val, hB_eq ▸ mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
      refine mem_image.mpr ⟨(Equiv.ofBijective fL ((Fintype.bijective_iff_injective_and_card fL).mpr
          ⟨fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h)), by rw [Fintype.card_coe, hL5_c, Fintype.card_coe, hAc]⟩),
        Equiv.ofBijective fR ((Fintype.bijective_iff_injective_and_card fR).mpr
          ⟨fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h)), by rw [Fintype.card_coe, hRb_c, Fintype.card_coe, hBc]⟩)), mem_univ _, ?_⟩
      funext i; dsimp [mkF, fL, fR]; split_ifs <;> rfl
    calc _ ≤ (univ : Finset ((L5 ≃ A) × (Rb ≃ B))).card := (Finset.card_le_card hsub).trans Finset.card_image_le
      _ = Fintype.card (L5 ≃ A) * Fintype.card (Rb ≃ B) := by rw [Finset.card_univ, Fintype.card_prod]
      _ = Nat.factorial 5 * Nat.factorial b := by rw [Fintype.card_equiv eL, Fintype.card_equiv eR]; simp only [Fintype.card_coe]; rw [hL5_c, hRb_c]
  have hpart : I.card = ∑ p ∈ VP, (I.filter (fun f => (A_of f, B_of f) = p)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext f; simp only [mem_biUnion, mem_filter]
      exact ⟨fun hf => ⟨(A_of f, B_of f), hmem_VP f hf, hf, rfl⟩, fun ⟨_, _, hf, _⟩ => hf⟩
    · intro p₁ _ p₂ _ hne; exact Finset.disjoint_left.mpr fun f h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hpart]; calc _ ≤ ∑ _p ∈ VP, (Nat.factorial 5 * Nat.factorial b) := Finset.sum_le_sum hfib_le
    _ = Nat.factorial 5 * Nat.factorial b * VP.card := by simp [mul_comm]

open Classical in
private lemma card_IdistFac_graphKabContract_w8_le {b : ℕ} (hb : 2 ≤ b) :
    (IdistFac (by omega : 1 ≤ 5 * b) (by decide : 1 ≤ 3) (graphKabContract 5 b)).card ≤
    Nat.factorial 5 * Nat.factorial (b - 1) * (validBipartitePairs (3 * (5 * b)) (by omega) (b - 1)).card := by
  have hm : 1 ≤ 5 * b := by omega
  have hr : 1 ≤ 3 := by decide
  have hM : 1 ≤ 3 * (5 * b) := by omega
  let A_of (f : Fin (5 + b - 1) → Fin (3 * (5 * b) + 1)) := (univ.filter (fun i : Fin (5 + b - 1) => i.val < 5)).image f
  let B_of (f : Fin (5 + b - 1) → Fin (3 * (5 * b) + 1)) := (univ.filter (fun i : Fin (5 + b - 1) => 5 ≤ i.val)).image f
  let I := IdistFac hm hr (graphKabContract 5 b)
  let VP := validBipartitePairs (3 * (5 * b)) hM (b - 1)
  have hL5_c : (univ.filter (fun i : Fin (5 + b - 1) => i.val < 5)).card = 5 := by
    refine Eq.trans ?_ (by simp : (univ : Finset (Fin 5)).card = 5)
    exact Finset.card_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
  have hRb_c : (univ.filter (fun i : Fin (5 + b - 1) => 5 ≤ i.val)).card = b - 1 := by
    refine Eq.trans ?_ (by simp : (univ : Finset (Fin (b - 1))).card = b - 1)
    exact Finset.card_bij (fun i hi => ⟨i.val - 5, by have := (mem_filter.mp hi).2; have := i.isLt; omega⟩)
      (fun _ _ => mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h => Fin.ext (by have := congrArg Fin.val h; have := (mem_filter.mp hi₁).2; have := (mem_filter.mp hi₂).2; dsimp at *; omega))
      (fun j _ => ⟨⟨5 + j.val, by have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
  have hmem_VP : ∀ f ∈ I, (A_of f, B_of f) ∈ VP := by
    intro f hf; rcases (mem_filter.mp hf).2 with ⟨hinj, hdist⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, (Finset.card_image_of_injective _ hinj).trans hL5_c⟩,
      mem_powersetCard.mpr ⟨subset_univ _, (Finset.card_image_of_injective _ hinj).trans hRb_c⟩⟩,
      Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases mem_image.mp h1 with ⟨i, hi, rfl⟩; rcases mem_image.mp h2 with ⟨j, hj, hij⟩
        have := congrArg Fin.val (hinj hij); have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2; omega,
      fun u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ hfac => by
        rcases mem_image.mp hu₁ with ⟨i₁, hi₁, rfl⟩; rcases mem_image.mp hv₁ with ⟨j₁, hj₁, rfl⟩
        rcases mem_image.mp hu₂ with ⟨i₂, hi₂, rfl⟩; rcases mem_image.mp hv₂ with ⟨j₂, hj₂, rfl⟩
        have h1 : (graphKabContract 5 b).Adj i₁ j₁ :=
          ⟨fun h => by have := (mem_filter.mp hi₁).2; have := (mem_filter.mp hj₁).2; have := congrArg Fin.val h; omega,
           Or.inr (Or.inr (by simp [(mem_filter.mp hi₁).2, show ¬ j₁.val < 5 by have := (mem_filter.mp hj₁).2; omega]))⟩
        have h2 : (graphKabContract 5 b).Adj i₂ j₂ :=
          ⟨fun h => by have := (mem_filter.mp hi₂).2; have := (mem_filter.mp hj₂).2; have := congrArg Fin.val h; omega,
           Or.inr (Or.inr (by simp [(mem_filter.mp hi₂).2, show ¬ j₂.val < 5 by have := (mem_filter.mp hj₂).2; omega]))⟩
        rcases Sym2.eq_iff.mp (hdist i₁ j₁ i₂ j₂ h1 h2 hfac) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exfalso; have := (mem_filter.mp hi₁).2; have := (mem_filter.mp hj₂).2; omega⟩
  have hfib_le : ∀ p ∈ VP, (I.filter (fun f => (A_of f, B_of f) = p)).card ≤ Nat.factorial 5 * Nat.factorial (b - 1) := by
    intro ⟨A, B⟩ hAB
    have hAc : A.card = 5 := (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hAB).1).1).2
    have hBc : B.card = b - 1 := (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hAB).1).2).2
    let L5 := univ.filter (fun i : Fin (5 + b - 1) => i.val < 5)
    let Rb := univ.filter (fun i : Fin (5 + b - 1) => 5 ≤ i.val)
    let eL : L5 ≃ A := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hL5_c, Fintype.card_coe, hAc])
    let eR : Rb ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hRb_c, Fintype.card_coe, hBc])
    let mkF (pq : (L5 ≃ A) × (Rb ≃ B)) (i : Fin (5 + b - 1)) : Fin (3 * (5 * b) + 1) :=
      if hi : i.val < 5 then (pq.1 ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩).val
      else (pq.2 ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩).val
    have hsub : I.filter (fun f => (A_of f, B_of f) = (A, B)) ⊆ (univ : Finset ((L5 ≃ A) × (Rb ≃ B))).image mkF := by
      intro f hf; rcases mem_filter.mp hf with ⟨hfI, hfp⟩
      have hinj := (mem_filter.mp hfI).2.1
      have hA_eq : A_of f = A := congrArg Prod.fst hfp
      have hB_eq : B_of f = B := congrArg Prod.snd hfp
      let fL : L5 → A := fun i => ⟨f i.val, hA_eq ▸ mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
      let fR : Rb → B := fun i => ⟨f i.val, hB_eq ▸ mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
      refine mem_image.mpr ⟨(Equiv.ofBijective fL ((Fintype.bijective_iff_injective_and_card fL).mpr
          ⟨fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h)), by rw [Fintype.card_coe, hL5_c, Fintype.card_coe, hAc]⟩),
        Equiv.ofBijective fR ((Fintype.bijective_iff_injective_and_card fR).mpr
          ⟨fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h)), by rw [Fintype.card_coe, hRb_c, Fintype.card_coe, hBc]⟩)), mem_univ _, ?_⟩
      funext i; dsimp [mkF, fL, fR]; split_ifs <;> rfl
    calc _ ≤ (univ : Finset ((L5 ≃ A) × (Rb ≃ B))).card := (Finset.card_le_card hsub).trans Finset.card_image_le
      _ = Fintype.card (L5 ≃ A) * Fintype.card (Rb ≃ B) := by rw [Finset.card_univ, Fintype.card_prod]
      _ = Nat.factorial 5 * Nat.factorial (b - 1) := by rw [Fintype.card_equiv eL, Fintype.card_equiv eR]; simp only [Fintype.card_coe]; rw [hL5_c, hRb_c]
  have hpart : I.card = ∑ p ∈ VP, (I.filter (fun f => (A_of f, B_of f) = p)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext f; simp only [mem_biUnion, mem_filter]
      exact ⟨fun hf => ⟨(A_of f, B_of f), hmem_VP f hf, hf, rfl⟩, fun ⟨_, _, hf, _⟩ => hf⟩
    · intro p₁ _ p₂ _ hne; exact Finset.disjoint_left.mpr fun f h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hpart]; calc _ ≤ ∑ _p ∈ VP, (Nat.factorial 5 * Nat.factorial (b - 1)) := Finset.sum_le_sum hfib_le
    _ = Nat.factorial 5 * Nat.factorial (b - 1) * VP.card := by simp [mul_comm]

private lemma choose3m_exact_w8 (m : ℕ) : (3 * m).choose m * choose3mDen m = choose3mNum m := by
  induction m with
  | zero => simp [choose3mNum, choose3mDen]
  | succ m ih =>
    calc (3 * (m + 1)).choose (m + 1) * (choose3mDen m * (2 * (m + 1) * (2 * m + 1)))
        = ((3 * (m + 1)).choose (m + 1) * (2 * (m + 1) * (2 * m + 1))) * choose3mDen m := by ring
      _ = ((3 * m).choose m * (3 * (3 * m + 2) * (3 * m + 1))) * choose3mDen m := by rw [choose_3m_step_eq m]
      _ = ((3 * m).choose m * choose3mDen m) * (3 * (3 * m + 2) * (3 * m + 1)) := by ring
      _ = choose3mNum m * (3 * (3 * m + 2) * (3 * m + 1)) := by rw [ih]

private lemma choose_3m_prev_eq_w8 {m : ℕ} (hm : 1 ≤ m) :
    (3 * m).choose (m - 1) * (2 * m + 1) = (3 * m).choose m * m := by
  have h := Nat.choose_succ_right_eq (3 * m) (m - 1)
  have h1 : m - 1 + 1 = m := by omega
  have h2 : 3 * m - (m - 1) = 2 * m + 1 := by omega
  rw [h1, h2] at h; exact h.symm

private lemma exists_aut_K5b_w8 (b : ℕ) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (5 + b))),
      AutSet.card = Nat.factorial 5 * Nat.factorial b ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (5 + b), (graphKab 5 b).Adj (σ u) (σ v) ↔ (graphKab 5 b).Adj u v := by
  classical
  let mkP (p : Equiv.Perm (Fin 5) × Equiv.Perm (Fin b)) : Equiv.Perm (Fin (5 + b)) := {
    toFun := fun u =>
      if hu : u.val < 5 then ⟨(p.1 ⟨u.val, hu⟩).val, by have := (p.1 ⟨u.val, hu⟩).isLt; omega⟩
      else ⟨5 + (p.2 ⟨u.val - 5, by have := u.isLt; omega⟩).val, by have := (p.2 ⟨u.val - 5, by have := u.isLt; omega⟩).isLt; omega⟩
    invFun := fun v =>
      if hv : v.val < 5 then ⟨(p.1.symm ⟨v.val, hv⟩).val, by have := (p.1.symm ⟨v.val, hv⟩).isLt; omega⟩
      else ⟨5 + (p.2.symm ⟨v.val - 5, by have := v.isLt; omega⟩).val, by have := (p.2.symm ⟨v.val - 5, by have := v.isLt; omega⟩).isLt; omega⟩
    left_inv := fun u => by
      apply Fin.ext; by_cases hu : u.val < 5
      · simp only [dif_pos hu, dif_pos (p.1 ⟨u.val, hu⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
      · simp only [dif_neg hu, dif_neg (show ¬ 5 + (p.2 ⟨u.val - 5, by omega⟩).val < 5 by omega), Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]; omega
    right_inv := fun v => by
      apply Fin.ext; by_cases hv : v.val < 5
      · simp only [dif_pos hv, dif_pos (p.1.symm ⟨v.val, hv⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
      · simp only [dif_neg hv, dif_neg (show ¬ 5 + (p.2.symm ⟨v.val - 5, by omega⟩).val < 5 by omega), Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]; omega }
  have hinj : Function.Injective mkP := fun p1 p2 heq => Prod.ext
    (Equiv.ext fun i => Fin.ext (by
      have h := congrArg (fun f : Equiv.Perm (Fin (5 + b)) => (f ⟨i.val, by have := i.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h; rw [dif_pos i.isLt, dif_pos i.isLt] at h; exact h))
    (Equiv.ext fun j => Fin.ext (by
      have h := congrArg (fun f : Equiv.Perm (Fin (5 + b)) => (f ⟨5 + j.val, by have := j.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h; rw [dif_neg (by omega), dif_neg (by omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h))
  refine ⟨Finset.univ.image mkP, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  · intro σ hσ u v; rcases mem_image.mp hσ with ⟨p, _, rfl⟩
    have hside : ∀ x : Fin (5 + b), ((mkP p x).val < 5) ↔ (x.val < 5) := fun x => by
      dsimp [mkP]; by_cases hx : x.val < 5
      · rw [dif_pos hx]; simp [hx, (p.1 ⟨x.val, hx⟩).isLt]
      · rw [dif_neg hx]; simp [hx]
    change ((mkP p u).val < 5) ≠ ((mkP p v).val < 5) ↔ (u.val < 5) ≠ (v.val < 5)
    simp only [hside]

private lemma exists_aut_K5bContract_w8 (b : ℕ) (hb : 1 ≤ b) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (5 + b - 1))),
      AutSet.card = Nat.factorial 4 * Nat.factorial (b - 1) ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (5 + b - 1),
        (graphKabContract 5 b).Adj (σ u) (σ v) ↔ (graphKabContract 5 b).Adj u v := by
  classical
  let mkP (p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin (b - 1))) : Equiv.Perm (Fin (5 + b - 1)) := {
    toFun := fun u =>
      if h0 : u.val = 0 then ⟨0, by omega⟩
      else if hu : u.val < 5 then ⟨1 + (p.1 ⟨u.val - 1, by omega⟩).val, by have := (p.1 ⟨u.val - 1, by omega⟩).isLt; omega⟩
      else ⟨5 + (p.2 ⟨u.val - 5, by have := u.isLt; omega⟩).val, by have := (p.2 ⟨u.val - 5, by have := u.isLt; omega⟩).isLt; omega⟩
    invFun := fun v =>
      if h0 : v.val = 0 then ⟨0, by omega⟩
      else if hv : v.val < 5 then ⟨1 + (p.1.symm ⟨v.val - 1, by omega⟩).val, by have := (p.1.symm ⟨v.val - 1, by omega⟩).isLt; omega⟩
      else ⟨5 + (p.2.symm ⟨v.val - 5, by have := v.isLt; omega⟩).val, by have := (p.2.symm ⟨v.val - 5, by have := v.isLt; omega⟩).isLt; omega⟩
    left_inv := fun u => by
      apply Fin.ext; by_cases h0 : u.val = 0
      · simp [h0]
      · by_cases hu : u.val < 5
        · have hlt := (p.1 ⟨u.val - 1, by omega⟩).isLt
          simp only [dif_neg h0, dif_pos hu, dif_neg (show 1 + (p.1 ⟨u.val - 1, by omega⟩).val ≠ 0 by omega),
            dif_pos (show 1 + (p.1 ⟨u.val - 1, by omega⟩).val < 5 by omega), Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]; omega
        · simp only [dif_neg h0, dif_neg hu, dif_neg (show 5 + (p.2 ⟨u.val - 5, by omega⟩).val ≠ 0 by omega),
            dif_neg (show ¬ 5 + (p.2 ⟨u.val - 5, by omega⟩).val < 5 by omega), Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]; omega
    right_inv := fun v => by
      apply Fin.ext; by_cases h0 : v.val = 0
      · simp [h0]
      · by_cases hv : v.val < 5
        · have hlt := (p.1.symm ⟨v.val - 1, by omega⟩).isLt
          simp only [dif_neg h0, dif_pos hv, dif_neg (show 1 + (p.1.symm ⟨v.val - 1, by omega⟩).val ≠ 0 by omega),
            dif_pos (show 1 + (p.1.symm ⟨v.val - 1, by omega⟩).val < 5 by omega), Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]; omega
        · simp only [dif_neg h0, dif_neg hv, dif_neg (show 5 + (p.2.symm ⟨v.val - 5, by omega⟩).val ≠ 0 by omega),
            dif_neg (show ¬ 5 + (p.2.symm ⟨v.val - 5, by omega⟩).val < 5 by omega), Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]; omega }
  have hinj : Function.Injective mkP := fun p1 p2 heq => Prod.ext
    (Equiv.ext fun i => Fin.ext (by
      have h := congrArg (fun f : Equiv.Perm (Fin (5 + b - 1)) => (f ⟨1 + i.val, by have := i.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_pos (by have := i.isLt; omega), dif_neg (by omega), dif_pos (by have := i.isLt; omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h))
    (Equiv.ext fun j => Fin.ext (by
      have h := congrArg (fun f : Equiv.Perm (Fin (5 + b - 1)) => (f ⟨5 + j.val, by have := j.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h))
  refine ⟨Finset.univ.image mkP, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  · intro σ hσ u v; rcases mem_image.mp hσ with ⟨p, _, rfl⟩
    have h0 : ∀ x : Fin (5 + b - 1), (mkP p x).val = 0 ↔ x.val = 0 := fun x => by
      dsimp [mkP]; by_cases hx0 : x.val = 0
      · rw [dif_pos hx0]; simp [hx0]
      · rw [dif_neg hx0]; by_cases hx : x.val < 5 <;> simp [hx0, hx]
    have hside : ∀ x : Fin (5 + b - 1), ((mkP p x).val < 5) ↔ (x.val < 5) := fun x => by
      dsimp [mkP]; by_cases hx0 : x.val = 0
      · rw [dif_pos hx0]; simp [hx0]
      · rw [dif_neg hx0]; by_cases hx : x.val < 5
        · rw [dif_pos hx]; simp [hx, show 1 + (p.1 ⟨x.val - 1, by omega⟩).val < 5 by have := (p.1 ⟨x.val - 1, by omega⟩).isLt; omega]
        · rw [dif_neg hx]; simp [hx]
    change (mkP p u ≠ mkP p v ∧ ((mkP p u).val = 0 ∨ (mkP p v).val = 0 ∨ ((mkP p u).val < 5) ≠ ((mkP p v).val < 5))) ↔
           (u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (u.val < 5) ≠ (v.val < 5)))
    simp only [(mkP p).injective.ne_iff, h0, hside]

private lemma not_hasBalancedRainbowProperty_K5b_of_w8Check {b : ℕ}
    (hb : 43 ≤ b) (hb_odd : b % 2 = 1)
    (hb_mem : b ∈ [43, 45, 47, 49, 51, 53, 55, 57])
    (hchk : checkK5bWave8Exact b = true) :
    ¬ HasBalancedRainbowProperty (graphKab 5 b) := by
  have hm : 1 ≤ 5 * b := by omega
  have hr : 1 ≤ 3 := by decide
  have hModd : (3 * (5 * b)) % 2 = 1 := by omega
  have hE1 : (graphKab 5 b).edgeFinset.card = 5 * b := card_edges_graphKab 5 b
  have hE2 : (graphKabContract 5 b).edgeFinset.card = 5 * b - 1 :=
    card_edges_graphKabContract (by decide : 1 ≤ 5) (by omega)
  rcases exists_aut_K5b_w8 b with ⟨Aut1, hAut1_card, hAut1⟩
  rcases exists_aut_K5bContract_w8 b (by omega) with ⟨Aut2, hAut2_card, hAut2⟩
  have hId1 := card_IdistFac_graphKab_w8_le (b := b) (by omega)
  have hId2 := card_IdistFac_graphKabContract_w8_le (b := b) (by omega)
  have hV_cast : ∀ {M₁ M₂ : ℕ} (he : M₁ = M₂) (h1 : 1 ≤ M₁) (h2 : 1 ≤ M₂) (k : ℕ),
      (validBipartitePairs M₁ h1 k).card = (validBipartitePairs M₂ h2 k).card := by
    intro M₁ M₂ he h1 h2 k; subst he; rfl
  have hV1 : ((validBipartitePairs (3 * (5 * b)) (by omega) b).card : ℚ) ≤ pairBoundW8Q b b false := by
    rw [hV_cast (show 3 * (5 * b) = 15 * b by ring) (by omega) (by omega) b]
    exact card_validBipartitePairs_w8_le hb hb_odd hb_mem (by simp) false
  have hV2 : ((validBipartitePairs (3 * (5 * b)) (by omega) (b - 1)).card : ℚ) ≤ pairBoundW8Q b (b - 1) true := by
    rw [hV_cast (show 3 * (5 * b) = 15 * b by ring) (by omega) (by omega) (b - 1)]
    exact card_validBipartitePairs_w8_le hb hb_odd hb_mem (by simp) true
  unfold checkK5bWave8Exact at hchk; simp only [decide_eq_true_eq] at hchk
  have hC_eq : ((3 * (5 * b)).choose (5 * b) : ℚ) =
      (choose3mNum (5 * b) : ℚ) / (choose3mDen (5 * b) : ℚ) := by
    have hd_pos : (0 : ℚ) < (choose3mDen (5 * b) : ℚ) := by
      have : ∀ n : ℕ, 0 < choose3mDen n := fun n => by
        induction n with | zero => simp [choose3mDen] | succ n ih => unfold choose3mDen; positivity
      exact Nat.cast_pos.mpr (this (5 * b))
    rw [eq_div_iff hd_pos.ne']
    exact_mod_cast choose3m_exact_w8 (5 * b)
  have hbound :
      ((IdistFac hm hr (graphKab 5 b)).card * (5 * b).choose (5 * b) * 3 ^ (5 * b)) *
        (Aut2.card * (3 * (5 * b)).choose (5 * b - 1)) +
      ((IdistFac hm hr (graphKabContract 5 b)).card * (5 * b).choose (5 * b - 1) * 3 ^ (5 * b - 1)) *
        (Aut1.card * (3 * (5 * b)).choose (5 * b)) <
      (Aut1.card * (3 * (5 * b)).choose (5 * b)) * (Aut2.card * (3 * (5 * b)).choose (5 * b - 1)) := by
    rw [hAut1_card, hAut2_card, Nat.choose_self,
        show (5 * b).choose (5 * b - 1) = 5 * b by rw [Nat.choose_symm (by omega), Nat.choose_one_right]]
    set m := 5 * b; set C1 := (3 * m).choose m; set C2 := (3 * m).choose (m - 1)
    have hC2_q : (C2 : ℚ) * (2 * m + 1 : ℚ) = (C1 : ℚ) * (m : ℚ) := by exact_mod_cast choose_3m_prev_eq_w8 hm
    have hA1_pos : (0 : ℚ) < (Nat.factorial 5 * Nat.factorial b : ℚ) := by positivity
    have hId1_q : ((IdistFac hm hr (graphKab 5 b)).card : ℚ) ≤
        (Nat.factorial 5 * Nat.factorial b : ℚ) * pairBoundW8Q b b false :=
      (by exact_mod_cast hId1 : _ ≤ _).trans (mul_le_mul_of_nonneg_left hV1 hA1_pos.le)
    have hId2_q : ((IdistFac hm hr (graphKabContract 5 b)).card : ℚ) ≤
        (5 : ℚ) * (Nat.factorial 4 * Nat.factorial (b - 1) : ℚ) * pairBoundW8Q b (b - 1) true := by
      have hf : Nat.factorial 5 = 5 * Nat.factorial 4 := by decide
      exact (by exact_mod_cast (hId2.trans_eq (by rw [hf]; ring)) : _ ≤ _).trans
        (mul_le_mul_of_nonneg_left hV2 (by positivity))
    have h2m_pos : (0 : ℚ) < (2 * m + 1 : ℚ) := by positivity
    have hq_lt :
        (((IdistFac hm hr (graphKab 5 b)).card * 1 * 3 ^ m * (Nat.factorial 4 * Nat.factorial (b - 1) * C2) +
          (IdistFac hm hr (graphKabContract 5 b)).card * m * 3 ^ (m - 1) * (Nat.factorial 5 * Nat.factorial b * C1) : ℕ) : ℚ) *
        (2 * m + 1 : ℚ) <
        ((Nat.factorial 5 * Nat.factorial b * C1 * (Nat.factorial 4 * Nat.factorial (b - 1) * C2) : ℕ) : ℚ) *
        (2 * m + 1 : ℚ) := by
      push_cast
      have ht1 :
          ((IdistFac hm hr (graphKab 5 b)).card : ℚ) * 1 * (3 : ℚ) ^ m *
            ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ) * (C2 : ℚ)) * (2 * m + 1 : ℚ) ≤
          ((Nat.factorial 5 : ℚ) * (Nat.factorial b : ℚ)) * ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ)) *
            (C1 : ℚ) * (m : ℚ) * (pairBoundW8Q b b false * (3 : ℚ) ^ m) := by
        have := mul_le_mul_of_nonneg_right hId1_q
          (by positivity : (0 : ℚ) ≤ ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ)) * (C1 : ℚ) * (m : ℚ) * (3 : ℚ) ^ m)
        have hL1 : ((IdistFac hm hr (graphKab 5 b)).card : ℚ) * 1 * (3 : ℚ) ^ m *
            ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ) * (C2 : ℚ)) * (2 * m + 1 : ℚ) =
            ((IdistFac hm hr (graphKab 5 b)).card : ℚ) *
              (((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ)) * (C1 : ℚ) * (m : ℚ) * (3 : ℚ) ^ m) := by
          calc _ = ((IdistFac hm hr (graphKab 5 b)).card : ℚ) *
                  (((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ)) * ((C2 : ℚ) * (2 * m + 1 : ℚ)) * (3 : ℚ) ^ m) := by ring
            _ = _ := by rw [hC2_q]; ring
        rw [hL1]; linarith
      have ht2 :
          ((IdistFac hm hr (graphKabContract 5 b)).card : ℚ) * (m : ℚ) * (3 : ℚ) ^ (m - 1) *
            ((Nat.factorial 5 : ℚ) * (Nat.factorial b : ℚ) * (C1 : ℚ)) * (2 * m + 1 : ℚ) ≤
          ((Nat.factorial 5 : ℚ) * (Nat.factorial b : ℚ)) * ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ)) *
            (C1 : ℚ) * (m : ℚ) * (5 * pairBoundW8Q b (b - 1) true * (2 * m + 1 : ℚ) * (3 : ℚ) ^ (m - 1)) := by
        have := mul_le_mul_of_nonneg_right hId2_q
          (by positivity : (0 : ℚ) ≤ ((Nat.factorial 5 : ℚ) * (Nat.factorial b : ℚ)) * (C1 : ℚ) * (m : ℚ) * (2 * m + 1 : ℚ) * (3 : ℚ) ^ (m - 1))
        linarith
      have hR_eq :
          ((Nat.factorial 5 : ℚ) * (Nat.factorial b : ℚ) * (C1 : ℚ) *
            ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ) * (C2 : ℚ))) * (2 * m + 1 : ℚ) =
          ((Nat.factorial 5 : ℚ) * (Nat.factorial b : ℚ)) * ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ)) *
            (C1 : ℚ) * (m : ℚ) * (C1 : ℚ) := by
        calc _ = ((Nat.factorial 5 : ℚ) * (Nat.factorial b : ℚ)) * ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ)) *
                (C1 : ℚ) * ((C2 : ℚ) * (2 * m + 1 : ℚ)) := by ring
          _ = _ := by rw [hC2_q]; ring
      rw [hR_eq]
      have hmid : pairBoundW8Q b b false * (3 : ℚ) ^ m +
          5 * pairBoundW8Q b (b - 1) true * (2 * m + 1 : ℚ) * (3 : ℚ) ^ (m - 1) < (C1 : ℚ) := by
        rw [show (C1 : ℚ) = ((3 * (5 * b)).choose (5 * b) : ℚ) from rfl, hC_eq]; exact hchk
      have hC1_pos : (0 : ℚ) < (C1 : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hmult_pos : (0 : ℚ) < ((Nat.factorial 5 : ℚ) * (Nat.factorial b : ℚ)) *
          ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ)) * (C1 : ℚ) * (m : ℚ) := by positivity
      calc _ ≤ _ := by linarith
        _ < _ := mul_lt_mul_of_pos_left hmid hmult_pos
    exact_mod_cast lt_of_mul_lt_mul_right hq_lt h2m_pos.le
  rcases exists_rainbow_free_oneFac_two_of_bound hm hr hModd (le_refl _) (by omega)
    (graphKab 5 b) (graphKabContract 5 b) hE1 hE2 Aut1 hAut1 Aut2 hAut2 hbound
    with ⟨c₀, hno1, hno2⟩
  have hcast : ∀ (n n' : ℕ) (he : n = n') (c : BalancedColoring n (5 * b) 3),
      ¬ HasRainbow c (graphKab 5 b) → ¬ HasRainbow c (graphKabContract 5 b) →
      ∃ c₁ : BalancedColoring n' (5 * b) 3, ¬ HasRainbow c₁ (graphKab 5 b) ∧ ¬ HasRainbow c₁ (graphKabContract 5 b) := by
    intro n n' he c h1 h2; subst he; exact ⟨c, h1, h2⟩
  rcases hcast (3 * (5 * b) + 1) (5 * b * 3 + 1) (by ring) c₀ hno1 hno2 with ⟨c₁, h1, h2⟩
  exact Erdos811.TheoryOf811Ext.not_hasBalancedRainbowProperty_of_Kab_base (by decide) (by omega) (by decide) c₁ h1 h2

/-- **`K_{5,43}` fails the balanced rainbow property** (zero SNF, zero citations). -/
theorem not_hasBalancedRainbowProperty_K5_43 : ¬ HasBalancedRainbowProperty (graphKab 5 43) :=
  not_hasBalancedRainbowProperty_K5b_of_w8Check (by decide) (by decide) (by decide) K5b_w8_check_43

/-- **`K_{5,45}` fails the balanced rainbow property** (zero SNF, zero citations). -/
theorem not_hasBalancedRainbowProperty_K5_45 : ¬ HasBalancedRainbowProperty (graphKab 5 45) :=
  not_hasBalancedRainbowProperty_K5b_of_w8Check (by decide) (by decide) (by decide) K5b_w8_check_45

/-- **`K_{5,47}` fails the balanced rainbow property** (zero SNF, zero citations). -/
theorem not_hasBalancedRainbowProperty_K5_47 : ¬ HasBalancedRainbowProperty (graphKab 5 47) :=
  not_hasBalancedRainbowProperty_K5b_of_w8Check (by decide) (by decide) (by decide) K5b_w8_check_47

/-- **`K_{5,49}` fails the balanced rainbow property** (zero SNF, zero citations). -/
theorem not_hasBalancedRainbowProperty_K5_49 : ¬ HasBalancedRainbowProperty (graphKab 5 49) :=
  not_hasBalancedRainbowProperty_K5b_of_w8Check (by decide) (by decide) (by decide) K5b_w8_check_49

/-- **`K_{5,51}` fails the balanced rainbow property** (zero SNF, zero citations). -/
theorem not_hasBalancedRainbowProperty_K5_51 : ¬ HasBalancedRainbowProperty (graphKab 5 51) :=
  not_hasBalancedRainbowProperty_K5b_of_w8Check (by decide) (by decide) (by decide) K5b_w8_check_51

/-- **`K_{5,53}` fails the balanced rainbow property** (zero SNF, zero citations). -/
theorem not_hasBalancedRainbowProperty_K5_53 : ¬ HasBalancedRainbowProperty (graphKab 5 53) :=
  not_hasBalancedRainbowProperty_K5b_of_w8Check (by decide) (by decide) (by decide) K5b_w8_check_53

/-- **`K_{5,55}` fails the balanced rainbow property** (zero SNF, zero citations). -/
theorem not_hasBalancedRainbowProperty_K5_55 : ¬ HasBalancedRainbowProperty (graphKab 5 55) :=
  not_hasBalancedRainbowProperty_K5b_of_w8Check (by decide) (by decide) (by decide) K5b_w8_check_55

/-- **`K_{5,57}` fails the balanced rainbow property** (zero SNF, zero citations). -/
theorem not_hasBalancedRainbowProperty_K5_57 : ¬ HasBalancedRainbowProperty (graphKab 5 57) :=
  not_hasBalancedRainbowProperty_K5b_of_w8Check (by decide) (by decide) (by decide) K5b_w8_check_57

/-- **Strengthened Odd `K_{5,b}` Disproof (ALL odd `b ≥ 43`, zero SNF, zero citations!).** -/
theorem not_hasBalancedRainbowProperty_K5b_odd_ge_43 (b : ℕ) (hb : 43 ≤ b) (hodd : b % 2 = 1) :
    ¬ HasBalancedRainbowProperty (graphKab 5 b) := by
  by_cases h59 : 59 ≤ b
  · exact PolygonCC.not_hasBalancedRainbowProperty_K5b_odd_ge_59 b h59 hodd
  · have : b = 43 ∨ b = 45 ∨ b = 47 ∨ b = 49 ∨ b = 51 ∨ b = 53 ∨ b = 55 ∨ b = 57 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_hasBalancedRainbowProperty_K5_43
    · exact not_hasBalancedRainbowProperty_K5_45
    · exact not_hasBalancedRainbowProperty_K5_47
    · exact not_hasBalancedRainbowProperty_K5_49
    · exact not_hasBalancedRainbowProperty_K5_51
    · exact not_hasBalancedRainbowProperty_K5_53
    · exact not_hasBalancedRainbowProperty_K5_55
    · exact not_hasBalancedRainbowProperty_K5_57

/-- Google DeepMind `FormalConjectures` `TopEdgeLabeling` bridge for odd `K_{5,b}` (`b ≥ 43`). -/
theorem fc_not_hasBalancedRainbowProperty_K5b_odd_ge_43 (b : ℕ) (hb : 43 ≤ b) (hodd : b % 2 = 1) :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphKab 5 b) := fun h =>
  not_hasBalancedRainbowProperty_K5b_odd_ge_43 b hb hodd
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc (graphKab 5 b)
      (by rw [card_edges_graphKab]; omega)).mpr h)

end Erdos811.PolygonWave8
