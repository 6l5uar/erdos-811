import Erdos811.C7m10Covers
import Erdos811.C7m10Stage2B0
import Erdos811.C7m10Stage2B1
import Erdos811.C7m10Stage2B2
import Erdos811.C7m10Stage2B3
import Erdos811.C7m10Stage2B4
import Erdos811.C7m10Stage2B5
import Erdos811.C7m10Stage2B6
import Erdos811.C7m10Stage2B7
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace Erdos811.C7m10

open Finset

/-!
# C7 at m = 10: Stage 2B Complete Orbit-Reduction Soundness Proof

Combines `C7m10Covers` (`minimalByV_complete`), `C7m10Stage2B0..7` (`antichain_ok`,
`orbs0_ok`, `orbs1_ok`, `orbs2Shard0..7_ok`, `maxToCanonShard*`, `survTasksShard*`),
with $S_6$-equivariance via transposition induction and `permM210` composition to prove
`stage2b_complete`.
-/

/-! ## 1. B10, G15, M210 Bit-Level Lemmas & `getRBool` Bijection -/

def B10.count (b : B10) : Nat :=
  (if b.c0 then 1 else 0) + (if b.c1 then 1 else 0) + (if b.c2 then 1 else 0) +
  (if b.c3 then 1 else 0) + (if b.c4 then 1 else 0) + (if b.c5 then 1 else 0) +
  (if b.c6 then 1 else 0) + (if b.c7 then 1 else 0) + (if b.c8 then 1 else 0) +
  (if b.c9 then 1 else 0)

def B10.empty : B10 := ⟨false,false,false,false,false,false,false,false,false,false⟩

lemma B10.empty_get (i : Nat) : B10.empty.get i = false := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

lemma B10.get_set_same (b : B10) {i : Nat} (hi : i < 10) (v : Bool) :
    (b.set i v).get i = v := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
    i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

lemma B10.get_set_ne (b : B10) {i j : Nat} (hi : i < 10) (hj : j < 10) (hne : i ≠ j) (v : Bool) :
    (b.set i v).get j = b.get j := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
    i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨
    j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | (exfalso; exact hne rfl) | rfl

lemma B10.ext {x y : B10} (h : ∀ i < 10, x.get i = y.get i) : x = y := by
  rcases x with ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩
  rcases y with ⟨y0,y1,y2,y3,y4,y5,y6,y7,y8,y9⟩
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  have h8 := h 8 (by omega); have h9 := h 9 (by omega)
  simp [B10.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

lemma B10.count_eq_sum (b : B10) :
    b.count = ∑ i ∈ Finset.range 10, if b.get i then 1 else 0 := by
  simp only [B10.count, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [B10.get]

private def b10OfNat (m : Nat) : B10 :=
  ⟨m % 2 == 1, (m / 2) % 2 == 1, (m / 4) % 2 == 1, (m / 8) % 2 == 1, (m / 16) % 2 == 1,
   (m / 32) % 2 == 1, (m / 64) % 2 == 1, (m / 128) % 2 == 1, (m / 256) % 2 == 1, (m / 512) % 2 == 1⟩

private lemma b10_toNat_lt (b : B10) : b.toNat < 1024 := by
  simp only [B10.toNat]
  cases b.c0 <;> cases b.c1 <;> cases b.c2 <;> cases b.c3 <;> cases b.c4 <;>
  cases b.c5 <;> cases b.c6 <;> cases b.c7 <;> cases b.c8 <;> cases b.c9 <;> decide

private lemma b10OfNat_toNat (b : B10) : b10OfNat b.toNat = b := by
  let bs := [b.c0, b.c1, b.c2, b.c3, b.c4, b.c5, b.c6, b.c7, b.c8, b.c9]
  have mul_ite : ∀ (fl : Bool) (k : Nat), (if fl then k else 0) = (if fl then 1 else 0) * k := by
    intro fl k; cases fl <;> simp
  have pk : ∀ (l : List Bool) (e : Nat) (he : e < l.length),
      ((l.foldr (fun x acc => (if x then 1 else 0) + 2 * acc) 0 / 2 ^ e) % 2 == 1) = l[e] := by
    intro l
    induction l with
    | nil => intro e he; simp at he
    | cons x r ih =>
      intro e he
      cases e with
      | zero =>
        simp only [List.foldr_cons, pow_zero, Nat.div_one, List.getElem_cons_zero]
        cases x <;> simp
      | succ e' =>
        simp only [List.foldr_cons, List.getElem_cons_succ, pow_succ', ← Nat.div_div_eq_div_mul]
        have hd : ((if x then 1 else 0) + 2 * List.foldr (fun x acc => (if x then 1 else 0) + 2 * acc) 0 r) / 2 =
            List.foldr (fun x acc => (if x then 1 else 0) + 2 * acc) 0 r := by
          cases x
          · simp
          · simp; omega
        rw [hd]
        exact ih e' (by simpa using he)
  have hpack : b.toNat = bs.foldr (fun x acc => (if x then 1 else 0) + 2 * acc) 0 := by
    simp only [B10.toNat, bs, List.foldr_cons, List.foldr_nil]
    rw [mul_ite b.c1 2, mul_ite b.c2 4, mul_ite b.c3 8, mul_ite b.c4 16,
        mul_ite b.c5 32, mul_ite b.c6 64, mul_ite b.c7 128, mul_ite b.c8 256, mul_ite b.c9 512]
    ring
  simp only [b10OfNat, hpack]
  have e0 := pk bs 0 (by simp [bs]); simp only [pow_zero, Nat.div_one, bs, List.getElem_cons_zero] at e0
  have e1 := pk bs 1 (by simp [bs]); simp only [bs, List.getElem_cons_succ, List.getElem_cons_zero] at e1
  have e2 := pk bs 2 (by simp [bs]); simp only [bs, List.getElem_cons_succ, List.getElem_cons_zero] at e2
  have e3 := pk bs 3 (by simp [bs]); simp only [bs, List.getElem_cons_succ, List.getElem_cons_zero] at e3
  have e4 := pk bs 4 (by simp [bs]); simp only [bs, List.getElem_cons_succ, List.getElem_cons_zero] at e4
  have e5 := pk bs 5 (by simp [bs]); simp only [bs, List.getElem_cons_succ, List.getElem_cons_zero] at e5
  have e6 := pk bs 6 (by simp [bs]); simp only [bs, List.getElem_cons_succ, List.getElem_cons_zero] at e6
  have e7 := pk bs 7 (by simp [bs]); simp only [bs, List.getElem_cons_succ, List.getElem_cons_zero] at e7
  have e8 := pk bs 8 (by simp [bs]); simp only [bs, List.getElem_cons_succ, List.getElem_cons_zero] at e8
  have e9 := pk bs 9 (by simp [bs]); simp only [bs, List.getElem_cons_succ, List.getElem_cons_zero] at e9
  rw [show (2 ^ 1 : Nat) = 2 by decide] at e1
  rw [show (2 ^ 2 : Nat) = 4 by decide] at e2
  rw [show (2 ^ 3 : Nat) = 8 by decide] at e3
  rw [show (2 ^ 4 : Nat) = 16 by decide] at e4
  rw [show (2 ^ 5 : Nat) = 32 by decide] at e5
  rw [show (2 ^ 6 : Nat) = 64 by decide] at e6
  rw [show (2 ^ 7 : Nat) = 128 by decide] at e7
  rw [show (2 ^ 8 : Nat) = 256 by decide] at e8
  rw [show (2 ^ 9 : Nat) = 512 by decide] at e9
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]

private theorem rBools_bij_fwd_ok :
    (List.range 210).all (fun ri =>
      (getRIdx (getRBool ri).toNat == ri) && ((getRBool ri).count == 4)) = true := by
  decide +kernel

private theorem rBools_bij_bwd_ok :
    (List.range 1024).all (fun m =>
      let b := b10OfNat m
      (b.count != 4) || (getRIdx m < 210 && ((getRBool (getRIdx m)).toNat == m))) = true := by
  decide +kernel

lemma getRIdx_getRBool {ri : Nat} (hri : ri < 210) : getRIdx (getRBool ri).toNat = ri := by
  have h := rBools_bij_fwd_ok
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  exact (h ri hri).1

lemma getRBool_count {ri : Nat} (hri : ri < 210) : (getRBool ri).count = 4 := by
  have h := rBools_bij_fwd_ok
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  exact (h ri hri).2

lemma b10OfNat_toNat_inj {x y : B10} (h : x.toNat = y.toNat) : x = y := by
  rw [← b10OfNat_toNat x, ← b10OfNat_toNat y, h]

lemma getRBool_getRIdx {b : B10} (hb : b.count = 4) :
    getRIdx b.toNat < 210 ∧ getRBool (getRIdx b.toNat) = b := by
  have h := rBools_bij_bwd_ok
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  have hm := h b.toNat (b10_toNat_lt b)
  rw [b10OfNat_toNat, hb] at hm
  rcases hm with hne | ⟨hlt, hto⟩
  · exact absurd rfl hne
  · exact ⟨hlt, b10OfNat_toNat_inj hto⟩

lemma G15.sub_iff (x y : G15) :
    x.sub y = true ↔ ∀ e < 15, x.get e = true → y.get e = true := by
  simp only [G15.sub, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩ e he hxe
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨
      e = 8 ∨ e = 9 ∨ e = 10 ∨ e = 11 ∨ e = 12 ∨ e = 13 ∨ e = 14) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [G15.get]
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · cases hx : x.b0 <;> [left; right] <;> [rfl; exact h 0 (by omega) hx]
    · cases hx : x.b1 <;> [left; right] <;> [rfl; exact h 1 (by omega) hx]
    · cases hx : x.b2 <;> [left; right] <;> [rfl; exact h 2 (by omega) hx]
    · cases hx : x.b3 <;> [left; right] <;> [rfl; exact h 3 (by omega) hx]
    · cases hx : x.b4 <;> [left; right] <;> [rfl; exact h 4 (by omega) hx]
    · cases hx : x.b5 <;> [left; right] <;> [rfl; exact h 5 (by omega) hx]
    · cases hx : x.b6 <;> [left; right] <;> [rfl; exact h 6 (by omega) hx]
    · cases hx : x.b7 <;> [left; right] <;> [rfl; exact h 7 (by omega) hx]
    · cases hx : x.b8 <;> [left; right] <;> [rfl; exact h 8 (by omega) hx]
    · cases hx : x.b9 <;> [left; right] <;> [rfl; exact h 9 (by omega) hx]
    · cases hx : x.b10 <;> [left; right] <;> [rfl; exact h 10 (by omega) hx]
    · cases hx : x.b11 <;> [left; right] <;> [rfl; exact h 11 (by omega) hx]
    · cases hx : x.b12 <;> [left; right] <;> [rfl; exact h 12 (by omega) hx]
    · cases hx : x.b13 <;> [left; right] <;> [rfl; exact h 13 (by omega) hx]
    · cases hx : x.b14 <;> [left; right] <;> [rfl; exact h 14 (by omega) hx]

lemma G15.and_get (x y : G15) {e : Nat} (he : e < 15) :
    (x.and y).get e = (x.get e && y.get e) := by
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨
    e = 8 ∨ e = 9 ∨ e = 10 ∨ e = 11 ∨ e = 12 ∨ e = 13 ∨ e = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rfl

lemma G15.pop_eq_sum (x : G15) :
    x.pop = ∑ e ∈ Finset.range 15, if x.get e then 1 else 0 := by
  simp only [G15.pop, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [G15.get]

lemma G15.ofNat_get (m : Nat) {e : Nat} (he : e < 15) :
    (G15.ofNat m).get e = bitAt m e := by
  have hp : pow2 e = 2 ^ e := pow2_eq_two_pow he
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨
    e = 8 ∨ e = 9 ∨ e = 10 ∨ e = 11 ∨ e = 12 ∨ e = 13 ∨ e = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [G15.ofNat, G15.get, bitAt, hp]

lemma M210.get_and (x y : M210) {i : Nat} (hi : i < 210) :
    (x.and y).get i = (x.get i && y.get i) := by
  simp only [M210.get, M210.and]
  have hr : i % 15 < 15 := Nat.mod_lt _ (by omega)
  rcases (by omega : i / 15 = 0 ∨ i / 15 = 1 ∨ i / 15 = 2 ∨ i / 15 = 3 ∨ i / 15 = 4 ∨
    i / 15 = 5 ∨ i / 15 = 6 ∨ i / 15 = 7 ∨ i / 15 = 8 ∨ i / 15 = 9 ∨ i / 15 = 10 ∨
    i / 15 = 11 ∨ i / 15 = 12 ∨ i / 15 = 13) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  simp [h, G15.and_get _ _ hr]

lemma M210.sub_iff (x y : M210) :
    x.sub y = true ↔ ∀ i < 210, x.get i = true → y.get i = true := by
  simp only [M210.sub, Bool.and_eq_true, G15.sub_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩ i hi hxi
    have hr : i % 15 < 15 := Nat.mod_lt _ (by omega)
    simp only [M210.get] at hxi ⊢
    rcases (by omega : i / 15 = 0 ∨ i / 15 = 1 ∨ i / 15 = 2 ∨ i / 15 = 3 ∨ i / 15 = 4 ∨
      i / 15 = 5 ∨ i / 15 = 6 ∨ i / 15 = 7 ∨ i / 15 = 8 ∨ i / 15 = 9 ∨ i / 15 = 10 ∨
      i / 15 = 11 ∨ i / 15 = 12 ∨ i / 15 = 13) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [h] at hxi ⊢
    · exact h0 _ hr hxi
    · exact h1 _ hr hxi
    · exact h2 _ hr hxi
    · exact h3 _ hr hxi
    · exact h4 _ hr hxi
    · exact h5 _ hr hxi
    · exact h6 _ hr hxi
    · exact h7 _ hr hxi
    · exact h8 _ hr hxi
    · exact h9 _ hr hxi
    · exact h10 _ hr hxi
    · exact h11 _ hr hxi
    · exact h12 _ hr hxi
    · exact h13 _ hr hxi
  · intro h
    have hsubq : ∀ q, q < 14 → ∀ (gx gy : G15),
        (∀ e < 15, gx.get e = x.get (q * 15 + e)) →
        (∀ e < 15, gy.get e = y.get (q * 15 + e)) →
        ∀ e < 15, gx.get e = true → gy.get e = true := by
      intro q _ gx gy hgx hgy e he hxe
      rw [hgy e he]
      exact h (q * 15 + e) (by omega) (by rw [← hgx e he]; exact hxe)
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · exact hsubq 0 (by omega) x.m0 y.m0 (fun e he => by unfold M210.get; rw [show (0 * 15 + e) / 15 = 0 by omega, show (0 * 15 + e) % 15 = e by omega]; rfl) (fun e he => by unfold M210.get; rw [show (0 * 15 + e) / 15 = 0 by omega, show (0 * 15 + e) % 15 = e by omega]; rfl)
    · exact hsubq 1 (by omega) x.m1 y.m1 (fun e he => by unfold M210.get; rw [show (1 * 15 + e) / 15 = 1 by omega, show (1 * 15 + e) % 15 = e by omega]; rfl) (fun e he => by unfold M210.get; rw [show (1 * 15 + e) / 15 = 1 by omega, show (1 * 15 + e) % 15 = e by omega]; rfl)
    · exact hsubq 2 (by omega) x.m2 y.m2 (fun e he => by unfold M210.get; rw [show (2 * 15 + e) / 15 = 2 by omega, show (2 * 15 + e) % 15 = e by omega]; rfl) (fun e he => by unfold M210.get; rw [show (2 * 15 + e) / 15 = 2 by omega, show (2 * 15 + e) % 15 = e by omega]; rfl)
    · exact hsubq 3 (by omega) x.m3 y.m3 (fun e he => by unfold M210.get; rw [show (3 * 15 + e) / 15 = 3 by omega, show (3 * 15 + e) % 15 = e by omega]; rfl) (fun e he => by unfold M210.get; rw [show (3 * 15 + e) / 15 = 3 by omega, show (3 * 15 + e) % 15 = e by omega]; rfl)
    · exact hsubq 4 (by omega) x.m4 y.m4 (fun e he => by unfold M210.get; rw [show (4 * 15 + e) / 15 = 4 by omega, show (4 * 15 + e) % 15 = e by omega]; rfl) (fun e he => by unfold M210.get; rw [show (4 * 15 + e) / 15 = 4 by omega, show (4 * 15 + e) % 15 = e by omega]; rfl)
    · exact hsubq 5 (by omega) x.m5 y.m5 (fun e he => by unfold M210.get; rw [show (5 * 15 + e) / 15 = 5 by omega, show (5 * 15 + e) % 15 = e by omega]; rfl) (fun e he => by unfold M210.get; rw [show (5 * 15 + e) / 15 = 5 by omega, show (5 * 15 + e) % 15 = e by omega]; rfl)
    · exact hsubq 6 (by omega) x.m6 y.m6 (fun e he => by unfold M210.get; rw [show (6 * 15 + e) / 15 = 6 by omega, show (6 * 15 + e) % 15 = e by omega]; rfl) (fun e he => by unfold M210.get; rw [show (6 * 15 + e) / 15 = 6 by omega, show (6 * 15 + e) % 15 = e by omega]; rfl)
    · exact hsubq 7 (by omega) x.m7 y.m7 (fun e he => by unfold M210.get; rw [show (7 * 15 + e) / 15 = 7 by omega, show (7 * 15 + e) % 15 = e by omega]; rfl) (fun e he => by unfold M210.get; rw [show (7 * 15 + e) / 15 = 7 by omega, show (7 * 15 + e) % 15 = e by omega]; rfl)
    · exact hsubq 8 (by omega) x.m8 y.m8 (fun e he => by unfold M210.get; rw [show (8 * 15 + e) / 15 = 8 by omega, show (8 * 15 + e) % 15 = e by omega]; rfl) (fun e he => by unfold M210.get; rw [show (8 * 15 + e) / 15 = 8 by omega, show (8 * 15 + e) % 15 = e by omega]; rfl)
    · exact hsubq 9 (by omega) x.m9 y.m9 (fun e he => by unfold M210.get; rw [show (9 * 15 + e) / 15 = 9 by omega, show (9 * 15 + e) % 15 = e by omega]; rfl) (fun e he => by unfold M210.get; rw [show (9 * 15 + e) / 15 = 9 by omega, show (9 * 15 + e) % 15 = e by omega]; rfl)
    · exact hsubq 10 (by omega) x.m10 y.m10 (fun e he => by unfold M210.get; rw [show (10 * 15 + e) / 15 = 10 by omega, show (10 * 15 + e) % 15 = e by omega]; rfl) (fun e he => by unfold M210.get; rw [show (10 * 15 + e) / 15 = 10 by omega, show (10 * 15 + e) % 15 = e by omega]; rfl)
    · exact hsubq 11 (by omega) x.m11 y.m11 (fun e he => by unfold M210.get; rw [show (11 * 15 + e) / 15 = 11 by omega, show (11 * 15 + e) % 15 = e by omega]; rfl) (fun e he => by unfold M210.get; rw [show (11 * 15 + e) / 15 = 11 by omega, show (11 * 15 + e) % 15 = e by omega]; rfl)
    · exact hsubq 12 (by omega) x.m12 y.m12 (fun e he => by unfold M210.get; rw [show (12 * 15 + e) / 15 = 12 by omega, show (12 * 15 + e) % 15 = e by omega]; rfl) (fun e he => by unfold M210.get; rw [show (12 * 15 + e) / 15 = 12 by omega, show (12 * 15 + e) % 15 = e by omega]; rfl)
    · exact hsubq 13 (by omega) x.m13 y.m13 (fun e he => by unfold M210.get; rw [show (13 * 15 + e) / 15 = 13 by omega, show (13 * 15 + e) % 15 = e by omega]; rfl) (fun e he => by unfold M210.get; rw [show (13 * 15 + e) / 15 = 13 by omega, show (13 * 15 + e) % 15 = e by omega]; rfl)

lemma M210.sub_refl (x : M210) : x.sub x = true :=
  (M210.sub_iff x x).mpr (fun _ _ h => h)

lemma M210.sub_trans {x y z : M210} (hxy : x.sub y = true) (hyz : y.sub z = true) :
    x.sub z = true :=
  (M210.sub_iff x z).mpr (fun i hi hx => (M210.sub_iff y z).mp hyz i hi ((M210.sub_iff x y).mp hxy i hi hx))

lemma M210.and_sub_left (x y : M210) : (x.and y).sub x = true := by
  rw [M210.sub_iff]; intro i hi h; rw [M210.get_and _ _ hi, Bool.and_eq_true] at h; exact h.1

lemma M210.and_sub_right (x y : M210) : (x.and y).sub y = true := by
  rw [M210.sub_iff]; intro i hi h; rw [M210.get_and _ _ hi, Bool.and_eq_true] at h; exact h.2

lemma M210.sub_and {b x y : M210} (hx : b.sub x = true) (hy : b.sub y = true) :
    b.sub (x.and y) = true := by
  rw [M210.sub_iff]; intro i hi hb
  rw [M210.get_and _ _ hi, Bool.and_eq_true]
  exact ⟨(M210.sub_iff b x).mp hx i hi hb, (M210.sub_iff b y).mp hy i hi hb⟩

lemma M210.full_get {i : Nat} (_hi : i < 210) : fullM210.get i = true := by
  simp only [M210.get, fullM210, fullG15, G15.get]
  split <;> split <;> rfl

lemma M210.pop_eq_sum (x : M210) :
    x.pop = ∑ i ∈ Finset.range 210, if x.get i then 1 else 0 := by
  have hblk : ∀ (q : Nat) (g : G15), (∀ r < 15, g.get r = x.get (15 * q + r)) →
      g.pop = ∑ r ∈ Finset.range 15, if x.get (15 * q + r) then 1 else 0 := by
    intro q g hg
    rw [G15.pop_eq_sum]
    exact Finset.sum_congr rfl (fun r hr => by rw [hg r (Finset.mem_range.mp hr)])
  have h210 : (∑ i ∈ Finset.range (14 * 15), if x.get i then 1 else 0) =
      ∑ q ∈ Finset.range 14, ∑ r ∈ Finset.range 15, if x.get (15 * q + r) then 1 else 0 := by
    clear hblk
    have key : ∀ n, (∑ i ∈ Finset.range (n * 15), if x.get i then 1 else 0) =
        ∑ q ∈ Finset.range n, ∑ r ∈ Finset.range 15, if x.get (15 * q + r) then 1 else 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hcon : (∑ r ∈ Finset.range 15, if x.get (n * 15 + r) then 1 else 0) =
            ∑ r ∈ Finset.range 15, if x.get (15 * n + r) then 1 else 0 :=
          Finset.sum_congr rfl (fun r _ => by rw [Nat.mul_comm n 15])
        rw [Nat.succ_mul, Finset.sum_range_add, ih,
          Finset.sum_range_succ (fun q => ∑ r ∈ Finset.range 15, if x.get (15 * q + r) then 1 else 0), hcon]
    exact key 14
  change x.pop = ∑ i ∈ Finset.range (14 * 15), if x.get i then 1 else 0
  rw [h210]
  simp only [M210.pop]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have b0 := hblk 0 x.m0 (fun r hr => by unfold M210.get; rw [show (15 * 0 + r) / 15 = 0 by omega, show (15 * 0 + r) % 15 = r by omega]; rfl)
  have b1 := hblk 1 x.m1 (fun r hr => by unfold M210.get; rw [show (15 * 1 + r) / 15 = 1 by omega, show (15 * 1 + r) % 15 = r by omega]; rfl)
  have b2 := hblk 2 x.m2 (fun r hr => by unfold M210.get; rw [show (15 * 2 + r) / 15 = 2 by omega, show (15 * 2 + r) % 15 = r by omega]; rfl)
  have b3 := hblk 3 x.m3 (fun r hr => by unfold M210.get; rw [show (15 * 3 + r) / 15 = 3 by omega, show (15 * 3 + r) % 15 = r by omega]; rfl)
  have b4 := hblk 4 x.m4 (fun r hr => by unfold M210.get; rw [show (15 * 4 + r) / 15 = 4 by omega, show (15 * 4 + r) % 15 = r by omega]; rfl)
  have b5 := hblk 5 x.m5 (fun r hr => by unfold M210.get; rw [show (15 * 5 + r) / 15 = 5 by omega, show (15 * 5 + r) % 15 = r by omega]; rfl)
  have b6 := hblk 6 x.m6 (fun r hr => by unfold M210.get; rw [show (15 * 6 + r) / 15 = 6 by omega, show (15 * 6 + r) % 15 = r by omega]; rfl)
  have b7 := hblk 7 x.m7 (fun r hr => by unfold M210.get; rw [show (15 * 7 + r) / 15 = 7 by omega, show (15 * 7 + r) % 15 = r by omega]; rfl)
  have b8 := hblk 8 x.m8 (fun r hr => by unfold M210.get; rw [show (15 * 8 + r) / 15 = 8 by omega, show (15 * 8 + r) % 15 = r by omega]; rfl)
  have b9 := hblk 9 x.m9 (fun r hr => by unfold M210.get; rw [show (15 * 9 + r) / 15 = 9 by omega, show (15 * 9 + r) % 15 = r by omega]; rfl)
  have b10 := hblk 10 x.m10 (fun r hr => by unfold M210.get; rw [show (15 * 10 + r) / 15 = 10 by omega, show (15 * 10 + r) % 15 = r by omega]; rfl)
  have b11 := hblk 11 x.m11 (fun r hr => by unfold M210.get; rw [show (15 * 11 + r) / 15 = 11 by omega, show (15 * 11 + r) % 15 = r by omega]; rfl)
  have b12 := hblk 12 x.m12 (fun r hr => by unfold M210.get; rw [show (15 * 12 + r) / 15 = 12 by omega, show (15 * 12 + r) % 15 = r by omega]; rfl)
  have b13 := hblk 13 x.m13 (fun r hr => by unfold M210.get; rw [show (15 * 13 + r) / 15 = 13 by omega, show (15 * 13 + r) % 15 = r by omega]; rfl)
  rw [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13]

lemma M210.pop_le_of_sub {x y : M210} (h : x.sub y = true) : x.pop ≤ y.pop := by
  rw [M210.pop_eq_sum, M210.pop_eq_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases hxi : x.get i = true
  · simp [hxi, (M210.sub_iff x y).mp h i hi hxi]
  · simp [hxi]

def M210.ofFn (f : Nat → Bool) : M210 :=
  let mk (base : Nat) : G15 :=
    ⟨f base, f (base + 1), f (base + 2), f (base + 3), f (base + 4),
     f (base + 5), f (base + 6), f (base + 7), f (base + 8), f (base + 9),
     f (base + 10), f (base + 11), f (base + 12), f (base + 13), f (base + 14)⟩
  ⟨mk 0, mk 15, mk 30, mk 45, mk 60, mk 75, mk 90,
   mk 105, mk 120, mk 135, mk 150, mk 165, mk 180, mk 195⟩

lemma M210.ofFn_get (f : Nat → Bool) {i : Nat} (hi : i < 210) :
    (M210.ofFn f).get i = f i := by
  have g_get : ∀ b r, r < 15 → (G15.mk (f b) (f (b + 1)) (f (b + 2)) (f (b + 3)) (f (b + 4))
      (f (b + 5)) (f (b + 6)) (f (b + 7)) (f (b + 8)) (f (b + 9))
      (f (b + 10)) (f (b + 11)) (f (b + 12)) (f (b + 13)) (f (b + 14))).get r = f (b + r) := by
    intro b r hr
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
      r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [G15.get]
  have hr : i % 15 < 15 := Nat.mod_lt _ (by omega)
  simp only [M210.get, M210.ofFn]
  rcases (by omega : i / 15 = 0 ∨ i / 15 = 1 ∨ i / 15 = 2 ∨ i / 15 = 3 ∨ i / 15 = 4 ∨
    i / 15 = 5 ∨ i / 15 = 6 ∨ i / 15 = 7 ∨ i / 15 = 8 ∨ i / 15 = 9 ∨ i / 15 = 10 ∨
    i / 15 = 11 ∨ i / 15 = 12 ∨ i / 15 = 13) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  · simp only [h, g_get _ _ hr]
    congr 1; omega

/-! ## 2. `buildAllowTable` & `gmaskAllow` Semantics -/

private theorem buildAllowTable_spec_ok :
    (List.range 4).all (fun c =>
      (List.range 15).all (fun e =>
        let uv := pairs6[e]!
        (List.range 210).all (fun ri =>
          ((buildAllowTable.get c).get e).get ri ==
            ((getRBool ri).get c || (getRBool ri).get (4 + uv.1) || (getRBool ri).get (4 + uv.2))))) = true := by
  decide +kernel

lemma buildAllowTable_get_spec {c e ri : Nat} (hc : c < 4) (he : e < 15) (hri : ri < 210) :
    ((buildAllowTable.get c).get e).get ri =
      let uv := pairs6[e]!
      ((getRBool ri).get c || (getRBool ri).get (4 + uv.1) || (getRBool ri).get (4 + uv.2)) := by
  have h := buildAllowTable_spec_ok
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h c hc e he ri hri

lemma gmaskAllow_iff (tbl : Vec8 (Vec16 M210)) (c gm : Nat) {ri : Nat} (hri : ri < 210) :
    (gmaskAllow tbl c gm).get ri = true ↔
      ∀ e < 15, bitAt gm e = true → ((tbl.get c).get e).get ri = true := by
  have hgo : ∀ (e : Nat) (_he : e ≤ 15) (acc : M210),
      (gmaskAllow.go (tbl.get c) (G15.ofNat gm) e acc).get ri = true ↔
        acc.get ri = true ∧ ∀ e' < e, bitAt gm e' = true → ((tbl.get c).get e').get ri = true := by
    intro e
    induction e with
    | zero =>
      intro _ acc
      simp [gmaskAllow.go]
    | succ e' ih =>
      intro he acc
      simp only [gmaskAllow.go]
      rw [G15.ofNat_get gm (by omega)]
      rw [ih (by omega)]
      by_cases hbit : bitAt gm e' = true
      · simp only [hbit, ↓reduceIte, M210.get_and _ _ hri, Bool.and_eq_true]
        constructor
        · rintro ⟨⟨hacc, he'⟩, hlt⟩
          refine ⟨hacc, fun k hk hbk => ?_⟩
          rcases (by omega : k < e' ∨ k = e') with hkl | rfl
          · exact hlt k hkl hbk
          · exact he'
        · rintro ⟨hacc, hlt⟩
          exact ⟨⟨hacc, hlt e' (by omega) hbit⟩, fun k hk => hlt k (by omega)⟩
      · have hbitf : bitAt gm e' = false := Bool.eq_false_iff.mpr hbit
        simp only [hbitf, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨hacc, hlt⟩
          refine ⟨hacc, fun k hk hbk => ?_⟩
          rcases (by omega : k < e' ∨ k = e') with hkl | rfl
          · exact hlt k hkl hbk
          · simp [hbitf] at hbk
        · rintro ⟨hacc, hlt⟩
          exact ⟨hacc, fun k hk => hlt k (by omega)⟩
  have h0 := hgo 15 (le_refl _) fullM210
  simp only [M210.full_get hri, true_and] at h0
  exact h0

lemma gmaskAllow_mono (tbl : Vec8 (Vec16 M210)) (c : Nat) {m gm : Nat} (hsub : isSub15 m gm) :
    (gmaskAllow tbl c gm).sub (gmaskAllow tbl c m) = true := by
  rw [M210.sub_iff]
  intro ri hri hgm
  rw [gmaskAllow_iff tbl c m hri]
  intro e he hm
  exact (gmaskAllow_iff tbl c gm hri).mp hgm e he (hsub e he hm)

/-! ## 3. Perm4, Perm6, `permB10`, `permG15`, and `minMasks` Transposition Closure -/

def idPerm4 : Nat := 228
def idPerm6 : Nat := 181896

def encPerm4 (f : Nat → Nat) : Nat := f 0 + 4 * f 1 + 16 * f 2 + 64 * f 3
def encPerm6 (f : Nat → Nat) : Nat :=
  f 0 + 8 * f 1 + 64 * f 2 + 512 * f 3 + 4096 * f 4 + 32768 * f 5

private theorem idPerm_spec_ok :
    (isPerm4 idPerm4 && isPerm6 idPerm6 &&
     (List.range 4).all (fun i => (decPerm4 idPerm4).get i == i) &&
     (List.range 6).all (fun i => (decPerm6 idPerm6).get i == i)) = true := by
  decide +kernel

lemma isPerm4_id : isPerm4 idPerm4 = true := by
  have h := idPerm_spec_ok
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

lemma isPerm6_id : isPerm6 idPerm6 = true := by
  have h := idPerm_spec_ok
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2

lemma decPerm4_id {i : Nat} (hi : i < 4) : (decPerm4 idPerm4).get i = i := by
  have h := idPerm_spec_ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h.1.2 i hi

lemma decPerm6_id {i : Nat} (hi : i < 6) : (decPerm6 idPerm6).get i = i := by
  have h := idPerm_spec_ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h.2 i hi

private theorem isPerm4_lt_ok :
    (List.range 256).all (fun c =>
      !(isPerm4 c) || (List.range 4).all (fun i => (decPerm4 c).get i < 4)) = true := by
  decide +kernel

lemma isPerm4_lt {p4 : Nat} (hp : isPerm4 p4 = true) {i : Nat} (hi : i < 4) :
    (decPerm4 p4).get i < 4 := by
  have hp_lt : p4 < 256 := by
    have hp' := hp
    simp only [isPerm4, Bool.and_eq_true, decide_eq_true_eq] at hp'
    exact hp'.1.1.1.1.1.1
  have h := isPerm4_lt_ok
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  rcases h p4 hp_lt with hf | hlt
  · simp [hp] at hf
  · exact hlt i hi

lemma isPerm6_lt {p6 : Nat} (hp : isPerm6 p6 = true) {i : Nat} (hi : i < 6) :
    (decPerm6 p6).get i < 6 := by
  simp only [isPerm6, Bool.and_eq_true, decide_eq_true_eq] at hp
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  · exact hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

lemma isPerm4_inj {p4 : Nat} (hp : isPerm4 p4 = true) {i j : Nat}
    (hi : i < 4) (hj : j < 4) (heq : (decPerm4 p4).get i = (decPerm4 p4).get j) : i = j := by
  simp only [isPerm4, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
  first | rfl | (exfalso; simp_all [Vec8.get])

lemma isPerm6_inj {p6 : Nat} (hp : isPerm6 p6 = true) {i j : Nat}
    (hi : i < 6) (hj : j < 6) (heq : (decPerm6 p6).get i = (decPerm6 p6).get j) : i = j := by
  simp only [isPerm6, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | rfl | (exfalso; simp_all [Vec8.get])

noncomputable def perm4Equiv (p4 : Nat) (hp : isPerm4 p4 = true) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (fun i => ⟨(decPerm4 p4).get i.1, isPerm4_lt hp i.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij =>
      Fin.ext (isPerm4_inj hp i.2 j.2 (Fin.mk.inj hij)), rfl⟩)

noncomputable def perm6Equiv (p6 : Nat) (hp : isPerm6 p6 = true) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (fun i => ⟨(decPerm6 p6).get i.1, isPerm6_lt hp i.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij =>
      Fin.ext (isPerm6_inj hp i.2 j.2 (Fin.mk.inj hij)), rfl⟩)

lemma decPerm4_encPerm4 {f : Nat → Nat} (hf : ∀ i < 4, f i < 4) {i : Nat} (hi : i < 4) :
    (decPerm4 (encPerm4 f)).get i = f i := by
  have h0 := hf 0 (by omega); have h1 := hf 1 (by omega)
  have h2 := hf 2 (by omega); have h3 := hf 3 (by omega)
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
  · simp [decPerm4, encPerm4, Vec8.get]; omega

lemma decPerm6_encPerm6 {f : Nat → Nat} (hf : ∀ i < 6, f i < 6) {i : Nat} (hi : i < 6) :
    (decPerm6 (encPerm6 f)).get i = f i := by
  have h0 := hf 0 (by omega); have h1 := hf 1 (by omega)
  have h2 := hf 2 (by omega); have h3 := hf 3 (by omega)
  have h4 := hf 4 (by omega); have h5 := hf 5 (by omega)
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [decPerm6, encPerm6, Vec8.get]; omega

lemma encPerm4_isPerm4 {f : Fin 4 → Fin 4} (hinj : Function.Injective f) :
    isPerm4 (encPerm4 (fun i => if h : i < 4 then (f ⟨i, h⟩).1 else 0)) = true := by
  let g := fun i => if h : i < 4 then (f ⟨i, h⟩).1 else 0
  have hg : ∀ i < 4, g i < 4 := fun i hi => by simp [g, hi]
  have henc : encPerm4 g < 256 := by
    have h0 := hg 0 (by omega); have h1 := hg 1 (by omega)
    have h2 := hg 2 (by omega); have h3 := hg 3 (by omega)
    simp only [encPerm4]; omega
  simp only [isPerm4, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  refine ⟨⟨⟨⟨⟨⟨henc, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
  · intro heq
    have h0 : (decPerm4 (encPerm4 g)).get 0 = g 0 := decPerm4_encPerm4 hg (by omega)
    have h1 : (decPerm4 (encPerm4 g)).get 1 = g 1 := decPerm4_encPerm4 hg (by omega)
    have h2 : (decPerm4 (encPerm4 g)).get 2 = g 2 := decPerm4_encPerm4 hg (by omega)
    have h3 : (decPerm4 (encPerm4 g)).get 3 = g 3 := decPerm4_encPerm4 hg (by omega)
    simp only [Vec8.get, g] at h0 h1 h2 h3
    try rw [h0] at heq
    try rw [h1] at heq
    try rw [h2] at heq
    try rw [h3] at heq
    split_ifs at heq <;> first | omega | (have hf := hinj (Fin.ext (by assumption)); simp at hf)

lemma encPerm6_isPerm6 {f : Fin 6 → Fin 6} (hinj : Function.Injective f) :
    isPerm6 (encPerm6 (fun i => if h : i < 6 then (f ⟨i, h⟩).1 else 0)) = true := by
  let g := fun i => if h : i < 6 then (f ⟨i, h⟩).1 else 0
  have hg : ∀ i < 6, g i < 6 := fun i hi => by simp [g, hi]
  have hc : ∀ i (hi : i < 6), (decPerm6 (encPerm6 g)).get i = (f ⟨i, hi⟩).1 := fun i hi => by
    rw [decPerm6_encPerm6 hg hi]; simp [g, hi]
  have hd : ∀ i j (hi : i < 6) (hj : j < 6), i ≠ j →
      (decPerm6 (encPerm6 g)).get i ≠ (decPerm6 (encPerm6 g)).get j := by
    intro i j hi hj hne heq
    rw [hc i hi, hc j hj] at heq
    have hf := hinj (Fin.ext heq)
    simp [hne] at hf
  have hlt0 := hc 0 (by omega) ▸ (f ⟨0, by omega⟩).2
  have hlt1 := hc 1 (by omega) ▸ (f ⟨1, by omega⟩).2
  have hlt2 := hc 2 (by omega) ▸ (f ⟨2, by omega⟩).2
  have hlt3 := hc 3 (by omega) ▸ (f ⟨3, by omega⟩).2
  have hlt4 := hc 4 (by omega) ▸ (f ⟨4, by omega⟩).2
  have hlt5 := hc 5 (by omega) ▸ (f ⟨5, by omega⟩).2
  simp only [isPerm6, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt0, hlt1⟩, hlt2⟩, hlt3⟩, hlt4⟩, hlt5⟩,
    hd 0 1 (by omega) (by omega) (by omega)⟩, hd 0 2 (by omega) (by omega) (by omega)⟩,
    hd 0 3 (by omega) (by omega) (by omega)⟩, hd 0 4 (by omega) (by omega) (by omega)⟩,
    hd 0 5 (by omega) (by omega) (by omega)⟩, hd 1 2 (by omega) (by omega) (by omega)⟩,
    hd 1 3 (by omega) (by omega) (by omega)⟩, hd 1 4 (by omega) (by omega) (by omega)⟩,
    hd 1 5 (by omega) (by omega) (by omega)⟩, hd 2 3 (by omega) (by omega) (by omega)⟩,
    hd 2 4 (by omega) (by omega) (by omega)⟩, hd 2 5 (by omega) (by omega) (by omega)⟩,
    hd 3 4 (by omega) (by omega) (by omega)⟩, hd 3 5 (by omega) (by omega) (by omega)⟩,
    hd 4 5 (by omega) (by omega) (by omega)⟩

noncomputable def invPerm4 (p4 : Nat) (hp4 : isPerm4 p4 = true) : Nat :=
  encPerm4 (fun i => if h : i < 4 then ((perm4Equiv p4 hp4).symm ⟨i, h⟩).1 else 0)

noncomputable def invPerm6 (p6 : Nat) (hp6 : isPerm6 p6 = true) : Nat :=
  encPerm6 (fun i => if h : i < 6 then ((perm6Equiv p6 hp6).symm ⟨i, h⟩).1 else 0)

lemma invPerm4_isPerm4 (p4 : Nat) (hp4 : isPerm4 p4 = true) : isPerm4 (invPerm4 p4 hp4) = true :=
  encPerm4_isPerm4 (perm4Equiv p4 hp4).symm.injective

lemma invPerm6_isPerm6 (p6 : Nat) (hp6 : isPerm6 p6 = true) : isPerm6 (invPerm6 p6 hp6) = true :=
  encPerm6_isPerm6 (perm6Equiv p6 hp6).symm.injective

lemma invPerm4_left {p4 : Nat} (hp4 : isPerm4 p4 = true) {i : Nat} (hi : i < 4) :
    (decPerm4 (invPerm4 p4 hp4)).get ((decPerm4 p4).get i) = i := by
  have hlt := isPerm4_lt hp4 hi
  rw [invPerm4, decPerm4_encPerm4 (fun k hk => by simp [hk]) hlt]
  simp only [hlt, ↓reduceDIte]
  change ((perm4Equiv p4 hp4).symm (perm4Equiv p4 hp4 ⟨i, hi⟩)).1 = i
  simp

lemma invPerm4_right {p4 : Nat} (hp4 : isPerm4 p4 = true) {j : Nat} (hj : j < 4) :
    (decPerm4 p4).get ((decPerm4 (invPerm4 p4 hp4)).get j) = j := by
  rw [invPerm4, decPerm4_encPerm4 (fun k hk => by simp [hk]) hj]
  simp only [hj, ↓reduceDIte]
  change (perm4Equiv p4 hp4 ((perm4Equiv p4 hp4).symm ⟨j, hj⟩)).1 = j
  simp

lemma invPerm6_left {p6 : Nat} (hp6 : isPerm6 p6 = true) {i : Nat} (hi : i < 6) :
    (decPerm6 (invPerm6 p6 hp6)).get ((decPerm6 p6).get i) = i := by
  have hlt := isPerm6_lt hp6 hi
  rw [invPerm6, decPerm6_encPerm6 (fun k hk => by simp [hk]) hlt]
  simp only [hlt, ↓reduceDIte]
  change ((perm6Equiv p6 hp6).symm (perm6Equiv p6 hp6 ⟨i, hi⟩)).1 = i
  simp

lemma invPerm6_right {p6 : Nat} (hp6 : isPerm6 p6 = true) {j : Nat} (hj : j < 6) :
    (decPerm6 p6).get ((decPerm6 (invPerm6 p6 hp6)).get j) = j := by
  rw [invPerm6, decPerm6_encPerm6 (fun k hk => by simp [hk]) hj]
  simp only [hj, ↓reduceDIte]
  change (perm6Equiv p6 hp6 ((perm6Equiv p6 hp6).symm ⟨j, hj⟩)).1 = j
  simp

def compPerm4 (q4 p4 : Nat) : Nat :=
  encPerm4 (fun i => (decPerm4 q4).get ((decPerm4 p4).get i))

def compPerm6 (q6 p6 : Nat) : Nat :=
  encPerm6 (fun i => (decPerm6 q6).get ((decPerm6 p6).get i))

lemma compPerm4_spec {q4 p4 : Nat} (hq : isPerm4 q4 = true) (hp : isPerm4 p4 = true) :
    isPerm4 (compPerm4 q4 p4) = true ∧
    ∀ i < 4, (decPerm4 (compPerm4 q4 p4)).get i = (decPerm4 q4).get ((decPerm4 p4).get i) := by
  let f : Fin 4 → Fin 4 := fun i => perm4Equiv q4 hq (perm4Equiv p4 hp i)
  have hlt : ∀ k < 4, (decPerm4 q4).get ((decPerm4 p4).get k) < 4 :=
    fun k hk => isPerm4_lt hq (isPerm4_lt hp hk)
  have hcomp_eq : compPerm4 q4 p4 = encPerm4 (fun i => if h : i < 4 then (f ⟨i, h⟩).1 else 0) := by
    simp only [compPerm4, encPerm4, f, perm4Equiv, Equiv.ofBijective_apply]
    simp
  refine ⟨?_, fun i hi => decPerm4_encPerm4 hlt hi⟩
  rw [hcomp_eq]
  exact encPerm4_isPerm4 ((perm4Equiv q4 hq).injective.comp (perm4Equiv p4 hp).injective)

lemma compPerm6_spec {q6 p6 : Nat} (hq : isPerm6 q6 = true) (hp : isPerm6 p6 = true) :
    isPerm6 (compPerm6 q6 p6) = true ∧
    ∀ i < 6, (decPerm6 (compPerm6 q6 p6)).get i = (decPerm6 q6).get ((decPerm6 p6).get i) := by
  let f : Fin 6 → Fin 6 := fun i => perm6Equiv q6 hq (perm6Equiv p6 hp i)
  have hlt : ∀ k < 6, (decPerm6 q6).get ((decPerm6 p6).get k) < 6 :=
    fun k hk => isPerm6_lt hq (isPerm6_lt hp hk)
  have hcomp_eq : compPerm6 q6 p6 = encPerm6 (fun i => if h : i < 6 then (f ⟨i, h⟩).1 else 0) := by
    simp only [compPerm6, encPerm6, f, perm6Equiv, Equiv.ofBijective_apply]
    simp
  refine ⟨?_, fun i hi => decPerm6_encPerm6 hlt hi⟩
  rw [hcomp_eq]
  exact encPerm6_isPerm6 ((perm6Equiv q6 hq).injective.comp (perm6Equiv p6 hp).injective)

lemma permB10_get {p4 p6 : Nat} (hp4 : isPerm4 p4 = true) (hp6 : isPerm6 p6 = true)
    (rb : B10) {j : Nat} (hj : j < 10) :
    (permB10 (decPerm4 p4) (decPerm6 p6) rb).get j =
      rb.get (if j < 4 then (decPerm4 (invPerm4 p4 hp4)).get j
              else 4 + (decPerm6 (invPerm6 p6 hp6)).get (j - 4)) := by
  let f : Nat → Nat := fun i => if i < 4 then (decPerm4 p4).get i else 4 + (decPerm6 p6).get (i - 4)
  let invf : Nat → Nat := fun j =>
    if j < 4 then (decPerm4 (invPerm4 p4 hp4)).get j else 4 + (decPerm6 (invPerm6 p6 hp6)).get (j - 4)
  have hf_lt : ∀ i < 10, f i < 10 := fun i hi => by
    by_cases hi4 : i < 4
    · simp only [f, hi4, ↓reduceIte]; have := isPerm4_lt hp4 hi4; omega
    · simp only [f, hi4, ↓reduceIte]; have := isPerm6_lt hp6 (by omega : i - 4 < 6); omega
  have hinv_lt : ∀ k < 10, invf k < 10 := fun k hk => by
    by_cases hk4 : k < 4
    · simp only [invf, hk4, ↓reduceIte]; have := isPerm4_lt (invPerm4_isPerm4 p4 hp4) hk4; omega
    · simp only [invf, hk4, ↓reduceIte]; have := isPerm6_lt (invPerm6_isPerm6 p6 hp6) (by omega : k - 4 < 6); omega
  have hinv_left : ∀ i < 10, invf (f i) = i := fun i hi => by
    by_cases hi4 : i < 4
    · have hfi4 : f i < 4 := by simp only [f, hi4, ↓reduceIte]; exact isPerm4_lt hp4 hi4
      simp only [f, invf, hi4, ↓reduceIte] at hfi4 ⊢
      rw [if_pos hfi4, invPerm4_left hp4 hi4]
    · have hfi4 : ¬ f i < 4 := by simp only [f, hi4, ↓reduceIte]; omega
      simp only [f, invf, hi4, ↓reduceIte] at hfi4 ⊢
      rw [if_neg hfi4]
      have hsub : 4 + (decPerm6 p6).get (i - 4) - 4 = (decPerm6 p6).get (i - 4) := by omega
      rw [hsub, invPerm6_left hp6 (by omega)]
      omega
  have hinv_right : ∀ k < 10, f (invf k) = k := fun k hk => by
    by_cases hk4 : k < 4
    · have hik4 : invf k < 4 := by
        simp only [invf, hk4, ↓reduceIte]; exact isPerm4_lt (invPerm4_isPerm4 p4 hp4) hk4
      simp only [invf, f, hk4, ↓reduceIte] at hik4 ⊢
      rw [if_pos hik4, invPerm4_right hp4 hk4]
    · have hik4 : ¬ invf k < 4 := by simp only [invf, hk4, ↓reduceIte]; omega
      simp only [invf, f, hk4, ↓reduceIte] at hik4 ⊢
      rw [if_neg hik4]
      have hsub : 4 + (decPerm6 (invPerm6 p6 hp6)).get (k - 4) - 4 = (decPerm6 (invPerm6 p6 hp6)).get (k - 4) := by omega
      rw [hsub, invPerm6_right hp6 (by omega)]
      omega
  have hgo : ∀ i (acc : B10), i ≤ 10 →
      (∀ k < 10, invf k < i → acc.get k = false) →
      ∀ k < 10, (permB10.go rb f i acc).get k =
        if invf k < i then rb.get (invf k) else acc.get k := by
    intro i
    induction i with
    | zero =>
      intro acc _ _ k _
      unfold permB10.go; simp
    | succ i' ih =>
      intro acc hi hacc k hk
      unfold permB10.go
      by_cases hrbi : rb.get i' = true
      · rw [if_pos hrbi, ih (acc.set (f i') true) (by omega) (fun m hm hmge => ?_) k hk]
        · by_cases hmk : invf k = i'
          · have hfi : f i' = k := by rw [← hmk, hinv_right k hk]
            rw [if_neg (by omega : ¬ (invf k < i')), if_pos (by omega : invf k < i' + 1),
              hfi, B10.get_set_same _ hk, hmk, hrbi]
          · have hne : f i' ≠ k := fun h => hmk (by rw [← h, hinv_left i' (by omega)])
            rw [B10.get_set_ne _ (hf_lt i' (by omega)) hk hne]
            rcases (by omega : invf k < i' ∨ i' + 1 ≤ invf k) with h1 | h2
            · simp [h1, show invf k < i' + 1 by omega]
            · simp [show ¬(invf k < i') by omega, show ¬(invf k < i' + 1) by omega]
        · have hne : f i' ≠ m := fun h => by
            have := hinv_left i' (by omega)
            rw [h] at this; omega
          rw [B10.get_set_ne _ (hf_lt i' (by omega)) hm hne]
          exact hacc m hm (by omega)
      · have hrbif : rb.get i' = false := Bool.eq_false_iff.mpr hrbi
        rw [if_neg (by simp [hrbif]), ih acc (by omega) (fun m hm hmge => hacc m hm (by omega)) k hk]
        by_cases hmk : invf k = i'
        · rw [if_neg (by omega : ¬ (invf k < i')), if_pos (by omega : invf k < i' + 1),
            hacc k hk (by omega), hmk, hrbif]
        · rcases (by omega : invf k < i' ∨ i' + 1 ≤ invf k) with h1 | h2
          · simp [h1, show invf k < i' + 1 by omega]
          · simp [show ¬(invf k < i') by omega, show ¬(invf k < i' + 1) by omega]
  have h0 := hgo 10 ⟨false,false,false,false,false,false,false,false,false,false⟩ (le_refl _)
    (fun k _ _ => by simp only [B10.get]; split <;> rfl) j hj
  rw [if_pos (hinv_lt j hj)] at h0
  exact h0

lemma permB10_count {p4 p6 : Nat} (hp4 : isPerm4 p4 = true) (hp6 : isPerm6 p6 = true) (rb : B10) :
    (permB10 (decPerm4 p4) (decPerm6 p6) rb).count = rb.count := by
  let f : Fin 10 → Fin 10 := fun i =>
    if h : i.1 < 4 then ⟨(decPerm4 p4).get i.1, by have := isPerm4_lt hp4 h; omega⟩
    else ⟨4 + (decPerm6 p6).get (i.1 - 4), by have := isPerm6_lt hp6 (by omega : i.1 - 4 < 6); omega⟩
  let invf : Fin 10 → Fin 10 := fun j =>
    if h : j.1 < 4 then ⟨(decPerm4 (invPerm4 p4 hp4)).get j.1, by have := isPerm4_lt (invPerm4_isPerm4 p4 hp4) h; omega⟩
    else ⟨4 + (decPerm6 (invPerm6 p6 hp6)).get (j.1 - 4), by have := isPerm6_lt (invPerm6_isPerm6 p6 hp6) (by omega : j.1 - 4 < 6); omega⟩
  have hinv_inj : Function.Bijective invf := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => ?_, rfl⟩
    by_cases ha : a.1 < 4 <;> by_cases hb : b.1 < 4
    · simp only [invf, ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab
      exact Fin.ext (isPerm4_inj (invPerm4_isPerm4 p4 hp4) ha hb hab)
    · simp only [invf, ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab
      have := isPerm4_lt (invPerm4_isPerm4 p4 hp4) ha; omega
    · simp only [invf, ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab
      have := isPerm4_lt (invPerm4_isPerm4 p4 hp4) hb; omega
    · simp only [invf, ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab
      have heq := isPerm6_inj (invPerm6_isPerm6 p6 hp6) (by omega : a.1 - 4 < 6) (by omega : b.1 - 4 < 6) (by omega)
      exact Fin.ext (by omega)
  rw [B10.count_eq_sum, B10.count_eq_sum]
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_bijective invf hinv_inj _ _ (fun j => ?_)
  rw [permB10_get hp4 hp6 rb j.2]
  by_cases hj4 : j.1 < 4
  · simp [invf, hj4]
  · simp [invf, hj4]

lemma permB10_comp {q4 q6 p4 p6 : Nat} (hq4 : isPerm4 q4 = true) (hq6 : isPerm6 q6 = true)
    (hp4 : isPerm4 p4 = true) (hp6 : isPerm6 p6 = true) (rb : B10) :
    permB10 (decPerm4 q4) (decPerm6 q6) (permB10 (decPerm4 p4) (decPerm6 p6) rb) =
      permB10 (decPerm4 (compPerm4 q4 p4)) (decPerm6 (compPerm6 q6 p6)) rb := by
  have hc4 := compPerm4_spec hq4 hp4
  have hc6 := compPerm6_spec hq6 hp6
  apply B10.ext; intro j hj
  rw [permB10_get hq4 hq6 _ hj, permB10_get hc4.1 hc6.1 rb hj]
  by_cases hj4 : j < 4
  · have hij4 : (decPerm4 (invPerm4 q4 hq4)).get j < 4 := isPerm4_lt (invPerm4_isPerm4 q4 hq4) hj4
    rw [if_pos hj4, if_pos hj4, permB10_get hp4 hp6 rb (by omega), if_pos hij4]
    have hcomp_inv : (decPerm4 (invPerm4 (compPerm4 q4 p4) hc4.1)).get j =
        (decPerm4 (invPerm4 p4 hp4)).get ((decPerm4 (invPerm4 q4 hq4)).get j) := by
      apply isPerm4_inj hc4.1 (isPerm4_lt (invPerm4_isPerm4 _ hc4.1) hj4)
        (isPerm4_lt (invPerm4_isPerm4 p4 hp4) hij4)
      rw [invPerm4_right hc4.1 hj4, hc4.2 _ (isPerm4_lt (invPerm4_isPerm4 p4 hp4) hij4),
          invPerm4_right hp4 hij4, invPerm4_right hq4 hj4]
    rw [hcomp_inv]
  · have hij4 : ¬ 4 + (decPerm6 (invPerm6 q6 hq6)).get (j - 4) < 4 := by omega
    have hj6 : j - 4 < 6 := by omega
    have hqlt : (decPerm6 (invPerm6 q6 hq6)).get (j - 4) < 6 :=
      isPerm6_lt (invPerm6_isPerm6 q6 hq6) hj6
    rw [if_neg hj4, if_neg hj4, permB10_get hp4 hp6 rb (by omega), if_neg hij4]
    have hsub : 4 + (decPerm6 (invPerm6 q6 hq6)).get (j - 4) - 4 =
        (decPerm6 (invPerm6 q6 hq6)).get (j - 4) := by omega
    rw [hsub]
    have hcomp_inv : (decPerm6 (invPerm6 (compPerm6 q6 p6) hc6.1)).get (j - 4) =
        (decPerm6 (invPerm6 p6 hp6)).get ((decPerm6 (invPerm6 q6 hq6)).get (j - 4)) := by
      apply isPerm6_inj hc6.1 (isPerm6_lt (invPerm6_isPerm6 _ hc6.1) hj6)
        (isPerm6_lt (invPerm6_isPerm6 p6 hp6) hqlt)
      rw [invPerm6_right hc6.1 hj6, hc6.2 _ (isPerm6_lt (invPerm6_isPerm6 p6 hp6) hqlt),
          invPerm6_right hp6 hqlt, invPerm6_right hq6 hj6]
    rw [hcomp_inv]

lemma permB10_id (rb : B10) : permB10 (decPerm4 idPerm4) (decPerm6 idPerm6) rb = rb := by
  apply B10.ext; intro j hj
  rw [permB10_get isPerm4_id isPerm6_id rb hj]
  by_cases hj4 : j < 4
  · rw [if_pos hj4]
    have h1 : (decPerm4 (invPerm4 idPerm4 isPerm4_id)).get j = j := by
      apply isPerm4_inj isPerm4_id (isPerm4_lt (invPerm4_isPerm4 _ isPerm4_id) hj4) hj4
      rw [invPerm4_right isPerm4_id hj4, decPerm4_id hj4]
    rw [h1]
  · rw [if_neg hj4]
    have hj6 : j - 4 < 6 := by omega
    have h1 : (decPerm6 (invPerm6 idPerm6 isPerm6_id)).get (j - 4) = j - 4 := by
      apply isPerm6_inj isPerm6_id (isPerm6_lt (invPerm6_isPerm6 _ isPerm6_id) hj6) hj6
      rw [invPerm6_right isPerm6_id hj6, decPerm6_id hj6]
    rw [h1, show 4 + (j - 4) = j by omega]

private theorem edgeIdx6_spec_ok :
    ((List.range 6).all (fun u => (List.range 6).all (fun v =>
      (u == v) || (edgeIdx6 u v < 15 && edgeIdx6 u v == edgeIdx6 v u &&
        (pairs6[edgeIdx6 u v]! == (min u v, max u v))))) &&
     (List.range 15).all (fun e =>
      let uv := pairs6[e]!
      uv.1 < uv.2 && uv.2 < 6 && edgeIdx6 uv.1 uv.2 == e)) = true := by
  decide +kernel

lemma edgeIdx6_lt {u v : Nat} (hu : u < 6) (hv : v < 6) (hne : u ≠ v) : edgeIdx6 u v < 15 := by
  have h := edgeIdx6_spec_ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h.1 u hu v hv with heq | hok
  · exact absurd heq hne
  · exact hok.1.1

lemma edgeIdx6_symm {u v : Nat} (hu : u < 6) (hv : v < 6) (hne : u ≠ v) :
    edgeIdx6 u v = edgeIdx6 v u := by
  have h := edgeIdx6_spec_ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h.1 u hu v hv with heq | hok
  · exact absurd heq hne
  · exact hok.1.2

lemma pairs6_edgeIdx6 {u v : Nat} (hu : u < 6) (hv : v < 6) (hne : u ≠ v) :
    pairs6[edgeIdx6 u v]! = (min u v, max u v) := by
  have h := edgeIdx6_spec_ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h.1 u hu v hv with heq | hok
  · exact absurd heq hne
  · exact hok.2

lemma edgeIdx6_pairs6 {e : Nat} (he : e < 15) :
    let uv := pairs6[e]!
    uv.1 < uv.2 ∧ uv.2 < 6 ∧ edgeIdx6 uv.1 uv.2 = e := by
  have h := edgeIdx6_spec_ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, beq_iff_eq] at h
  have h0 := h.2 e he
  exact ⟨h0.1.1, h0.1.2, h0.2⟩

private lemma bitAt_sum_two_pow_15 (f : Nat → Bool) :
    (∑ i ∈ Finset.range 15, if f i then pow2 i else 0) < 32768 ∧
    ∀ k < 15, bitAt (∑ i ∈ Finset.range 15, if f i then pow2 i else 0) k = f k := by
  have hpow : ∀ i < 15, pow2 i = 2 ^ i := fun i hi => pow2_eq_two_pow hi
  have key : ∀ (n : Nat) (hn : n ≤ 15),
      (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0) < 2 ^ n ∧
      ∀ k < n, ((∑ i ∈ Finset.range n, if f i then 2 ^ i else 0) / 2 ^ k) % 2 = if f k then 1 else 0 := by
    intro n
    induction n with
    | zero => intro _ ; simp
    | succ n' ih =>
      intro hn
      obtain ⟨hlt, hbit⟩ := ih (by omega)
      rw [Finset.sum_range_succ]
      refine ⟨?_, fun k hk => ?_⟩
      · have h2p : 2 ^ (n' + 1) = 2 ^ n' + 2 ^ n' := by rw [pow_succ]; omega
        cases f n' <;> simp <;> omega
      · by_cases hkn : k < n'
        · have hdiff : n' = (k + 1) + (n' - (k + 1)) := by omega
          have hp_eq : 2 ^ n' = 2 ^ k * (2 * 2 ^ (n' - (k + 1))) := by
            conv_lhs => rw [hdiff]
            rw [pow_add, pow_add, pow_one]; ring
          have hmul : (if f n' then 2 ^ n' else 0) = 2 ^ k * (if f n' then 2 * 2 ^ (n' - (k + 1)) else 0) := by
            cases f n' <;> simp [hp_eq]
          rw [hmul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
          have hm2 : ∀ a b : Nat, (a + 2 * b) % 2 = a % 2 := fun a b => by omega
          cases f n'
          · simp [hbit k hkn]
          · simp only [↓reduceIte, hm2, hbit k hkn]
        · have hkeq : k = n' := by omega
          subst hkeq
          have hd : ((∑ i ∈ Finset.range k, if f i then 2 ^ i else 0) + if f k then 2 ^ k else 0) / 2 ^ k =
              if f k then 1 else 0 := by
            have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
            cases f k
            · simp [Nat.div_eq_of_lt hlt]
            · simp only [↓reduceIte]
              rw [Nat.add_div_right _ hpow_pos, Nat.div_eq_of_lt hlt, zero_add]
          rw [hd]
          cases f k <;> simp
  have h15 := key 15 (le_refl _)
  have heq : (∑ i ∈ Finset.range 15, if f i then pow2 i else 0) =
      ∑ i ∈ Finset.range 15, if f i then 2 ^ i else 0 := by
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mem_range] at hi; rw [hpow i hi]
  rw [heq]
  refine ⟨by rw [show (32768 : Nat) = 2 ^ 15 by norm_num]; exact h15.1, fun k hk => ?_⟩
  simp only [bitAt, hpow k hk, h15.2 k hk]
  cases f k <;> decide

private lemma add_ite_zero (a b : Nat) (c : Bool) :
    (if c then a + b else a) = a + (if c then b else 0) := by
  cases c <;> simp

private lemma permG15_eq_sum (p : Vec8 Nat) (x : G15) :
    permG15 p x = ∑ e ∈ Finset.range 15,
      if x.get e then pow2 (edgeIdx6 (p.get (pairs6[e]!.1)) (p.get (pairs6[e]!.2))) else 0 := by
  simp only [permG15, pairs6, permG15.go, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, add_ite_zero, Nat.zero_add, List.getElem!_cons_zero, List.getElem!_cons_succ]

lemma permG15_lt_and_bit {p6 : Nat} (hp6 : isPerm6 p6 = true) (x : G15) :
    permG15 (decPerm6 p6) x < 32768 ∧
    ∀ u v : Nat, u < 6 → v < 6 → u ≠ v →
      bitAt (permG15 (decPerm6 p6) x) (edgeIdx6 ((decPerm6 p6).get u) ((decPerm6 p6).get v)) =
        x.get (edgeIdx6 u v) := by
  let inv6 := invPerm6 p6 hp6
  have hinv6 := invPerm6_isPerm6 p6 hp6
  let invEdge : Nat → Nat := fun e' =>
    if e' < 15 then
      let uv' := pairs6[e']!
      edgeIdx6 ((decPerm6 inv6).get uv'.1) ((decPerm6 inv6).get uv'.2)
    else 0
  let f : Nat → Bool := fun e' => x.get (invEdge e')
  have hbij : ∀ e' < 15, invEdge e' < 15 := fun e' he' => by
    have huv' := edgeIdx6_pairs6 he'
    simp only [invEdge, he', ↓reduceIte]
    exact edgeIdx6_lt (isPerm6_lt hinv6 (by omega)) (isPerm6_lt hinv6 (by omega))
      (fun heq => by have := isPerm6_inj hinv6 (by omega) (by omega) heq; omega)
  have hmap : ∀ e < 15,
      edgeIdx6 ((decPerm6 p6).get (pairs6[e]!.1)) ((decPerm6 p6).get (pairs6[e]!.2)) < 15 := fun e he => by
    have huv := edgeIdx6_pairs6 he
    exact edgeIdx6_lt (isPerm6_lt hp6 (by omega)) (isPerm6_lt hp6 (by omega))
      (fun heq => by have := isPerm6_inj hp6 (by omega) (by omega) heq; omega)
  let fwdEdge : Fin 15 → Fin 15 := fun e =>
    ⟨edgeIdx6 ((decPerm6 p6).get (pairs6[e.1]!.1)) ((decPerm6 p6).get (pairs6[e.1]!.2)), hmap e.1 e.2⟩
  let bwdEdge : Fin 15 → Fin 15 := fun e' => ⟨invEdge e'.1, hbij e'.1 e'.2⟩
  have hleft : ∀ e : Fin 15, bwdEdge (fwdEdge e) = e := by
    intro e
    ext
    have huv := edgeIdx6_pairs6 e.2
    have hlt := hmap e.1 e.2
    have hp_e' := pairs6_edgeIdx6 (isPerm6_lt hp6 (by omega : pairs6[e.1]!.1 < 6))
      (isPerm6_lt hp6 (by omega : pairs6[e.1]!.2 < 6))
      (fun heq => by have := isPerm6_inj hp6 (by omega) (by omega) heq; omega)
    dsimp [bwdEdge, fwdEdge, invEdge]
    rw [if_pos hlt, hp_e']
    by_cases hle : (decPerm6 p6).get (pairs6[e.1]!.1) ≤ (decPerm6 p6).get (pairs6[e.1]!.2)
    · rw [min_eq_left hle, max_eq_right hle, invPerm6_left hp6 (by omega), invPerm6_left hp6 (by omega), huv.2.2]
    · rw [min_eq_right (by omega), max_eq_left (by omega), invPerm6_left hp6 (by omega), invPerm6_left hp6 (by omega),
          edgeIdx6_symm (by omega) (by omega) (by omega), huv.2.2]
  have hright : ∀ e' : Fin 15, fwdEdge (bwdEdge e') = e' := by
    intro e'
    ext
    have huv' := edgeIdx6_pairs6 e'.2
    have hlt := hbij e'.1 e'.2
    dsimp [bwdEdge, fwdEdge, invEdge]
    rw [if_pos e'.2]
    have hp_e := pairs6_edgeIdx6 (isPerm6_lt hinv6 (by omega : pairs6[e'.1]!.1 < 6))
      (isPerm6_lt hinv6 (by omega : pairs6[e'.1]!.2 < 6))
      (fun heq => by have := isPerm6_inj hinv6 (by omega) (by omega) heq; omega)
    rw [hp_e]
    by_cases hle : (decPerm6 inv6).get (pairs6[e'.1]!.1) ≤ (decPerm6 inv6).get (pairs6[e'.1]!.2)
    · rw [min_eq_left hle, max_eq_right hle, invPerm6_right hp6 (by have := huv'.1; have := huv'.2.1; omega),
        invPerm6_right hp6 huv'.2.1, huv'.2.2]
    · have hle2 : (decPerm6 inv6).get (pairs6[e'.1]!.2) ≤ (decPerm6 inv6).get (pairs6[e'.1]!.1) := Nat.le_of_not_ge hle
      have h1lt : pairs6[e'.1]!.1 < 6 := Nat.lt_trans huv'.1 huv'.2.1
      have hne' : pairs6[e'.1]!.2 ≠ pairs6[e'.1]!.1 := Nat.ne_of_gt huv'.1
      rw [min_eq_right hle2, max_eq_left hle2, invPerm6_right hp6 huv'.2.1,
        invPerm6_right hp6 h1lt, edgeIdx6_symm huv'.2.1 h1lt hne', huv'.2.2]
  have hsum_eq : permG15 (decPerm6 p6) x = ∑ i ∈ Finset.range 15, if f i then pow2 i else 0 := by
    rw [permG15_eq_sum, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv ⟨fwdEdge, bwdEdge, hleft, hright⟩ _ _ (fun e => ?_)
    have h_e : (⟨fwdEdge, bwdEdge, hleft, hright⟩ : Fin 15 ≃ Fin 15) e = fwdEdge e := rfl
    rw [h_e]
    have hb := hleft e
    have hb1 : invEdge (fwdEdge e).1 = e.1 := congrArg Fin.val hb
    simp only [f, fwdEdge] at hb1 ⊢
    rw [hb1]
  rw [hsum_eq]
  have hbit := bitAt_sum_two_pow_15 f
  refine ⟨hbit.1, fun u v hu hv hne => ?_⟩
  have hlt_e' : edgeIdx6 ((decPerm6 p6).get u) ((decPerm6 p6).get v) < 15 :=
    edgeIdx6_lt (isPerm6_lt hp6 hu) (isPerm6_lt hp6 hv) (fun h => hne (isPerm6_inj hp6 hu hv h))
  rw [hbit.2 _ hlt_e']
  dsimp [f, invEdge]
  rw [if_pos hlt_e', pairs6_edgeIdx6 (isPerm6_lt hp6 hu) (isPerm6_lt hp6 hv) (fun h => hne (isPerm6_inj hp6 hu hv h))]
  by_cases hle : (decPerm6 p6).get u ≤ (decPerm6 p6).get v
  · rw [min_eq_left hle, max_eq_right hle, invPerm6_left hp6 hu, invPerm6_left hp6 hv]
  · rw [min_eq_right (by omega), max_eq_left (by omega), invPerm6_left hp6 hv, invPerm6_left hp6 hu,
        edgeIdx6_symm hv hu hne.symm]

lemma permG15_comp {q6 p6 : Nat} (hq : isPerm6 q6 = true) (hp : isPerm6 p6 = true) (m : Nat) :
    permG15 (decPerm6 q6) (G15.ofNat (permG15 (decPerm6 p6) (G15.ofNat m))) =
      permG15 (decPerm6 (compPerm6 q6 p6)) (G15.ofNat m) := by
  have hc := compPerm6_spec hq hp
  have hp_lt := (permG15_lt_and_bit hp (G15.ofNat m)).1
  have hq_lt := (permG15_lt_and_bit hq (G15.ofNat (permG15 (decPerm6 p6) (G15.ofNat m)))).1
  have hc_lt := (permG15_lt_and_bit hc.1 (G15.ofNat m)).1
  have hbit_eq : ∀ e' < 15,
      bitAt (permG15 (decPerm6 q6) (G15.ofNat (permG15 (decPerm6 p6) (G15.ofNat m)))) e' =
      bitAt (permG15 (decPerm6 (compPerm6 q6 p6)) (G15.ofNat m)) e' := by
    intro e' he'
    have huv' := edgeIdx6_pairs6 he'
    let iq := invPerm6 q6 hq; have hiq := invPerm6_isPerm6 q6 hq
    let ip := invPerm6 p6 hp; have hip := invPerm6_isPerm6 p6 hp
    let u1 := (decPerm6 iq).get pairs6[e']!.1
    let v1 := (decPerm6 iq).get pairs6[e']!.2
    have hu1 : u1 < 6 := isPerm6_lt hiq (by omega)
    have hv1 : v1 < 6 := isPerm6_lt hiq (by omega)
    have hne1 : u1 ≠ v1 := fun h => by have := isPerm6_inj hiq (by omega) (by omega) h; omega
    let u0 := (decPerm6 ip).get u1
    let v0 := (decPerm6 ip).get v1
    have hu0 : u0 < 6 := isPerm6_lt hip hu1
    have hv0 : v0 < 6 := isPerm6_lt hip hv1
    have hne0 : u0 ≠ v0 := fun h => hne1 (isPerm6_inj hip hu1 hv1 h)
    have hq_e' : edgeIdx6 ((decPerm6 q6).get u1) ((decPerm6 q6).get v1) = e' := by
      have hqu1 : (decPerm6 q6).get u1 = pairs6[e']!.1 := invPerm6_right hq (by omega)
      have hqv1 : (decPerm6 q6).get v1 = pairs6[e']!.2 := invPerm6_right hq (by omega)
      rw [hqu1, hqv1, huv'.2.2]
    have h1 := (permG15_lt_and_bit hq (G15.ofNat (permG15 (decPerm6 p6) (G15.ofNat m)))).2 u1 v1 hu1 hv1 hne1
    rw [hq_e'] at h1
    rw [h1, G15.ofNat_get _ (edgeIdx6_lt hu1 hv1 hne1)]
    have hp_e1 : edgeIdx6 ((decPerm6 p6).get u0) ((decPerm6 p6).get v0) = edgeIdx6 u1 v1 := by
      simp only [u0, v0, ip, invPerm6_right hp hu1, invPerm6_right hp hv1]
    have h2 := (permG15_lt_and_bit hp (G15.ofNat m)).2 u0 v0 hu0 hv0 hne0
    rw [hp_e1] at h2
    rw [h2]
    have hc_e' : edgeIdx6 ((decPerm6 (compPerm6 q6 p6)).get u0) ((decPerm6 (compPerm6 q6 p6)).get v0) = e' := by
      rw [hc.2 u0 hu0, hc.2 v0 hv0, show (decPerm6 p6).get u0 = u1 from invPerm6_right hp hu1,
          show (decPerm6 p6).get v0 = v1 from invPerm6_right hp hv1, hq_e']
    have h3 := (permG15_lt_and_bit hc.1 (G15.ofNat m)).2 u0 v0 hu0 hv0 hne0
    rw [hc_e'] at h3
    rw [h3]
  -- Two numbers < 32768 with identical bitAt 0..14 are equal
  have nat_ext : ∀ n a b : Nat, a < 2 ^ n → b < 2 ^ n →
      (∀ e < n, (a / 2 ^ e) % 2 = (b / 2 ^ e) % 2) → a = b := by
    intro n
    induction n with
    | zero => intro a b ha hb _; simp at ha hb; omega
    | succ n' ih =>
      intro a b ha hb hbits
      have ha' : a / 2 < 2 ^ n' := by rw [pow_succ'] at ha; omega
      have hb' : b / 2 < 2 ^ n' := by rw [pow_succ'] at hb; omega
      have h0 : a % 2 = b % 2 := by simpa using hbits 0 (by omega)
      have hdiv : a / 2 = b / 2 := ih (a / 2) (b / 2) ha' hb' (fun e he => by
        have := hbits (e + 1) (by omega)
        simpa [pow_succ', ← Nat.div_div_eq_div_mul] using this)
      omega
  refine nat_ext 15 _ _ (by rw [show (2 ^ 15 : Nat) = 32768 by norm_num]; exact hq_lt)
    (by rw [show (2 ^ 15 : Nat) = 32768 by norm_num]; exact hc_lt) (fun e he => ?_)
  have hbe := hbit_eq e he
  simp only [bitAt, pow2_eq_two_pow he] at hbe
  rcases Nat.mod_two_eq_zero_or_one (permG15 (decPerm6 q6) (G15.ofNat (permG15 (decPerm6 p6) (G15.ofNat m))) / 2 ^ e) with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one (permG15 (decPerm6 (compPerm6 q6 p6)) (G15.ofNat m) / 2 ^ e) with h2 | h2 <;>
  simp_all

lemma permG15_id (m : Nat) :
    permG15 (decPerm6 idPerm6) (G15.ofNat m) = m % 32768 := by
  have hlt := (permG15_lt_and_bit isPerm6_id (G15.ofNat m)).1
  have nat_ext : ∀ n a b : Nat, a < 2 ^ n → b < 2 ^ n →
      (∀ e < n, (a / 2 ^ e) % 2 = (b / 2 ^ e) % 2) → a = b := by
    intro n
    induction n with
    | zero => intro a b ha hb _; simp at ha hb; omega
    | succ n' ih =>
      intro a b ha hb hbits
      have ha' : a / 2 < 2 ^ n' := by rw [pow_succ'] at ha; omega
      have hb' : b / 2 < 2 ^ n' := by rw [pow_succ'] at hb; omega
      have h0 : a % 2 = b % 2 := by simpa using hbits 0 (by omega)
      have hdiv : a / 2 = b / 2 := ih (a / 2) (b / 2) ha' hb' (fun e he => by
        have := hbits (e + 1) (by omega)
        simpa [pow_succ', ← Nat.div_div_eq_div_mul] using this)
      omega
  refine nat_ext 15 _ _ (by rw [show (2 ^ 15 : Nat) = 32768 by norm_num]; exact hlt)
    (by rw [show (2 ^ 15 : Nat) = 32768 by norm_num]; exact Nat.mod_lt _ (by omega)) (fun e he => ?_)
  have huv := edgeIdx6_pairs6 he
  have h1 := (permG15_lt_and_bit isPerm6_id (G15.ofNat m)).2 pairs6[e]!.1 pairs6[e]!.2
    (by omega) (by omega) (by omega)
  rw [decPerm6_id (by omega), decPerm6_id (by omega), huv.2.2, G15.ofNat_get m he] at h1
  simp only [bitAt, pow2_eq_two_pow he] at h1
  have hmod : (m % 32768 / 2 ^ e) % 2 = (m / 2 ^ e) % 2 := by
    have hp : (32768 : Nat) = 2 ^ e * 2 ^ (15 - e) := by
      rw [← pow_add, show e + (15 - e) = 15 by omega]; norm_num
    have h2 : 2 ^ (15 - e) = 2 * 2 ^ (14 - e) := by
      rw [show 15 - e = 1 + (14 - e) by omega, pow_add, pow_one]
    rw [hp, Nat.mod_mul_right_div_self, h2, Nat.mod_mul_right_mod]
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one (permG15 (decPerm6 idPerm6) (G15.ofNat m) / 2 ^ e) with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ e) with hb | hb <;>
  simp_all

def swapCode6 (i j : Nat) : Nat :=
  encPerm6 (fun k => if k = i then j else if k = j then i else k)

private def swapRowOk (i : Nat) : Bool :=
  (List.range 6).all (fun j =>
    !(i < j) || (isPerm6 (swapCode6 i j) &&
      [0, 2, 3, 4, 5, 6].all (fun v =>
        (minMasks v).all (fun m =>
          (minMasks v).elem (permG15 (decPerm6 (swapCode6 i j)) (G15.ofNat m))))))

private theorem minMasks_swapRow0_ok : swapRowOk 0 = true := by decide +kernel
private theorem minMasks_swapRow1_ok : swapRowOk 1 = true := by decide +kernel
private theorem minMasks_swapRow2_ok : swapRowOk 2 = true := by decide +kernel
private theorem minMasks_swapRow3_ok : swapRowOk 3 = true := by decide +kernel
private theorem minMasks_swapRow4_ok : swapRowOk 4 = true := by decide +kernel
private theorem minMasks_swapRow5_ok : swapRowOk 5 = true := by decide +kernel

private theorem minMasks_swaps_ok : (List.range 6).all swapRowOk = true := by
  have h0 := minMasks_swapRow0_ok
  have h1 := minMasks_swapRow1_ok
  have h2 := minMasks_swapRow2_ok
  have h3 := minMasks_swapRow3_ok
  have h4 := minMasks_swapRow4_ok
  have h5 := minMasks_swapRow5_ok
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact minMasks_swapRow0_ok
  · exact minMasks_swapRow1_ok
  · exact minMasks_swapRow2_ok
  · exact minMasks_swapRow3_ok
  · exact minMasks_swapRow4_ok
  · exact minMasks_swapRow5_ok

private theorem minMasks_lt_ok :
    [0, 2, 3, 4, 5, 6].all (fun v => (minMasks v).all (fun m => m < 32768)) = true := by
  decide +kernel

lemma minMasks_lt {v m : Nat} (hv : v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6)
    (hm : m ∈ minMasks v) : m < 32768 := by
  have h := minMasks_lt_ok
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at h
  exact h v (by rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) m hm

private lemma perm6_swap_ind (P : Equiv.Perm (Fin 6) → Prop)
    (h1 : P 1)
    (hswap : ∀ (i j : Fin 6), i < j → ∀ π, P π → P (Equiv.swap i j * π)) :
    ∀ π : Equiv.Perm (Fin 6), P π := by
  have hstep : ∀ (k : Nat), k ≤ 6 →
      ∀ π : Equiv.Perm (Fin 6), (∀ i : Fin 6, k ≤ i.1 → π i = i) → P π := by
    intro k
    induction k with
    | zero =>
      intro _ π hfix
      have hpeq : π = 1 := Equiv.ext (fun i => hfix i (by omega))
      rw [hpeq]; exact h1
    | succ k' ih =>
      intro hk π hfix
      let kf : Fin 6 := ⟨k', by omega⟩
      let b := π kf
      have hbk : b.1 ≤ k' := by
        by_contra hgt
        have hfixb := hfix b (by omega)
        have hinj := π.injective (hfixb.trans rfl)
        have hb_eq : b = kf := hinj
        have hb_val : b.1 = k' := congrArg Fin.val hb_eq
        omega
      by_cases hbeq : b.1 = k'
      · apply ih (by omega) π
        intro i hi
        rcases (by omega : i.1 = k' ∨ k' + 1 ≤ i.1) with hik | hge
        · have : i = kf := Fin.ext hik
          rw [this]; exact Fin.ext hbeq
        · exact hfix i hge
      · have hlt : b < kf := by change b.1 < k'; omega
        let π' := Equiv.swap b kf * π
        have hfix' : ∀ i : Fin 6, k' ≤ i.1 → π' i = i := by
          intro i hi
          rcases (by omega : i.1 = k' ∨ k' + 1 ≤ i.1) with hik | hge
          · have : i = kf := Fin.ext hik
            subst this
            change Equiv.swap b kf (π kf) = kf
            simp [b]
          · change Equiv.swap b kf (π i) = i
            rw [hfix i hge, Equiv.swap_apply_of_ne_of_ne
              (fun h => by have := congrArg Fin.val h; change b.1 < k' at hlt; omega)
              (fun h => by have := congrArg Fin.val h; dsimp [kf] at this; omega)]
        have hp' := ih (by omega) π' hfix'
        have hdecomp : Equiv.swap b kf * π' = π := by
          simp only [π', ← mul_assoc, Equiv.swap_mul_self, one_mul]
        rw [← hdecomp]
        exact hswap b kf hlt π' hp'
  exact fun π => hstep 6 (le_refl _) π (fun i hi => by omega)

lemma minMasks_perm6_closed {v p6 m : Nat}
    (hv : v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6)
    (hp : isPerm6 p6 = true) (hm : m ∈ minMasks v) :
    permG15 (decPerm6 p6) (G15.ofNat m) ∈ minMasks v := by
  have hcode : ∀ (π : Equiv.Perm (Fin 6)),
      let c := encPerm6 (fun i => if h : i < 6 then (π ⟨i, h⟩).1 else 0)
      isPerm6 c = true ∧ ∀ m ∈ minMasks v, permG15 (decPerm6 c) (G15.ofNat m) ∈ minMasks v := by
    refine perm6_swap_ind _ ?_ ?_
    · have hid : encPerm6 (fun i => if h : i < 6 then ((1 : Equiv.Perm (Fin 6)) ⟨i, h⟩).1 else 0) = idPerm6 := by
        simp [encPerm6, idPerm6]
      rw [hid]
      refine ⟨isPerm6_id, fun m0 hm0 => ?_⟩
      rw [permG15_id, Nat.mod_eq_of_lt (minMasks_lt hv hm0)]
      exact hm0
    · intro i j hij π ih
      have hsw_eq : encPerm6 (fun k => if h : k < 6 then ((Equiv.swap i j) ⟨k, h⟩).1 else 0) = swapCode6 i.1 j.1 := by
        simp only [encPerm6, swapCode6]
        congr 1; congr 1; congr 1; congr 1; congr 1
        all_goals
          simp only [Fin.ext_iff, Equiv.swap_apply_def]
          split_ifs <;> simp_all
      have hsw_mem : isPerm6 (swapCode6 i.1 j.1) = true ∧
          ∀ m0 ∈ minMasks v, permG15 (decPerm6 (swapCode6 i.1 j.1)) (G15.ofNat m0) ∈ minMasks v := by
        have hok := minMasks_swaps_ok
        simp only [swapRowOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
          Bool.and_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hok
        rcases hok i.1 i.2 j.1 j.2 with hbad | ⟨hs1, hs2⟩
        · have ht : decide (i.1 < j.1) = true := decide_eq_true hij
          rw [ht] at hbad; exact Bool.noConfusion hbad
        · refine ⟨hs1, fun m0 hm0 => ?_⟩
          have helem := hs2 v (by rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) m0 hm0
          exact List.mem_of_elem_eq_true helem
      let cπ := encPerm6 (fun k => if h : k < 6 then (π ⟨k, h⟩).1 else 0)
      let ccomp := encPerm6 (fun k => if h : k < 6 then ((Equiv.swap i j * π) ⟨k, h⟩).1 else 0)
      have hsw_lt : ∀ a < 6, (if a = i.1 then j.1 else if a = j.1 then i.1 else a) < 6 := by
        intro a ha; split_ifs <;> omega
      have hpt : ∀ k (hk : k < 6),
          ((Equiv.swap i j * π) ⟨k, hk⟩).1 =
            (decPerm6 (swapCode6 i.1 j.1)).get ((decPerm6 cπ).get k) := by
        intro k hk
        change _ = (decPerm6 (swapCode6 i.1 j.1)).get
          ((decPerm6 (encPerm6 (fun a => if h : a < 6 then (π ⟨a, h⟩).1 else 0))).get k)
        rw [decPerm6_encPerm6 (fun a ha => by simp [ha]) hk]
        simp only [hk, ↓reduceDIte, swapCode6]
        rw [decPerm6_encPerm6 hsw_lt (π ⟨k, hk⟩).2]
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
        split_ifs <;> simp
      have hcomp_eq : ccomp = compPerm6 (swapCode6 i.1 j.1) cπ := by
        simp only [ccomp, compPerm6, encPerm6]
        simp only [Nat.ofNat_pos, ↓reduceDIte, show (1 : Nat) < 6 by omega, show (2 : Nat) < 6 by omega,
          show (3 : Nat) < 6 by omega, show (4 : Nat) < 6 by omega, show (5 : Nat) < 6 by omega]
        rw [hpt 0 (by omega), hpt 1 (by omega), hpt 2 (by omega),
            hpt 3 (by omega), hpt 4 (by omega), hpt 5 (by omega)]
      have hcomp_sp := compPerm6_spec hsw_mem.1 ih.1
      refine ⟨by change isPerm6 ccomp = true; rw [hcomp_eq]; exact hcomp_sp.1, fun m0 hm0 => ?_⟩
      change permG15 (decPerm6 ccomp) (G15.ofNat m0) ∈ minMasks v
      rw [hcomp_eq, ← permG15_comp hsw_mem.1 ih.1]
      exact hsw_mem.2 _ (ih.2 m0 hm0)
  have hdec_eq :
      decPerm6 (encPerm6 (fun i => if h : i < 6 then (perm6Equiv p6 hp ⟨i, h⟩).1 else 0)) =
        decPerm6 p6 := by
    have hf : ∀ i < 6, (if h : i < 6 then (perm6Equiv p6 hp ⟨i, h⟩).1 else 0) < 6 := by
      intro i hi; simp only [hi, ↓reduceDIte]; exact (perm6Equiv p6 hp ⟨i, hi⟩).2
    have hx : ∀ k (hk : k < 6),
        (decPerm6 (encPerm6 (fun i => if h : i < 6 then (perm6Equiv p6 hp ⟨i, h⟩).1 else 0))).get k =
          (decPerm6 p6).get k := by
      intro k hk
      rw [decPerm6_encPerm6 hf hk]
      simp only [hk, ↓reduceDIte, perm6Equiv, Equiv.ofBijective_apply]
    have h0 := hx 0 (by omega); have h1 := hx 1 (by omega); have h2 := hx 2 (by omega)
    have h3 := hx 3 (by omega); have h4 := hx 4 (by omega); have h5 := hx 5 (by omega)
    simp only [decPerm6, Vec8.get] at h0 h1 h2 h3 h4 h5
    simp only [decPerm6]
    rw [h0, h1, h2, h3, h4, h5]
  have hres := (hcode (perm6Equiv p6 hp)).2 m hm
  rw [hdec_eq] at hres
  exact hres

/-! ## 4. `permM210`, `pop`, `gmaskAllow` Equivariance, & `isPermImgSub` Composition -/

noncomputable def permM210 {p4 p6 : Nat} (hp4 : isPerm4 p4 = true) (hp6 : isPerm6 p6 = true)
    (H : M210) : M210 :=
  M210.ofFn (fun ri' =>
    H.get (getRIdx (permB10 (decPerm4 (invPerm4 p4 hp4)) (decPerm6 (invPerm6 p6 hp6)) (getRBool ri')).toNat))

lemma permM210_get_img {p4 p6 : Nat} (hp4 : isPerm4 p4 = true) (hp6 : isPerm6 p6 = true)
    (H : M210) {ri : Nat} (hri : ri < 210) :
    let ri' := getRIdx (permB10 (decPerm4 p4) (decPerm6 p6) (getRBool ri)).toNat
    ri' < 210 ∧ (permM210 hp4 hp6 H).get ri' = H.get ri := by
  have hcnt : (permB10 (decPerm4 p4) (decPerm6 p6) (getRBool ri)).count = 4 := by
    rw [permB10_count hp4 hp6, getRBool_count hri]
  obtain ⟨hri', hrb'⟩ := getRBool_getRIdx hcnt
  refine ⟨hri', ?_⟩
  rw [permM210, M210.ofFn_get _ hri', hrb']
  have hinv_comp : permB10 (decPerm4 (invPerm4 p4 hp4)) (decPerm6 (invPerm6 p6 hp6))
      (permB10 (decPerm4 p4) (decPerm6 p6) (getRBool ri)) = getRBool ri := by
    rw [permB10_comp (invPerm4_isPerm4 p4 hp4) (invPerm6_isPerm6 p6 hp6) hp4 hp6]
    apply B10.ext; intro j hj
    have hc4 := compPerm4_spec (invPerm4_isPerm4 p4 hp4) hp4
    have hc6 := compPerm6_spec (invPerm6_isPerm6 p6 hp6) hp6
    rw [permB10_get hc4.1 hc6.1 _ hj]
    by_cases hj4 : j < 4
    · rw [if_pos hj4]
      have hid4 : (decPerm4 (compPerm4 (invPerm4 p4 hp4) p4)).get j = j := by
        rw [hc4.2 j hj4, invPerm4_left hp4 hj4]
      have hinv_id : (decPerm4 (invPerm4 _ hc4.1)).get j = j := by
        apply isPerm4_inj hc4.1 (isPerm4_lt (invPerm4_isPerm4 _ hc4.1) hj4) hj4
        rw [invPerm4_right hc4.1 hj4, hid4]
      rw [hinv_id]
    · rw [if_neg hj4]
      have hj6 : j - 4 < 6 := by omega
      have hid6 : (decPerm6 (compPerm6 (invPerm6 p6 hp6) p6)).get (j - 4) = j - 4 := by
        rw [hc6.2 (j - 4) hj6, invPerm6_left hp6 hj6]
      have hinv_id : (decPerm6 (invPerm6 _ hc6.1)).get (j - 4) = j - 4 := by
        apply isPerm6_inj hc6.1 (isPerm6_lt (invPerm6_isPerm6 _ hc6.1) hj6) hj6
        rw [invPerm6_right hc6.1 hj6, hid6]
      rw [hinv_id, show 4 + (j - 4) = j by omega]
  rw [hinv_comp, getRIdx_getRBool hri]

lemma permM210_pop {p4 p6 : Nat} (hp4 : isPerm4 p4 = true) (hp6 : isPerm6 p6 = true) (H : M210) :
    (permM210 hp4 hp6 H).pop = H.pop := by
  let inv4 := invPerm4 p4 hp4; have hinv4 := invPerm4_isPerm4 p4 hp4
  let inv6 := invPerm6 p6 hp6; have hinv6 := invPerm6_isPerm6 p6 hp6
  let f : Fin 210 → Fin 210 := fun ri =>
    ⟨getRIdx (permB10 (decPerm4 p4) (decPerm6 p6) (getRBool ri.1)).toNat,
      (getRBool_getRIdx (by rw [permB10_count hp4 hp6, getRBool_count ri.2])).1⟩
  let g : Fin 210 → Fin 210 := fun ri' =>
    ⟨getRIdx (permB10 (decPerm4 inv4) (decPerm6 inv6) (getRBool ri'.1)).toNat,
      (getRBool_getRIdx (by rw [permB10_count hinv4 hinv6, getRBool_count ri'.2])).1⟩
  have hfg : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => ?_, rfl⟩
    have ha := getRBool_getRIdx (by rw [permB10_count hinv4 hinv6, getRBool_count a.2])
    have hb := getRBool_getRIdx (by rw [permB10_count hinv4 hinv6, getRBool_count b.2])
    have hidx : g a = g b := hab
    have heq_rb : getRBool (g a).1 = getRBool (g b).1 := by rw [congrArg Fin.val hidx]
    change getRBool (getRIdx _) = getRBool (getRIdx _) at heq_rb
    rw [ha.2, hb.2] at heq_rb
    have hrb_eq : getRBool a.1 = getRBool b.1 := by
      apply B10.ext; intro j hj
      have hperm_a := congrArg (fun x => x.get j) heq_rb
      -- Use inverse perm (p4, p6)
      have := congrArg (permB10 (decPerm4 p4) (decPerm6 p6)) heq_rb
      have hleft : ∀ r : Fin 210,
          permB10 (decPerm4 p4) (decPerm6 p6) (permB10 (decPerm4 inv4) (decPerm6 inv6) (getRBool r.1)) =
            getRBool r.1 := fun r => by
        rw [permB10_comp hp4 hp6 hinv4 hinv6]
        apply B10.ext; intro k hk
        have hc4 := compPerm4_spec hp4 hinv4
        have hc6 := compPerm6_spec hp6 hinv6
        rw [permB10_get hc4.1 hc6.1 _ hk]
        by_cases hk4 : k < 4
        · rw [if_pos hk4]
          have h1 : (decPerm4 (invPerm4 _ hc4.1)).get k = k := by
            apply isPerm4_inj hc4.1 (isPerm4_lt (invPerm4_isPerm4 _ hc4.1) hk4) hk4
            rw [invPerm4_right hc4.1 hk4, hc4.2 k hk4, invPerm4_right hp4 hk4]
          rw [h1]
        · rw [if_neg hk4]
          have hk6 : k - 4 < 6 := by omega
          have h1 : (decPerm6 (invPerm6 _ hc6.1)).get (k - 4) = k - 4 := by
            apply isPerm6_inj hc6.1 (isPerm6_lt (invPerm6_isPerm6 _ hc6.1) hk6) hk6
            rw [invPerm6_right hc6.1 hk6, hc6.2 (k - 4) hk6, invPerm6_right hp6 hk6]
          rw [h1, show 4 + (k - 4) = k by omega]
      rw [hleft a, hleft b] at this
      rw [this]
    have hidx2 := congrArg (fun r => getRIdx r.toNat) hrb_eq
    rw [getRIdx_getRBool a.2, getRIdx_getRBool b.2] at hidx2
    exact Fin.ext hidx2
  rw [M210.pop_eq_sum, M210.pop_eq_sum, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_bijective g hfg _ _ (fun ri' => ?_)
  rw [permM210, M210.ofFn_get _ ri'.2]

lemma permM210_gmaskAllow {p4 p6 c gm : Nat}
    (hp4 : isPerm4 p4 = true) (hp6 : isPerm6 p6 = true)
    (hc : c < 4) {H : M210}
    (hsub : H.sub (gmaskAllow buildAllowTable c gm) = true) :
    (permM210 hp4 hp6 H).sub
      (gmaskAllow buildAllowTable ((decPerm4 p4).get c) (permG15 (decPerm6 p6) (G15.ofNat gm))) = true := by
  rw [M210.sub_iff]
  intro ri' hri' hH'
  have hc' : (decPerm4 p4).get c < 4 := isPerm4_lt hp4 hc
  rw [gmaskAllow_iff buildAllowTable ((decPerm4 p4).get c) _ hri']
  intro e' he' hbit'
  rw [buildAllowTable_get_spec hc' he' hri']
  have huv' := edgeIdx6_pairs6 he'
  let inv4 := invPerm4 p4 hp4; have hinv4 := invPerm4_isPerm4 p4 hp4
  let inv6 := invPerm6 p6 hp6; have hinv6 := invPerm6_isPerm6 p6 hp6
  let u := (decPerm6 inv6).get pairs6[e']!.1
  let v := (decPerm6 inv6).get pairs6[e']!.2
  have hu : u < 6 := isPerm6_lt hinv6 (by omega)
  have hv : v < 6 := isPerm6_lt hinv6 (by omega)
  have hne : u ≠ v := fun h => by have := isPerm6_inj hinv6 (by omega) (by omega) h; omega
  have he_lt : edgeIdx6 u v < 15 := edgeIdx6_lt hu hv hne
  have hpe : edgeIdx6 ((decPerm6 p6).get u) ((decPerm6 p6).get v) = e' := by
    have hpu_r : (decPerm6 p6).get u = pairs6[e']!.1 := invPerm6_right hp6 (by omega)
    have hpv_r : (decPerm6 p6).get v = pairs6[e']!.2 := invPerm6_right hp6 (by omega)
    rw [hpu_r, hpv_r, huv'.2.2]
  have hbit_e := (permG15_lt_and_bit hp6 (G15.ofNat gm)).2 u v hu hv hne
  rw [hpe, G15.ofNat_get gm he_lt] at hbit_e
  rw [hbit'] at hbit_e
  -- Recover ri < 210 with H.get ri = true and permB10 p4 p6 (getRBool ri) = getRBool ri'
  rw [permM210, M210.ofFn_get _ hri'] at hH'
  let rb := permB10 (decPerm4 inv4) (decPerm6 inv6) (getRBool ri')
  have hcnt : rb.count = 4 := by rw [permB10_count hinv4 hinv6, getRBool_count hri']
  obtain ⟨hri, hrb⟩ := getRBool_getRIdx hcnt
  let ri := getRIdx rb.toNat
  have hallow := (gmaskAllow_iff buildAllowTable c gm hri).mp
    ((M210.sub_iff _ _).mp hsub ri hri hH') (edgeIdx6 u v) he_lt hbit_e.symm
  rw [buildAllowTable_get_spec hc he_lt hri] at hallow
  have hperm_ri : permB10 (decPerm4 p4) (decPerm6 p6) (getRBool ri) = getRBool ri' := by
    rw [hrb]
    change permB10 (decPerm4 p4) (decPerm6 p6) (permB10 (decPerm4 inv4) (decPerm6 inv6) (getRBool ri')) = getRBool ri'
    rw [permB10_comp hp4 hp6 hinv4 hinv6]
    apply B10.ext; intro j hj
    have hc4 := compPerm4_spec hp4 hinv4
    have hc6 := compPerm6_spec hp6 hinv6
    rw [permB10_get hc4.1 hc6.1 _ hj]
    by_cases hj4 : j < 4
    · rw [if_pos hj4]
      have h1 : (decPerm4 (invPerm4 _ hc4.1)).get j = j := by
        apply isPerm4_inj hc4.1 (isPerm4_lt (invPerm4_isPerm4 _ hc4.1) hj4) hj4
        rw [invPerm4_right hc4.1 hj4, hc4.2 j hj4, invPerm4_right hp4 hj4]
      rw [h1]
    · rw [if_neg hj4]
      have hj6 : j - 4 < 6 := by omega
      have h1 : (decPerm6 (invPerm6 _ hc6.1)).get (j - 4) = j - 4 := by
        apply isPerm6_inj hc6.1 (isPerm6_lt (invPerm6_isPerm6 _ hc6.1) hj6) hj6
        rw [invPerm6_right hc6.1 hj6, hc6.2 (j - 4) hj6, invPerm6_right hp6 hj6]
      rw [h1, show 4 + (j - 4) = j by omega]
  have hbit_img : ∀ k < 10, (getRBool ri).get k = true →
      (getRBool ri').get (if k < 4 then (decPerm4 p4).get k else 4 + (decPerm6 p6).get (k - 4)) = true := by
    intro k hk hbk
    rw [← hperm_ri]
    by_cases hk4 : k < 4
    · have hflt : (decPerm4 p4).get k < 4 := isPerm4_lt hp4 hk4
      rw [if_pos hk4, permB10_get hp4 hp6 _ (by omega), if_pos hflt, invPerm4_left hp4 hk4, hbk]
    · have hk6 : k - 4 < 6 := by omega
      have hflt : ¬ 4 + (decPerm6 p6).get (k - 4) < 4 := by omega
      rw [if_neg hk4, permB10_get hp4 hp6 _ (by have := isPerm6_lt hp6 hk6; omega), if_neg hflt]
      have hsub4 : 4 + (decPerm6 p6).get (k - 4) - 4 = (decPerm6 p6).get (k - 4) := by omega
      rw [hsub4, invPerm6_left hp6 hk6, show 4 + (k - 4) = k by omega, hbk]
  rw [pairs6_edgeIdx6 hu hv hne] at hallow
  simp only [Bool.or_eq_true] at hallow ⊢
  rcases hallow with (hc_hit | hu_hit) | hv_hit
  · left; left
    have := hbit_img c (by omega) hc_hit
    simpa [hc] using this
  · by_cases huv_le : u ≤ v
    · rw [min_eq_left huv_le] at hu_hit
      have := hbit_img (4 + u) (by omega) hu_hit
      simp only [show ¬(4 + u < 4) by omega, ↓reduceIte, show 4 + u - 4 = u by omega] at this
      have hpu : (decPerm6 p6).get u = pairs6[e']!.1 := invPerm6_right hp6 (by omega)
      rw [hpu] at this; left; right; exact this
    · rw [min_eq_right (by omega)] at hu_hit
      have := hbit_img (4 + v) (by omega) hu_hit
      simp only [show ¬(4 + v < 4) by omega, ↓reduceIte, show 4 + v - 4 = v by omega] at this
      have hpv : (decPerm6 p6).get v = pairs6[e']!.2 := invPerm6_right hp6 (by omega)
      rw [hpv] at this; right; exact this
  · by_cases huv_le : u ≤ v
    · rw [max_eq_right huv_le] at hv_hit
      have := hbit_img (4 + v) (by omega) hv_hit
      simp only [show ¬(4 + v < 4) by omega, ↓reduceIte, show 4 + v - 4 = v by omega] at this
      have hpv : (decPerm6 p6).get v = pairs6[e']!.2 := invPerm6_right hp6 (by omega)
      rw [hpv] at this; right; exact this
    · rw [max_eq_left (by omega)] at hv_hit
      have := hbit_img (4 + u) (by omega) hv_hit
      simp only [show ¬(4 + u < 4) by omega, ↓reduceIte, show 4 + u - 4 = u by omega] at this
      have hpu : (decPerm6 p6).get u = pairs6[e']!.1 := invPerm6_right hp6 (by omega)
      rw [hpu] at this; left; right; exact this

lemma isPermImgSub_iff (p4 p6 : Nat) (src dst : M210) :
    isPermImgSub p4 p6 src dst = true ↔
      ∀ ri < 210, src.get ri = true →
        let ri'' := getRIdx (permB10 (decPerm4 p4) (decPerm6 p6) (getRBool ri)).toNat
        ri'' < 210 ∧ dst.get ri'' = true := by
  have hgo : ∀ k ≤ 210,
      isPermImgSub.go src dst (decPerm4 p4) (decPerm6 p6) k = true ↔
        ∀ ri < k, src.get ri = true →
          let ri'' := getRIdx (permB10 (decPerm4 p4) (decPerm6 p6) (getRBool ri)).toNat
          ri'' < 210 ∧ dst.get ri'' = true := by
    intro k
    induction k with
    | zero => intro _; simp [isPermImgSub.go]
    | succ k' ih =>
      intro hk
      simp only [isPermImgSub.go]
      split_ifs with hsrc hri''
      · rw [Bool.and_eq_true, decide_eq_true_eq] at hri''
        rw [ih (by omega)]
        constructor
        · intro h ri hrik hri_s
          rcases (by omega : ri < k' ∨ ri = k') with hlt | rfl
          · exact h ri hlt hri_s
          · exact hri''
        · intro h; exact fun ri hri => h ri (by omega)
      · constructor
        · intro h; simp at h
        · intro h
          have := h k' (by omega) hsrc
          simp [this] at hri''
      · rw [ih (by omega)]
        constructor
        · intro h ri hrik hri_s
          rcases (by omega : ri < k' ∨ ri = k') with hlt | rfl
          · exact h ri hlt hri_s
          · simp [hri_s] at hsrc
        · intro h; exact fun ri hri => h ri (by omega)
  exact hgo 210 (le_refl _)

lemma isPermImgSub_of_permM210_sub {p4 p6 : Nat} (hp4 : isPerm4 p4 = true) (hp6 : isPerm6 p6 = true)
    {src dst : M210} (hsub : (permM210 hp4 hp6 src).sub dst = true) :
    isPermImgSub p4 p6 src dst = true := by
  rw [isPermImgSub_iff]
  intro ri hri hsrc
  obtain ⟨hri', hget⟩ := permM210_get_img hp4 hp6 src hri
  refine ⟨hri', (M210.sub_iff _ _).mp hsub _ hri' ?_⟩
  rw [hget, hsrc]

lemma permM210_sub_of_isPermImgSub {p4 p6 : Nat} (hp4 : isPerm4 p4 = true) (hp6 : isPerm6 p6 = true)
    {src dst : M210} (hsub : isPermImgSub p4 p6 src dst = true) :
    (permM210 hp4 hp6 src).sub dst = true := by
  rw [isPermImgSub_iff] at hsub
  rw [M210.sub_iff]
  intro ri' hri' hsrc'
  rw [permM210, M210.ofFn_get _ hri'] at hsrc'
  let inv4 := invPerm4 p4 hp4; have hinv4 := invPerm4_isPerm4 p4 hp4
  let inv6 := invPerm6 p6 hp6; have hinv6 := invPerm6_isPerm6 p6 hp6
  let rb := permB10 (decPerm4 inv4) (decPerm6 inv6) (getRBool ri')
  obtain ⟨hri, hrb⟩ := getRBool_getRIdx (by rw [permB10_count hinv4 hinv6, getRBool_count hri'])
  obtain ⟨_, hdst⟩ := hsub _ hri hsrc'
  have hback : permB10 (decPerm4 p4) (decPerm6 p6) (getRBool (getRIdx rb.toNat)) = getRBool ri' := by
    rw [hrb]
    change permB10 (decPerm4 p4) (decPerm6 p6) (permB10 (decPerm4 inv4) (decPerm6 inv6) (getRBool ri')) = getRBool ri'
    rw [permB10_comp hp4 hp6 hinv4 hinv6]
    apply B10.ext; intro j hj
    have hc4 := compPerm4_spec hp4 hinv4
    have hc6 := compPerm6_spec hp6 hinv6
    rw [permB10_get hc4.1 hc6.1 _ hj]
    by_cases hj4 : j < 4
    · rw [if_pos hj4]
      have h1 : (decPerm4 (invPerm4 _ hc4.1)).get j = j := by
        apply isPerm4_inj hc4.1 (isPerm4_lt (invPerm4_isPerm4 _ hc4.1) hj4) hj4
        rw [invPerm4_right hc4.1 hj4, hc4.2 j hj4, invPerm4_right hp4 hj4]
      rw [h1]
    · rw [if_neg hj4]
      have hj6 : j - 4 < 6 := by omega
      have h1 : (decPerm6 (invPerm6 _ hc6.1)).get (j - 4) = j - 4 := by
        apply isPerm6_inj hc6.1 (isPerm6_lt (invPerm6_isPerm6 _ hc6.1) hj6) hj6
        rw [invPerm6_right hc6.1 hj6, hc6.2 (j - 4) hj6, invPerm6_right hp6 hj6]
      rw [h1, show 4 + (j - 4) = j by omega]
  rw [hback, getRIdx_getRBool hri'] at hdst
  exact hdst

lemma permM210_comp_sub {q4 q6 p4 p6 : Nat} (hq4 : isPerm4 q4 = true) (hq6 : isPerm6 q6 = true)
    (hp4 : isPerm4 p4 = true) (hp6 : isPerm6 p6 = true) (H : M210) {dst : M210}
    (h : (permM210 hq4 hq6 (permM210 hp4 hp6 H)).sub dst = true) :
    isPermImgSub (compPerm4 q4 p4) (compPerm6 q6 p6) H dst = true := by
  have hc4 := compPerm4_spec hq4 hp4
  have hc6 := compPerm6_spec hq6 hp6
  rw [isPermImgSub_iff]
  intro ri hri hH
  obtain ⟨hri1, h1⟩ := permM210_get_img hp4 hp6 H hri
  obtain ⟨hri2, h2⟩ := permM210_get_img hq4 hq6 (permM210 hp4 hp6 H) hri1
  have hrb1 := getRBool_getRIdx (by rw [permB10_count hp4 hp6, getRBool_count hri])
  have hcomp_eq : getRIdx (permB10 (decPerm4 (compPerm4 q4 p4)) (decPerm6 (compPerm6 q6 p6)) (getRBool ri)).toNat =
      getRIdx (permB10 (decPerm4 q4) (decPerm6 q6)
        (getRBool (getRIdx (permB10 (decPerm4 p4) (decPerm6 p6) (getRBool ri)).toNat))).toNat := by
    rw [hrb1.2, ← permB10_comp hq4 hq6 hp4 hp6]
  rw [hcomp_eq]
  refine ⟨hri2, (M210.sub_iff _ _).mp h _ hri2 ?_⟩
  rw [h2, h1, hH]

/-! ## 5. Aggregating Stage 2B Shards & `stage2b_complete` -/

def allOrbs2 : List (Nat × Nat × Nat × List Nat × List Nat) :=
  orbs2Shard0 ++ orbs2Shard1 ++ orbs2Shard2 ++ orbs2Shard3 ++
  orbs2Shard4 ++ orbs2Shard5 ++ orbs2Shard6 ++ orbs2Shard7

private lemma checkOrbs2List_append (xs ys : List (Nat × Nat × Nat × List Nat × List Nat)) :
    checkOrbs2List xs = true → checkOrbs2List ys = true → checkOrbs2List (xs ++ ys) = true := by
  intro hx hy
  simpa [checkOrbs2List, List.all_append] using And.intro hx hy

theorem allOrbs2_ok : checkOrbs2List allOrbs2 = true := by
  unfold allOrbs2
  apply checkOrbs2List_append _ orbs2Shard7 _ orbs2Shard7_ok
  apply checkOrbs2List_append _ orbs2Shard6 _ orbs2Shard6_ok
  apply checkOrbs2List_append _ orbs2Shard5 _ orbs2Shard5_ok
  apply checkOrbs2List_append _ orbs2Shard4 _ orbs2Shard4_ok
  apply checkOrbs2List_append _ orbs2Shard3 _ orbs2Shard3_ok
  apply checkOrbs2List_append _ orbs2Shard2 _ orbs2Shard2_ok
  exact checkOrbs2List_append _ _ orbs2Shard0_ok orbs2Shard1_ok

def allSurvTasks : List (Nat × Nat × Nat × Nat × List Nat) :=
  (survTasksShard0Chunks ++ survTasksShard1Chunks ++ survTasksShard2Chunks ++ survTasksShard3Chunks ++
   survTasksShard4Chunks ++ survTasksShard5Chunks ++ survTasksShard6Chunks ++ survTasksShard7Chunks).flatten

private lemma checkSurvTasks_of_chunks {cs : List (List (Nat × Nat × Nat × Nat × List Nat))}
    (h : cs.all checkSurvTasks = true) : checkSurvTasks cs.flatten = true := by
  induction cs with
  | nil => simp [checkSurvTasks]
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simpa [List.flatten] using checkSurvTasks_append c rest.flatten h.1 (ih h.2)

theorem allSurvTasks_ok : checkSurvTasks allSurvTasks = true := by
  have h0 := survTasksShard0_ok; have h1 := survTasksShard1_ok
  have h2 := survTasksShard2_ok; have h3 := survTasksShard3_ok
  have h4 := survTasksShard4_ok; have h5 := survTasksShard5_ok
  have h6 := survTasksShard6_ok; have h7 := survTasksShard7_ok
  apply checkSurvTasks_of_chunks
  simp only [List.all_append, h0, h1, h2, h3, h4, h5, h6, h7, Bool.and_self]

def checkReachableAc (ac : Nat × Nat × Nat × Nat) : Bool :=
  let (a0, a1, a2, a3) := ac
  let tbl := buildAllowTable
  let ga2List : List (Nat × M210) :=
    (minMasks a2).map (fun m => (m, gmaskAllow tbl 2 m))
  let lookupGa2 (m : Nat) : M210 :=
    match ga2List.find? (fun p => p.1 == m) with
    | some p => p.2
    | none => gmaskAllow tbl 2 m
  match orbs0Table.find? (fun e => e.1 == a0) with
  | none => false
  | some (_, reps0, _) =>
    reps0.all fun r0 =>
      let orbs2_0 := allOrbs2.filter (fun e => e.1 == r0 && e.2.2.1 == a2)
      let surv_0 := allSurvTasks.filter (fun t => t.1 == r0 && t.2.2.2.1 == a3)
      match orbs1Table.find? (fun e => e.1 == r0 && e.2.1 == a1) with
      | none => false
      | some (_, _, reps1, _) =>
        reps1.all fun r1 =>
          match orbs2_0.find? (fun e => e.2.1 == r1) with
          | none => false
          | some (_, _, _, reps2, _) =>
            let a01 := (gmaskAllow tbl 0 r0).and (gmaskAllow tbl 1 r1)
            let keys01 := surv_0.filterMap (fun t =>
              if t.2.1 == r1 then some t.2.2.1 else none)
            reps2.all fun r2 =>
              keys01.elem r2 ||
              (a01.and (lookupGa2 r2)).pop < 21

private theorem ac0_ok : checkReachableAc (5,5,4,4) = true := by decide +kernel
private theorem ac1_ok : checkReachableAc (5,5,5,3) = true := by decide +kernel
private theorem ac2_ok : checkReachableAc (6,4,4,4) = true := by decide +kernel
private theorem ac3_ok : checkReachableAc (6,5,4,3) = true := by decide +kernel
private theorem ac4_ok : checkReachableAc (6,5,5,2) = true := by decide +kernel
private theorem ac5_ok : checkReachableAc (6,6,3,3) = true := by decide +kernel
private theorem ac6_ok : checkReachableAc (6,6,4,2) = true := by decide +kernel
private theorem ac7_ok : checkReachableAc (6,6,6,0) = true := by decide +kernel

private theorem checkReachableComplete_ok : antichainList.all checkReachableAc = true := by
  simp only [antichainList, List.all_cons, List.all_nil, Bool.and_true,
    ac0_ok, ac1_ok, ac2_ok, ac3_ok, ac4_ok, ac5_ok, ac6_ok, ac7_ok]

private theorem checkMaxToCanonSlice_sound {lo len : Nat} (h : checkMaxToCanonSlice lo len = true) :
    ∀ idx, lo ≤ idx → idx < lo + len →
      let (cid, p4, p6) := getMaxToCanon idx
      cid < 812 ∧ isPerm4 p4 = true ∧ isPerm6 p6 = true ∧
      isPermImgSub p4 p6 (getMaxF0 idx) (getClassM210 cid) = true := by
  intro idx hlo hhi
  have key : ∀ off, checkMaxToCanonSlice.go lo len off = true →
      ∀ i, lo + (len - off) ≤ i → i < lo + len →
        let (cid, p4, p6) := getMaxToCanon i
        cid < 812 ∧ isPerm4 p4 = true ∧ isPerm6 p6 = true ∧
        isPermImgSub p4 p6 (getMaxF0 i) (getClassM210 cid) = true := by
    intro off hoff i hi1 hi2
    induction off generalizing i with
    | zero => omega
    | succ off' ih =>
      simp only [checkMaxToCanonSlice.go, Bool.and_eq_true, decide_eq_true_eq] at hoff
      rcases (by omega : i = lo + (len - (off' + 1)) ∨ lo + (len - off') ≤ i) with rfl | hge
      · exact ⟨hoff.1.1.1.1, hoff.1.1.1.2, hoff.1.1.2, hoff.1.2⟩
      · exact ih hoff.2 i hge hi2
  have := key len h idx (by simp; omega) hhi
  exact this

private lemma maxToCanon_all (idx : Nat) (hidx : idx < 1785) :
    let (cid, p4, p6) := getMaxToCanon idx
    cid < 812 ∧ isPerm4 p4 = true ∧ isPerm6 p6 = true ∧
    isPermImgSub p4 p6 (getMaxF0 idx) (getClassM210 cid) = true := by
  by_cases h0 : idx < 55
  · exact checkMaxToCanonSlice_sound maxToCanonShard0_0_ok idx (by omega) (by omega)
  · by_cases h1 : idx < 111
    · exact checkMaxToCanonSlice_sound maxToCanonShard0_1_ok idx (by omega) (by omega)
    · by_cases h2 : idx < 167
      · exact checkMaxToCanonSlice_sound maxToCanonShard0_2_ok idx (by omega) (by omega)
      · by_cases h3 : idx < 223
        · exact checkMaxToCanonSlice_sound maxToCanonShard0_3_ok idx (by omega) (by omega)
        · by_cases h4 : idx < 278
          · exact checkMaxToCanonSlice_sound maxToCanonShard1_0_ok idx (by omega) (by omega)
          · by_cases h5 : idx < 334
            · exact checkMaxToCanonSlice_sound maxToCanonShard1_1_ok idx (by omega) (by omega)
            · by_cases h6 : idx < 390
              · exact checkMaxToCanonSlice_sound maxToCanonShard1_2_ok idx (by omega) (by omega)
              · by_cases h7 : idx < 446
                · exact checkMaxToCanonSlice_sound maxToCanonShard1_3_ok idx (by omega) (by omega)
                · by_cases h8 : idx < 501
                  · exact checkMaxToCanonSlice_sound maxToCanonShard2_0_ok idx (by omega) (by omega)
                  · by_cases h9 : idx < 557
                    · exact checkMaxToCanonSlice_sound maxToCanonShard2_1_ok idx (by omega) (by omega)
                    · by_cases h10 : idx < 613
                      · exact checkMaxToCanonSlice_sound maxToCanonShard2_2_ok idx (by omega) (by omega)
                      · by_cases h11 : idx < 669
                        · exact checkMaxToCanonSlice_sound maxToCanonShard2_3_ok idx (by omega) (by omega)
                        · by_cases h12 : idx < 724
                          · exact checkMaxToCanonSlice_sound maxToCanonShard3_0_ok idx (by omega) (by omega)
                          · by_cases h13 : idx < 780
                            · exact checkMaxToCanonSlice_sound maxToCanonShard3_1_ok idx (by omega) (by omega)
                            · by_cases h14 : idx < 836
                              · exact checkMaxToCanonSlice_sound maxToCanonShard3_2_ok idx (by omega) (by omega)
                              · by_cases h15 : idx < 892
                                · exact checkMaxToCanonSlice_sound maxToCanonShard3_3_ok idx (by omega) (by omega)
                                · by_cases h16 : idx < 947
                                  · exact checkMaxToCanonSlice_sound maxToCanonShard4_0_ok idx (by omega) (by omega)
                                  · by_cases h17 : idx < 1003
                                    · exact checkMaxToCanonSlice_sound maxToCanonShard4_1_ok idx (by omega) (by omega)
                                    · by_cases h18 : idx < 1059
                                      · exact checkMaxToCanonSlice_sound maxToCanonShard4_2_ok idx (by omega) (by omega)
                                      · by_cases h19 : idx < 1115
                                        · exact checkMaxToCanonSlice_sound maxToCanonShard4_3_ok idx (by omega) (by omega)
                                        · by_cases h20 : idx < 1170
                                          · exact checkMaxToCanonSlice_sound maxToCanonShard5_0_ok idx (by omega) (by omega)
                                          · by_cases h21 : idx < 1226
                                            · exact checkMaxToCanonSlice_sound maxToCanonShard5_1_ok idx (by omega) (by omega)
                                            · by_cases h22 : idx < 1282
                                              · exact checkMaxToCanonSlice_sound maxToCanonShard5_2_ok idx (by omega) (by omega)
                                              · by_cases h23 : idx < 1338
                                                · exact checkMaxToCanonSlice_sound maxToCanonShard5_3_ok idx (by omega) (by omega)
                                                · by_cases h24 : idx < 1393
                                                  · exact checkMaxToCanonSlice_sound maxToCanonShard6_0_ok idx (by omega) (by omega)
                                                  · by_cases h25 : idx < 1449
                                                    · exact checkMaxToCanonSlice_sound maxToCanonShard6_1_ok idx (by omega) (by omega)
                                                    · by_cases h26 : idx < 1505
                                                      · exact checkMaxToCanonSlice_sound maxToCanonShard6_2_ok idx (by omega) (by omega)
                                                      · by_cases h27 : idx < 1561
                                                        · exact checkMaxToCanonSlice_sound maxToCanonShard6_3_ok idx (by omega) (by omega)
                                                        · by_cases h28 : idx < 1617
                                                          · exact checkMaxToCanonSlice_sound maxToCanonShard7_0_ok idx (by omega) (by omega)
                                                          · by_cases h29 : idx < 1673
                                                            · exact checkMaxToCanonSlice_sound maxToCanonShard7_1_ok idx (by omega) (by omega)
                                                            · by_cases h30 : idx < 1729
                                                              · exact checkMaxToCanonSlice_sound maxToCanonShard7_2_ok idx (by omega) (by omega)
                                                              · exact checkMaxToCanonSlice_sound maxToCanonShard7_3_ok idx (by omega) hidx

private lemma survTaskOne_sound {tbl : Vec8 (Vec16 M210)} {ga3_0 ga3_2 ga3_3 ga3_4 : List M210}
    {m0 m1 m2 v3 : Nat} {idxs : List Nat}
    (hga0 : ga3_0 = (minMasks 0).map (gmaskAllow tbl 3))
    (hga2 : ga3_2 = (minMasks 2).map (gmaskAllow tbl 3))
    (hga3 : ga3_3 = (minMasks 3).map (gmaskAllow tbl 3))
    (hga4 : ga3_4 = (minMasks 4).map (gmaskAllow tbl 3))
    (hv3 : v3 = 0 ∨ v3 = 2 ∨ v3 = 3 ∨ v3 = 4)
    (hok : checkSurvTaskOne tbl ga3_0 ga3_2 ga3_3 ga3_4 (m0, m1, m2, v3, idxs) = true)
    {H : M210} (hpop : 21 ≤ H.pop)
    (hs0 : H.sub (gmaskAllow tbl 0 m0) = true)
    (hs1 : H.sub (gmaskAllow tbl 1 m1) = true)
    (hs2 : H.sub (gmaskAllow tbl 2 m2) = true)
    {m3 : Nat} (hm3 : m3 ∈ minMasks v3)
    (hs3 : H.sub (gmaskAllow tbl 3 m3) = true) :
    ∃ idx < 1785, H.sub (getMaxF0 idx) = true := by
  let a012 := ((gmaskAllow tbl 0 m0).and (gmaskAllow tbl 1 m1)).and (gmaskAllow tbl 2 m2)
  have hH_a012 : H.sub a012 = true := M210.sub_and (M210.sub_and hs0 hs1) hs2
  let g3 := gmaskAllow tbl 3 m3
  have hg3_mem : g3 ∈ (match v3 with | 0 => ga3_0 | 2 => ga3_2 | 3 => ga3_3 | _ => ga3_4) := by
    rcases hv3 with rfl | rfl | rfl | rfl
    · rw [hga0]; exact List.mem_map.mpr ⟨m3, hm3, rfl⟩
    · rw [hga2]; exact List.mem_map.mpr ⟨m3, hm3, rfl⟩
    · rw [hga3]; exact List.mem_map.mpr ⟨m3, hm3, rfl⟩
    · rw [hga4]; exact List.mem_map.mpr ⟨m3, hm3, rfl⟩
  have hH_f0 : H.sub (a012.and g3) = true := M210.sub_and hH_a012 hs3
  have hf0_pop : 21 ≤ (a012.and g3).pop := le_trans hpop (M210.pop_le_of_sub hH_f0)
  have hgo : ∀ ms ixs, checkSurvTaskOne.go a012 ms ixs = true →
      ∀ g ∈ ms, 21 ≤ (a012.and g).pop → ∃ idx < 1785, (a012.and g).sub (getMaxF0 idx) = true := by
    intro ms ixs hmg g hgmem hgpop
    induction ms generalizing ixs with
    | nil => simp at hgmem
    | cons g0 msr ih =>
      cases ixs with
      | nil =>
        simp only [checkSurvTaskOne.go] at hmg
        split_ifs at hmg with hpop0
        rcases List.mem_cons.mp hgmem with rfl | hgmsr
        · omega
        · exact ih [] hmg hgmsr
      | cons ix ixsr =>
        simp only [checkSurvTaskOne.go] at hmg
        split_ifs at hmg with hpop0
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hmg
          rcases List.mem_cons.mp hgmem with rfl | hgmsr
          · exact ⟨ix, hmg.1.1, hmg.1.2⟩
          · exact ih ixsr hmg.2 hgmsr
        · rcases List.mem_cons.mp hgmem with rfl | hgmsr
          · omega
          · exact ih (ix :: ixsr) hmg hgmsr
  simp only [checkSurvTaskOne] at hok
  obtain ⟨idx, hidx_lt, hidx_sub⟩ := hgo _ idxs hok g3 hg3_mem hf0_pop
  exact ⟨idx, hidx_lt, M210.sub_trans hH_f0 hidx_sub⟩

private theorem antichain_valid_tuple :
    antichainList.all (fun (a0, a1, a2, a3) =>
      (a0 == 5 || a0 == 6) && (a1 == 4 || a1 == 5 || a1 == 6) &&
      (a2 == 3 || a2 == 4 || a2 == 5 || a2 == 6) &&
      (a3 == 0 || a3 == 2 || a3 == 3 || a3 == 4)) = true := by
  decide +kernel

/-- **Main Stage 2B Soundness Theorem**:
Any `H : M210` with `21 ≤ H.pop` and 4 monotone cover masks `gm0..gm3 < 32768`
with `covSize` descending and `sum ≥ 18` satisfying `H.sub (gmaskAllow buildAllowTable c (gm_c))`
is isomorphic via some `(p4, p6)` to a subset of one of the 812 canonical `F0` classes. -/
theorem stage2b_complete (H : M210) (hpop : 21 ≤ H.pop)
    (gm0 gm1 gm2 gm3 : Nat)
    (hgm0 : gm0 < 32768) (hgm1 : gm1 < 32768) (hgm2 : gm2 < 32768) (hgm3 : gm3 < 32768)
    (hord01 : covSize gm1 ≤ covSize gm0) (hord12 : covSize gm2 ≤ covSize gm1)
    (hord23 : covSize gm3 ≤ covSize gm2)
    (hsum : 18 ≤ covSize gm0 + covSize gm1 + covSize gm2 + covSize gm3)
    (hs0 : H.sub (gmaskAllow buildAllowTable 0 gm0) = true)
    (hs1 : H.sub (gmaskAllow buildAllowTable 1 gm1) = true)
    (hs2 : H.sub (gmaskAllow buildAllowTable 2 gm2) = true)
    (hs3 : H.sub (gmaskAllow buildAllowTable 3 gm3) = true) :
    ∃ cid < 812, ∃ p4 p6 : Nat,
      isPerm4 p4 = true ∧ isPerm6 p6 = true ∧
      isPermImgSub p4 p6 H (getClassM210 cid) = true := by
  -- Step 1: Antichain domination
  have hmem0 := covSize_mem gm0 hgm0
  have hmem1 := covSize_mem gm1 hgm1
  have hmem2 := covSize_mem gm2 hgm2
  have hmem3 := covSize_mem gm3 hgm3
  have hac_ok := antichain_ok
  simp only [checkAntichainDom, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hac_ok
  have mem_vals : ∀ v, v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 → v ∈ [0, 2, 3, 4, 5, 6] := by
    intro v hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hac_disj := hac_ok (covSize gm0) (mem_vals _ hmem0) (covSize gm1) (mem_vals _ hmem1)
    (covSize gm2) (mem_vals _ hmem2) (covSize gm3) (mem_vals _ hmem3)
  rcases hac_disj with hnot | ⟨⟨a0, a1, a2, a3⟩, ha_mem, ha_le⟩
  · exfalso
    have ht4 : (decide (covSize gm0 ≥ covSize gm1) && decide (covSize gm1 ≥ covSize gm2) &&
        decide (covSize gm2 ≥ covSize gm3) &&
        decide (covSize gm0 + covSize gm1 + covSize gm2 + covSize gm3 ≥ 18)) = true := by
      simp [hord01, hord12, hord23, hsum]
    rw [ht4] at hnot; exact Bool.noConfusion hnot
  obtain ⟨⟨⟨ha0_le, ha1_le⟩, ha2_le⟩, ha3_le⟩ := ha_le
  -- Extract valid value ranges for (a0, a1, a2, a3)
  have hav := antichain_valid_tuple
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hav
  have hav_t := hav _ ha_mem
  have ha0v : a0 = 5 ∨ a0 = 6 := hav_t.1.1.1
  have ha1v : a1 = 4 ∨ a1 = 5 ∨ a1 = 6 := by rcases hav_t.1.1.2 with (h | h) | h <;> [left; right; right] <;> [skip; left; right] <;> exact h
  have ha2v : a2 = 3 ∨ a2 = 4 ∨ a2 = 5 ∨ a2 = 6 := by
    rcases hav_t.1.2 with ((h | h) | h) | h <;> [left; right; right; right] <;> [skip; left; right; right] <;> [skip; skip; left; right] <;> exact h
  have ha3v : a3 = 0 ∨ a3 = 2 ∨ a3 = 3 ∨ a3 = 4 := by
    rcases hav_t.2 with ((h | h) | h) | h <;> [left; right; right; right] <;> [skip; left; right; right] <;> [skip; skip; left; right] <;> exact h
  have ha0v6 : a0 = 0 ∨ a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 ∨ a0 = 6 := by
    rcases ha0v with rfl | rfl <;> simp
  have ha1v6 : a1 = 0 ∨ a1 = 2 ∨ a1 = 3 ∨ a1 = 4 ∨ a1 = 5 ∨ a1 = 6 := by
    rcases ha1v with rfl | rfl | rfl <;> simp
  have ha2v6 : a2 = 0 ∨ a2 = 2 ∨ a2 = 3 ∨ a2 = 4 ∨ a2 = 5 ∨ a2 = 6 := by
    rcases ha2v with rfl | rfl | rfl | rfl <;> simp
  have ha3v6 : a3 = 0 ∨ a3 = 2 ∨ a3 = 3 ∨ a3 = 4 ∨ a3 = 5 ∨ a3 = 6 := by
    rcases ha3v with rfl | rfl | rfl | rfl <;> simp
  -- Step 2: Minimal subgraphs m0..m3
  obtain ⟨m0, hm0, hsub0⟩ := minimalByV_complete a0 ha0v6 gm0 hgm0 ha0_le
  obtain ⟨m1, hm1, hsub1⟩ := minimalByV_complete a1 ha1v6 gm1 hgm1 ha1_le
  obtain ⟨m2, hm2, hsub2⟩ := minimalByV_complete a2 ha2v6 gm2 hgm2 ha2_le
  obtain ⟨m3, hm3, hsub3⟩ := minimalByV_complete a3 ha3v6 gm3 hgm3 ha3_le
  have hs0' := M210.sub_trans hs0 (gmaskAllow_mono buildAllowTable 0 hsub0)
  have hs1' := M210.sub_trans hs1 (gmaskAllow_mono buildAllowTable 1 hsub1)
  have hs2' := M210.sub_trans hs2 (gmaskAllow_mono buildAllowTable 2 hsub2)
  have hs3' := M210.sub_trans hs3 (gmaskAllow_mono buildAllowTable 3 hsub3)
  -- Unpack checkReachableComplete
  have hrc := checkReachableComplete_ok
  simp only [List.all_eq_true] at hrc
  have hrc_ac := hrc (a0, a1, a2, a3) ha_mem
  dsimp only [checkReachableAc] at hrc_ac
  cases hfo0 : orbs0Table.find? (fun e => e.1 == a0) with
  | none => simp [hfo0] at hrc_ac
  | some e0 =>
    rcases e0 with ⟨v0_, reps0, wits0⟩
    simp only [hfo0, List.all_eq_true] at hrc_ac
    have he0_mem := List.mem_of_find?_eq_some hfo0
    have he0_pred : v0_ = a0 := by simpa using List.find?_some hfo0
    subst he0_pred
    -- Step 3: Orbit 0 reduction via orbs0_ok
    have ho0 := orbs0_ok
    simp only [checkOrbs0, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at ho0
    have ho0_e := ho0 _ he0_mem
    have hzip0 := ho0_e.2
    obtain ⟨idx0, hidx0, hm0_eq⟩ := List.getElem_of_mem hm0
    have hlen0 : (minMasks v0_).length = wits0.length := ho0_e.1.2
    have hzip0_mem : ((minMasks v0_)[idx0], wits0[idx0]'(by omega)) ∈ List.zip (minMasks v0_) wits0 := by
      rw [List.mem_iff_getElem]
      exact ⟨idx0, by rw [List.length_zip, ← hlen0, Nat.min_self]; exact hidx0, by simp⟩
    have hp0_res := hzip0 _ hzip0_mem
    dsimp only at hp0_res
    let p0 := wits0[idx0]'(by omega)
    have hp0 : isPerm6 p0 = true := hp0_res.1
    let r0 := permG15 (decPerm6 p0) (G15.ofNat m0)
    have hr0 : r0 ∈ reps0 := List.mem_of_elem_eq_true (by simpa [r0, p0, hm0_eq] using hp0_res.2)
    let H1 := permM210 isPerm4_id hp0 H
    have hpop1 : 21 ≤ H1.pop := by rw [permM210_pop]; exact hpop
    have h1_s0 : H1.sub (gmaskAllow buildAllowTable 0 r0) = true := by
      have := permM210_gmaskAllow isPerm4_id hp0 (c := 0) (gm := m0) (by omega) hs0'
      rw [decPerm4_id (by omega)] at this; exact this
    let m1_1 := permG15 (decPerm6 p0) (G15.ofNat m1)
    let m2_1 := permG15 (decPerm6 p0) (G15.ofNat m2)
    let m3_1 := permG15 (decPerm6 p0) (G15.ofNat m3)
    have hm1_1 : m1_1 ∈ minMasks a1 := minMasks_perm6_closed ha1v6 hp0 hm1
    have hm2_1 : m2_1 ∈ minMasks a2 := minMasks_perm6_closed ha2v6 hp0 hm2
    have hm3_1 : m3_1 ∈ minMasks a3 := minMasks_perm6_closed ha3v6 hp0 hm3
    have h1_s1 : H1.sub (gmaskAllow buildAllowTable 1 m1_1) = true := by
      have := permM210_gmaskAllow isPerm4_id hp0 (c := 1) (gm := m1) (by omega) hs1'
      rw [decPerm4_id (by omega)] at this; exact this
    have h1_s2 : H1.sub (gmaskAllow buildAllowTable 2 m2_1) = true := by
      have := permM210_gmaskAllow isPerm4_id hp0 (c := 2) (gm := m2) (by omega) hs2'
      rw [decPerm4_id (by omega)] at this; exact this
    have h1_s3 : H1.sub (gmaskAllow buildAllowTable 3 m3_1) = true := by
      have := permM210_gmaskAllow isPerm4_id hp0 (c := 3) (gm := m3) (by omega) hs3'
      rw [decPerm4_id (by omega)] at this; exact this
    -- Step 4: Orbit 1 reduction via orbs1_ok
    have hrc_r0 := hrc_ac r0 hr0
    cases hfo1 : orbs1Table.find? (fun e => e.1 == r0 && e.2.1 == a1) with
    | none => simp [hfo1] at hrc_r0
    | some e1 =>
      rcases e1 with ⟨r0_, a1_, reps1, wits1⟩
      simp only [hfo1, List.all_eq_true] at hrc_r0
      have he1_mem := List.mem_of_find?_eq_some hfo1
      have he1_pred := List.find?_some hfo1
      simp only [Bool.and_eq_true, beq_iff_eq] at he1_pred
      obtain ⟨hr0_eq, ha1_eq⟩ := he1_pred
      have ho1 := orbs1_ok
      simp only [checkOrbs1, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at ho1
      have ho1_e := ho1 _ he1_mem
      have hzip1 := ho1_e.2
      obtain ⟨idx1, hidx1, hm1_eq⟩ := List.getElem_of_mem (ha1_eq ▸ hm1_1)
      have hlen1 : (minMasks a1_).length = wits1.length := ho1_e.1.2
      have hzip1_mem : ((minMasks a1_)[idx1], wits1[idx1]'(by omega)) ∈ List.zip (minMasks a1_) wits1 := by
        rw [List.mem_iff_getElem]
        exact ⟨idx1, by rw [List.length_zip, ← hlen1, Nat.min_self]; exact hidx1, by simp⟩
      have hp1_res := hzip1 _ hzip1_mem
      dsimp only at hp1_res
      let p1 := wits1[idx1]'(by omega)
      have hp1 : isPerm6 p1 = true := hp1_res.1.1
      have hp1_fix0 : permG15 (decPerm6 p1) (G15.ofNat r0) = r0 := hr0_eq ▸ hp1_res.1.2
      let r1 := permG15 (decPerm6 p1) (G15.ofNat m1_1)
      have hr1 : r1 ∈ reps1 := List.mem_of_elem_eq_true (by simpa [r1, p1, hm1_eq] using hp1_res.2)
      let H2 := permM210 isPerm4_id hp1 H1
      have hpop2 : 21 ≤ H2.pop := by rw [permM210_pop]; exact hpop1
      have h2_s0 : H2.sub (gmaskAllow buildAllowTable 0 r0) = true := by
        have := permM210_gmaskAllow isPerm4_id hp1 (c := 0) (gm := r0) (by omega) h1_s0
        rw [decPerm4_id (by omega), hp1_fix0] at this; exact this
      have h2_s1 : H2.sub (gmaskAllow buildAllowTable 1 r1) = true := by
        have := permM210_gmaskAllow isPerm4_id hp1 (c := 1) (gm := m1_1) (by omega) h1_s1
        rw [decPerm4_id (by omega)] at this; exact this
      let m2_2 := permG15 (decPerm6 p1) (G15.ofNat m2_1)
      let m3_2 := permG15 (decPerm6 p1) (G15.ofNat m3_1)
      have hm2_2 : m2_2 ∈ minMasks a2 := minMasks_perm6_closed ha2v6 hp1 hm2_1
      have hm3_2 : m3_2 ∈ minMasks a3 := minMasks_perm6_closed ha3v6 hp1 hm3_1
      have h2_s2 : H2.sub (gmaskAllow buildAllowTable 2 m2_2) = true := by
        have := permM210_gmaskAllow isPerm4_id hp1 (c := 2) (gm := m2_1) (by omega) h1_s2
        rw [decPerm4_id (by omega)] at this; exact this
      have h2_s3 : H2.sub (gmaskAllow buildAllowTable 3 m3_2) = true := by
        have := permM210_gmaskAllow isPerm4_id hp1 (c := 3) (gm := m3_1) (by omega) h1_s3
        rw [decPerm4_id (by omega)] at this; exact this
      -- Step 5: Orbit 2 reduction via allOrbs2_ok
      have hrc_r1 := hrc_r0 r1 hr1
      cases hfo2 : (allOrbs2.filter (fun e => e.1 == r0 && e.2.2.1 == a2)).find? (fun e => e.2.1 == r1) with
      | none => simp [hfo2] at hrc_r1
      | some e2 =>
        rcases e2 with ⟨r0__, r1_, a2_, reps2, wits2⟩
        simp only [hfo2, List.all_eq_true] at hrc_r1
        have he2_mem_filt := List.mem_of_find?_eq_some hfo2
        simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at he2_mem_filt
        have he2_mem := he2_mem_filt.1
        have he2_pred1 : r0__ = r0 := he2_mem_filt.2.1
        have he2_pred2 : a2_ = a2 := he2_mem_filt.2.2
        have he2_pred3 : r1_ = r1 := by simpa using List.find?_some hfo2
        have ho2 := allOrbs2_ok
        simp only [checkOrbs2List, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at ho2
        have ho2_e := ho2 _ he2_mem
        have hzip2 := ho2_e.2
        obtain ⟨idx2, hidx2, hm2_eq⟩ := List.getElem_of_mem (he2_pred2 ▸ hm2_2)
        have hlen2 : (minMasks a2_).length = wits2.length := ho2_e.1.2
        have hzip2_mem : ((minMasks a2_)[idx2], wits2[idx2]'(by omega)) ∈ List.zip (minMasks a2_) wits2 := by
          rw [List.mem_iff_getElem]
          exact ⟨idx2, by rw [List.length_zip, ← hlen2, Nat.min_self]; exact hidx2, by simp⟩
        have hp2_res := hzip2 _ hzip2_mem
        dsimp only at hp2_res
        let p2 := wits2[idx2]'(by omega)
        have hp2 : isPerm6 p2 = true := hp2_res.1.1.1
        have hp2_fix0 : permG15 (decPerm6 p2) (G15.ofNat r0) = r0 := he2_pred1 ▸ hp2_res.1.1.2
        have hp2_fix1 : permG15 (decPerm6 p2) (G15.ofNat r1) = r1 := he2_pred3 ▸ hp2_res.1.2
        let r2 := permG15 (decPerm6 p2) (G15.ofNat m2_2)
        have hr2 : r2 ∈ reps2 := List.mem_of_elem_eq_true (by simpa [r2, p2, hm2_eq] using hp2_res.2)
        let H3 := permM210 isPerm4_id hp2 H2
        have hpop3 : 21 ≤ H3.pop := by rw [permM210_pop]; exact hpop2
        have h3_s0 : H3.sub (gmaskAllow buildAllowTable 0 r0) = true := by
          have := permM210_gmaskAllow isPerm4_id hp2 (c := 0) (gm := r0) (by omega) h2_s0
          rw [decPerm4_id (by omega), hp2_fix0] at this; exact this
        have h3_s1 : H3.sub (gmaskAllow buildAllowTable 1 r1) = true := by
          have := permM210_gmaskAllow isPerm4_id hp2 (c := 1) (gm := r1) (by omega) h2_s1
          rw [decPerm4_id (by omega), hp2_fix1] at this; exact this
        have h3_s2 : H3.sub (gmaskAllow buildAllowTable 2 r2) = true := by
          have := permM210_gmaskAllow isPerm4_id hp2 (c := 2) (gm := m2_2) (by omega) h2_s2
          rw [decPerm4_id (by omega)] at this; exact this
        let m3_3 := permG15 (decPerm6 p2) (G15.ofNat m3_2)
        have hm3_3 : m3_3 ∈ minMasks a3 := minMasks_perm6_closed ha3v6 hp2 hm3_2
        have h3_s3 : H3.sub (gmaskAllow buildAllowTable 3 m3_3) = true := by
          have := permM210_gmaskAllow isPerm4_id hp2 (c := 3) (gm := m3_2) (by omega) h2_s3
          rw [decPerm4_id (by omega)] at this; exact this
        -- Step 6: Surviving task hit via checkReachableComplete_ok + allSurvTasks_ok
        have hrc_r2 := hrc_r1 r2 hr2
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hrc_r2
        have ⟨idx, hidx_lt, hH3_sub⟩ : ∃ idx < 1785, H3.sub (getMaxF0 idx) = true := by
          rcases hrc_r2 with helem_k | hlt21
          · have hmem_k := List.mem_of_elem_eq_true helem_k
            simp only [List.mem_filterMap, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hmem_k
            rcases hmem_k with ⟨t, ⟨ht_mem, htr0, hta3⟩, ht_eq⟩
            by_cases htr1 : t.2.1 = r1
            · simp only [htr1, ↓reduceIte, Option.some.injEq] at ht_eq
              rcases t with ⟨tm0, tm1, tm2, tv3, tidxs⟩
              dsimp only at htr0 hta3 htr1 ht_eq
              subst htr0; subst hta3; subst htr1; subst ht_eq
              have hst := allSurvTasks_ok
              simp only [checkSurvTasks, List.all_eq_true] at hst
              exact survTaskOne_sound rfl rfl rfl rfl ha3v (hst _ ht_mem) hpop3
                h3_s0 h3_s1 h3_s2 hm3_3 h3_s3
            · simp [htr1] at ht_eq
          · exfalso
            let a01 := (gmaskAllow buildAllowTable 0 r0).and (gmaskAllow buildAllowTable 1 r1)
            let ga2List : List (Nat × M210) :=
              (minMasks a2).map (fun m => (m, gmaskAllow buildAllowTable 2 m))
            have hlkp : (match ga2List.find? (fun p => p.1 == r2) with
                | some p => p.2
                | none => gmaskAllow buildAllowTable 2 r2) = gmaskAllow buildAllowTable 2 r2 := by
              cases hf : ga2List.find? (fun p => p.1 == r2) with
              | none => rfl
              | some p =>
                have hp_mem := List.mem_of_find?_eq_some hf
                have hp_eq : p.1 = r2 := by simpa using List.find?_some hf
                simp only [ga2List, List.mem_map] at hp_mem
                rcases hp_mem with ⟨m, _, rfl⟩
                dsimp only at hp_eq; subst hp_eq; rfl
            rw [hlkp] at hlt21
            have hsub012 : H3.sub (a01.and (gmaskAllow buildAllowTable 2 r2)) = true :=
              M210.sub_and (M210.sub_and h3_s0 h3_s1) h3_s2
            have hle := M210.pop_le_of_sub hsub012
            dsimp only [a01] at hle
            omega
        -- Step 7: Canonical mapping + permutation composition
        obtain ⟨hcid, hpc4, hpc6, hpc_img⟩ := maxToCanon_all idx hidx_lt
        let cid := (getMaxToCanon idx).1
        let p4c := (getMaxToCanon idx).2.1
        let p6c := (getMaxToCanon idx).2.2
        change cid < 812 at hcid
        change isPerm4 p4c = true at hpc4
        change isPerm6 p6c = true at hpc6
        change isPermImgSub p4c p6c (getMaxF0 idx) (getClassM210 cid) = true at hpc_img
        have hH3_mono : (permM210 hpc4 hpc6 H3).sub (permM210 hpc4 hpc6 (getMaxF0 idx)) = true := by
          rw [M210.sub_iff]; intro ri' hri' hH3'
          rw [permM210, M210.ofFn_get _ hri'] at hH3' ⊢
          let inv4 := invPerm4 p4c hpc4; have hinv4 := invPerm4_isPerm4 p4c hpc4
          let inv6 := invPerm6 p6c hpc6; have hinv6 := invPerm6_isPerm6 p6c hpc6
          have hlt_inv := (getRBool_getRIdx (by rw [permB10_count hinv4 hinv6, getRBool_count hri'])).1
          exact (M210.sub_iff _ _).mp hH3_sub _ hlt_inv hH3'
        have hH3_canon' : (permM210 hpc4 hpc6 H3).sub (getClassM210 cid) = true :=
          M210.sub_trans hH3_mono (permM210_sub_of_isPermImgSub hpc4 hpc6 hpc_img)
        -- Compose p0, p1, p2, (p4c, p6c)
        let q4_1 := compPerm4 idPerm4 idPerm4
        let q6_1 := compPerm6 p1 p0
        let q4_2 := compPerm4 idPerm4 q4_1
        let q6_2 := compPerm6 p2 q6_1
        let q4_3 := compPerm4 p4c q4_2
        let q6_3 := compPerm6 p6c q6_2
        have hq1_4 := (compPerm4_spec isPerm4_id isPerm4_id).1
        have hq1_6 := (compPerm6_spec hp1 hp0).1
        have hq2_4 := (compPerm4_spec isPerm4_id hq1_4).1
        have hq2_6 := (compPerm6_spec hp2 hq1_6).1
        have hq3_4 := (compPerm4_spec hpc4 hq2_4).1
        have hq3_6 := (compPerm6_spec hpc6 hq2_6).1
        -- Collapse permM210 steps into permM210 hq3_4 hq3_6 H
        have hstep1 : isPermImgSub q4_1 q6_1 H (permM210 isPerm4_id hp1 H1) = true :=
          permM210_comp_sub isPerm4_id hp1 isPerm4_id hp0 H (M210.sub_refl _)
        have hstep2 : (permM210 hq1_4 hq1_6 H).sub H2 = true :=
          permM210_sub_of_isPermImgSub hq1_4 hq1_6 hstep1
        have hstep3 : isPermImgSub q4_2 q6_2 H (permM210 isPerm4_id hp2 H2) = true :=
          permM210_comp_sub isPerm4_id hp2 hq1_4 hq1_6 H (by
            -- permM210 monotone under M210.sub
            rw [M210.sub_iff]; intro ri' hri' h'
            rw [permM210, M210.ofFn_get _ hri'] at h' ⊢
            let inv4 := invPerm4 idPerm4 isPerm4_id; have hinv4 := invPerm4_isPerm4 idPerm4 isPerm4_id
            let inv6 := invPerm6 p2 hp2; have hinv6 := invPerm6_isPerm6 p2 hp2
            have hlt := (getRBool_getRIdx (by rw [permB10_count hinv4 hinv6, getRBool_count hri'])).1
            exact (M210.sub_iff _ _).mp hstep2 _ hlt h')
        have hstep4 : (permM210 hq2_4 hq2_6 H).sub H3 = true :=
          permM210_sub_of_isPermImgSub hq2_4 hq2_6 hstep3
        have hfinal : isPermImgSub q4_3 q6_3 H (getClassM210 cid) = true :=
          permM210_comp_sub hpc4 hpc6 hq2_4 hq2_6 H (M210.sub_trans (by
            rw [M210.sub_iff]; intro ri' hri' h'
            rw [permM210, M210.ofFn_get _ hri'] at h' ⊢
            let inv4 := invPerm4 p4c hpc4; have hinv4 := invPerm4_isPerm4 p4c hpc4
            let inv6 := invPerm6 p6c hpc6; have hinv6 := invPerm6_isPerm6 p6c hpc6
            have hlt := (getRBool_getRIdx (by rw [permB10_count hinv4 hinv6, getRBool_count hri'])).1
            exact (M210.sub_iff _ _).mp hstep4 _ hlt h') hH3_canon')
        exact ⟨cid, hcid, q4_3, q6_3, hq3_4, hq3_6, hfinal⟩

end Erdos811.C7m10
