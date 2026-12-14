import Erdos811.C7m10CoversData
import Erdos811.C7m10Covers0
import Erdos811.C7m10Covers1
import Erdos811.C7m10Covers2
import Erdos811.C7m10Covers3
import Erdos811.C7m10Covers4
import Erdos811.C7m10Covers5
import Erdos811.C7m10Covers6
import Erdos811.C7m10Covers7
import Erdos811.Core

namespace Erdos811.C7m10

/-!
# C7 at m = 10: Soundness Theorems for the 32,768 Explicit Covers & Minimal Subgraphs

Combines the 8 parallel verification shards `C7m10Covers0..7` into clean kernel theorems:
- `covCode_valid`: every `gm < 32768` has a valid 12-bit bipartite cover `< 4096` and `covSize gm ∈ {0,2,3,4,5,6}`.
- `covSizeFast_eq_covSize`: `covSizeFast gm = covSize gm` for all `gm < 32768`.
- `minimalByV_complete`: for every `v ∈ {0,2,3,4,5,6}` and `gm < 32768` with `v ≤ covSize gm`,
  there exists `h ∈ minMasks v` with `isSub15 h gm`.
-/

def bitAt (m e : Nat) : Bool := (m / pow2 e) % 2 == 1

def isSub15 (h gm : Nat) : Prop := ∀ e, e < 15 → bitAt h e = true → bitAt gm e = true

lemma isSub15_refl (m : Nat) : isSub15 m m := fun _ _ h => h

lemma isSub15_trans {a b c : Nat} (hab : isSub15 a b) (hbc : isSub15 b c) : isSub15 a c :=
  fun e he ha => hbc e he (hab e he ha)

lemma isSub15_zero (gm : Nat) : isSub15 0 gm := by
  intro e _ h
  simp [bitAt] at h

lemma pow2_eq_two_pow {k : Nat} (hk : k < 15) : pow2 k = 2 ^ k := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
    k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

lemma pow12_eq {k : Nat} (hk : k < 8) : pow12 k = 4096 ^ k := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma bitAt_sub_pow2 {gm e : Nat} (he : e < 15) (hbit : bitAt gm e = true) :
    gm - pow2 e < gm ∧ isSub15 (gm - pow2 e) gm := by
  have hpe : pow2 e = 2 ^ e := pow2_eq_two_pow he
  have hpos : 0 < pow2 e := by rw [hpe]; exact Nat.pow_pos (by omega)
  have hmod1 : (gm / 2 ^ e) % 2 = 1 := by
    simpa [bitAt, hpe, beq_iff_eq] using hbit
  have hdiv_pos : 1 ≤ gm / 2 ^ e := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hmod1)
  have hle : 2 ^ e ≤ gm := by
    have h := Nat.mul_le_mul_right (2 ^ e) hdiv_pos
    have h2 : (gm / 2 ^ e) * 2 ^ e ≤ gm := Nat.div_mul_le_self gm (2 ^ e)
    omega
  refine ⟨by omega, ?_⟩
  intro e' he' hsub
  have hpe' : pow2 e' = 2 ^ e' := pow2_eq_two_pow he'
  simp only [bitAt, hpe', beq_iff_eq] at hsub ⊢
  rw [hpe] at hsub
  by_cases hlt : e' < e
  · rcases Nat.exists_eq_add_of_lt hlt with ⟨d, rfl⟩
    have hmul : 2 ^ (e' + d + 1) = (2 * 2 ^ d) * 2 ^ e' := by
      rw [Nat.pow_succ, Nat.pow_add]; ring
    have hsub_div : (gm - 2 ^ (e' + d + 1)) / 2 ^ e' = gm / 2 ^ e' - 2 * 2 ^ d := by
      have hsub_eq : gm - 2 ^ (e' + d + 1) = gm - 2 ^ e' * (2 * 2 ^ d) := by rw [hmul, mul_comm]
      rw [hsub_eq]
      exact Nat.sub_mul_div gm (2 ^ e') (2 * 2 ^ d)
    rw [hsub_div] at hsub
    have hle_div : 2 * 2 ^ d ≤ gm / 2 ^ e' := by
      rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by omega)), ← hmul]
      exact hle
    omega
  · by_cases heq : e' = e
    · subst heq
      have hdiv_sub : (gm - 2 ^ e') / 2 ^ e' = gm / 2 ^ e' - 1 := by
        have h1 : gm - 2 ^ e' = gm - 2 ^ e' * 1 := by simp
        rw [h1]
        exact Nat.sub_mul_div gm (2 ^ e') 1
      rw [hdiv_sub] at hsub
      omega
    · have hgt : e < e' := by omega
      rcases Nat.exists_eq_add_of_lt hgt with ⟨d, rfl⟩
      have hexp : 2 ^ (e + d + 1) = (2 * 2 ^ d) * 2 ^ e := by
        rw [Nat.pow_succ, Nat.pow_add]; ring
      let q := gm / 2 ^ (e + d + 1)
      let r := gm % 2 ^ (e + d + 1)
      have hqr : gm = q * 2 ^ (e + d + 1) + r := by
        have h := (Nat.div_add_mod gm (2 ^ (e + d + 1))).symm
        rwa [mul_comm] at h
      have hr_lt : r < 2 ^ (e + d + 1) := Nat.mod_lt gm (Nat.pow_pos (by omega))
      have hr_ge : 2 ^ e ≤ r := by
        have hdiv_e : gm / 2 ^ e = q * (2 * 2 ^ d) + r / 2 ^ e := by
          conv_lhs => rw [hqr, hexp, ← Nat.mul_assoc, Nat.mul_comm (q * (2 * 2 ^ d)) (2 ^ e)]
          rw [Nat.mul_add_div (Nat.pow_pos (by omega))]
        rw [show q * (2 * 2 ^ d) = 2 * (q * 2 ^ d) by ring] at hdiv_e
        have hr_div_mod : (r / 2 ^ e) % 2 = 1 := by
          have hmod2 : (2 * (q * 2 ^ d) + r / 2 ^ e) % 2 = (r / 2 ^ e) % 2 := Nat.mul_add_mod 2 (q * 2 ^ d) (r / 2 ^ e)
          rw [← hdiv_e] at hmod2
          omega
        have hr_div_pos : 1 ≤ r / 2 ^ e := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hr_div_mod)
        have hmul_le := Nat.div_mul_le_self r (2 ^ e)
        have hmul1 : 1 * 2 ^ e ≤ (r / 2 ^ e) * 2 ^ e := Nat.mul_le_mul_right _ hr_div_pos
        omega
      have hsub_eq : gm - 2 ^ e = q * 2 ^ (e + d + 1) + (r - 2 ^ e) := by omega
      have hsub_div : (gm - 2 ^ e) / 2 ^ (e + d + 1) = q := by
        rw [hsub_eq, Nat.mul_comm q, Nat.mul_add_div (Nat.pow_pos (by omega)),
          Nat.div_eq_of_lt (by omega)]
        omega
      rw [hsub_div] at hsub
      exact hsub

private lemma checkCoversWord_unpack {j base w : Nat}
    (h : checkCoversWord.go j base w = true) :
    ∀ r < j,
      let code := (w / 4096 ^ r) % 4096
      checkCoverOne (base + r) code = true ∧
      covSizeFast (base + r) = pop6 (code / 64) + pop6 (code % 64) := by
  induction j generalizing base w with
  | zero => intro r hr; omega
  | succ j' ih =>
    intro r hr
    unfold checkCoversWord.go at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases r with _ | r'
    · dsimp only
      simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero]
      exact ⟨h.1.1, h.1.2⟩
    · have ih' := ih h.2 r' (by omega)
      simp only [Nat.div_div_eq_div_mul, ← Nat.pow_succ', add_assoc] at ih'
      simpa [add_assoc, add_left_comm, add_comm] using ih'

private lemma checkVec8Covers_unpack {base : Nat} {v : Vec8 Nat}
    (h : checkVec8Covers base v = true) :
    ∀ k < 8, checkCoversWord (base + 8 * k) (v.get k) = true := by
  unfold checkVec8Covers at h
  simp only [Bool.and_eq_true] at h
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Vec8.get, h]

private lemma checkVec16Covers_unpack {base : Nat} {v : Vec16 (Vec8 Nat)}
    (h : checkVec16Covers base v = true) :
    ∀ j < 16, checkVec8Covers (base + 64 * j) (v.get j) = true := by
  unfold checkVec16Covers at h
  simp only [Bool.and_eq_true] at h
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
    j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Vec16.get, h]

private lemma coverBlock_all (i : Nat) (hi : i < 32) :
    checkVec16Covers (1024 * i) (coverTree.get i) = true := by
  rcases (by omega :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [coverTree, Vec32.get,
      covBlock0_ok, covBlock1_ok, covBlock2_ok, covBlock3_ok,
      covBlock4_ok, covBlock5_ok, covBlock6_ok, covBlock7_ok,
      covBlock8_ok, covBlock9_ok, covBlock10_ok, covBlock11_ok,
      covBlock12_ok, covBlock13_ok, covBlock14_ok, covBlock15_ok,
      covBlock16_ok, covBlock17_ok, covBlock18_ok, covBlock19_ok,
      covBlock20_ok, covBlock21_ok, covBlock22_ok, covBlock23_ok,
      covBlock24_ok, covBlock25_ok, covBlock26_ok, covBlock27_ok,
      covBlock28_ok, covBlock29_ok, covBlock30_ok, covBlock31_ok]

theorem covCode_valid (gm : Nat) (hgm : gm < 32768) :
    checkCoverOne gm (covCode gm) = true ∧ covSizeFast gm = covSize gm := by
  have hi : gm / 1024 < 32 := by omega
  have hj : (gm / 64) % 16 < 16 := Nat.mod_lt _ (by omega)
  have hk : (gm / 8) % 8 < 8 := Nat.mod_lt _ (by omega)
  have hr : gm % 8 < 8 := Nat.mod_lt _ (by omega)
  have h16 := coverBlock_all (gm / 1024) hi
  have h8 := checkVec16Covers_unpack h16 ((gm / 64) % 16) hj
  have hw := checkVec8Covers_unpack h8 ((gm / 8) % 8) hk
  have hu := checkCoversWord_unpack hw (gm % 8) hr
  have hid : 1024 * (gm / 1024) + 64 * ((gm / 64) % 16) + 8 * ((gm / 8) % 8) + gm % 8 = gm := by omega
  have hpow : pow12 (gm % 8) = 4096 ^ (gm % 8) := pow12_eq hr
  have hcov : covCode gm = ((((coverTree.get (gm / 1024)).get ((gm / 64) % 16)).get ((gm / 8) % 8)) / 4096 ^ (gm % 8)) % 4096 := by
    simp [covCode, hpow]
  rw [hid] at hu
  refine ⟨?_, ?_⟩
  · simpa [hcov] using hu.1
  · unfold covSize
    rw [hcov]
    exact hu.2

theorem covSize_mem (gm : Nat) (hgm : gm < 32768) :
    covSize gm = 0 ∨ covSize gm = 2 ∨ covSize gm = 3 ∨
    covSize gm = 4 ∨ covSize gm = 5 ∨ covSize gm = 6 := by
  have h := (covCode_valid gm hgm).1
  unfold checkCoverOne at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  unfold covSize
  dsimp only
  omega

private lemma checkDropWord8_unpack {j base cw dw : Nat}
    (h : checkDropWord8.go j base cw dw = true) :
    ∀ r < j,
      let code := (cw / 4096 ^ r) % 4096
      let sz := pop6 (code / 64) + pop6 (code % 64)
      let w20 := (dw / 1048576 ^ r) % 1048576
      checkMinOne 2 (base + r) sz (w20 % 16) = true ∧
      checkMinOne 3 (base + r) sz ((w20 / 16) % 16) = true ∧
      checkMinOne 4 (base + r) sz ((w20 / 256) % 16) = true ∧
      checkMinOne 5 (base + r) sz ((w20 / 4096) % 16) = true ∧
      checkMinOne 6 (base + r) sz ((w20 / 65536) % 16) = true := by
  induction j generalizing base cw dw with
  | zero => intro r hr; omega
  | succ j' ih =>
    intro r hr
    unfold checkDropWord8.go at h
    simp only [Bool.and_eq_true] at h
    rcases r with _ | r'
    · dsimp only
      simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero]
      exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩
    · have ih' := ih h.2 r' (by omega)
      simp only [Nat.div_div_eq_div_mul, ← Nat.pow_succ', add_assoc] at ih'
      simpa [add_assoc, add_left_comm, add_comm] using ih'

private lemma checkDropVec8_unpack {base : Nat} {cv dv : Vec8 Nat}
    (h : checkDropVec8 base cv dv = true) :
    ∀ k < 8, checkDropWord8 (base + 8 * k) (cv.get k) (dv.get k) = true := by
  unfold checkDropVec8 at h
  simp only [Bool.and_eq_true] at h
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Vec8.get, h]

private lemma checkDropVec16_unpack {base : Nat} {cv dv : Vec16 (Vec8 Nat)}
    (h : checkDropVec16 base cv dv = true) :
    ∀ j < 16, checkDropVec8 (base + 64 * j) (cv.get j) (dv.get j) = true := by
  unfold checkDropVec16 at h
  simp only [Bool.and_eq_true] at h
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
    j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Vec16.get, h]

private lemma dropBlock_all (i : Nat) (hi : i < 32) :
    ∃ dv : Vec16 (Vec8 Nat), checkDropVec16 (1024 * i) (coverTree.get i) dv = true := by
  rcases (by omega :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨dropBlock0, by simp [coverTree, Vec32.get, minBlock0_ok]⟩
  · exact ⟨dropBlock1, by simp [coverTree, Vec32.get, minBlock1_ok]⟩
  · exact ⟨dropBlock2, by simp [coverTree, Vec32.get, minBlock2_ok]⟩
  · exact ⟨dropBlock3, by simp [coverTree, Vec32.get, minBlock3_ok]⟩
  · exact ⟨dropBlock4, by simp [coverTree, Vec32.get, minBlock4_ok]⟩
  · exact ⟨dropBlock5, by simp [coverTree, Vec32.get, minBlock5_ok]⟩
  · exact ⟨dropBlock6, by simp [coverTree, Vec32.get, minBlock6_ok]⟩
  · exact ⟨dropBlock7, by simp [coverTree, Vec32.get, minBlock7_ok]⟩
  · exact ⟨dropBlock8, by simp [coverTree, Vec32.get, minBlock8_ok]⟩
  · exact ⟨dropBlock9, by simp [coverTree, Vec32.get, minBlock9_ok]⟩
  · exact ⟨dropBlock10, by simp [coverTree, Vec32.get, minBlock10_ok]⟩
  · exact ⟨dropBlock11, by simp [coverTree, Vec32.get, minBlock11_ok]⟩
  · exact ⟨dropBlock12, by simp [coverTree, Vec32.get, minBlock12_ok]⟩
  · exact ⟨dropBlock13, by simp [coverTree, Vec32.get, minBlock13_ok]⟩
  · exact ⟨dropBlock14, by simp [coverTree, Vec32.get, minBlock14_ok]⟩
  · exact ⟨dropBlock15, by simp [coverTree, Vec32.get, minBlock15_ok]⟩
  · exact ⟨dropBlock16, by simp [coverTree, Vec32.get, minBlock16_ok]⟩
  · exact ⟨dropBlock17, by simp [coverTree, Vec32.get, minBlock17_ok]⟩
  · exact ⟨dropBlock18, by simp [coverTree, Vec32.get, minBlock18_ok]⟩
  · exact ⟨dropBlock19, by simp [coverTree, Vec32.get, minBlock19_ok]⟩
  · exact ⟨dropBlock20, by simp [coverTree, Vec32.get, minBlock20_ok]⟩
  · exact ⟨dropBlock21, by simp [coverTree, Vec32.get, minBlock21_ok]⟩
  · exact ⟨dropBlock22, by simp [coverTree, Vec32.get, minBlock22_ok]⟩
  · exact ⟨dropBlock23, by simp [coverTree, Vec32.get, minBlock23_ok]⟩
  · exact ⟨dropBlock24, by simp [coverTree, Vec32.get, minBlock24_ok]⟩
  · exact ⟨dropBlock25, by simp [coverTree, Vec32.get, minBlock25_ok]⟩
  · exact ⟨dropBlock26, by simp [coverTree, Vec32.get, minBlock26_ok]⟩
  · exact ⟨dropBlock27, by simp [coverTree, Vec32.get, minBlock27_ok]⟩
  · exact ⟨dropBlock28, by simp [coverTree, Vec32.get, minBlock28_ok]⟩
  · exact ⟨dropBlock29, by simp [coverTree, Vec32.get, minBlock29_ok]⟩
  · exact ⟨dropBlock30, by simp [coverTree, Vec32.get, minBlock30_ok]⟩
  · exact ⟨dropBlock31, by simp [coverTree, Vec32.get, minBlock31_ok]⟩

private lemma checkMinOne_step (v gm : Nat) (hgm : gm < 32768)
    (hv : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) :
    ∃ e : Nat, checkMinOne v gm (covSize gm) e = true := by
  have hi : gm / 1024 < 32 := by omega
  have hj : (gm / 64) % 16 < 16 := Nat.mod_lt _ (by omega)
  have hk : (gm / 8) % 8 < 8 := Nat.mod_lt _ (by omega)
  have hr : gm % 8 < 8 := Nat.mod_lt _ (by omega)
  rcases dropBlock_all (gm / 1024) hi with ⟨dv, hdv⟩
  have h8 := checkDropVec16_unpack hdv ((gm / 64) % 16) hj
  have hw := checkDropVec8_unpack h8 ((gm / 8) % 8) hk
  have hu := checkDropWord8_unpack hw (gm % 8) hr
  have hid : 1024 * (gm / 1024) + 64 * ((gm / 64) % 16) + 8 * ((gm / 8) % 8) + gm % 8 = gm := by omega
  have hpow : pow12 (gm % 8) = 4096 ^ (gm % 8) := pow12_eq hr
  have hsz : covSize gm = pop6 (((((coverTree.get (gm / 1024)).get ((gm / 64) % 16)).get ((gm / 8) % 8)) / 4096 ^ (gm % 8)) % 4096 / 64) +
      pop6 (((((coverTree.get (gm / 1024)).get ((gm / 64) % 16)).get ((gm / 8) % 8)) / 4096 ^ (gm % 8)) % 4096 % 64) := by
    simp [covSize, covCode, hpow]
  dsimp only at hu
  rw [hid, ← hsz] at hu
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, hu.1⟩
  · exact ⟨_, hu.2.1⟩
  · exact ⟨_, hu.2.2.1⟩
  · exact ⟨_, hu.2.2.2.1⟩
  · exact ⟨_, hu.2.2.2.2⟩

theorem minimalByV_complete (v : Nat)
    (hv : v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) :
    ∀ gm, gm < 32768 → v ≤ covSize gm → ∃ h ∈ minMasks v, isSub15 h gm := by
  rcases hv with rfl | hv2
  · intro gm _ _
    exact ⟨0, by simp [minMasks, minMasks0], isSub15_zero gm⟩
  · intro gm
    induction gm using Nat.strong_induction_on with
    | h gm ih =>
      intro hgm hle
      rcases checkMinOne_step v gm hgm hv2 with ⟨e, he_ok⟩
      unfold checkMinOne at he_ok
      have hnot : ¬ (covSize gm < v) := by omega
      simp only [hnot, ↓reduceIte] at he_ok
      by_cases he15 : e < 15
      · simp only [he15, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he_ok
        have hbit : bitAt gm e = true := by simp [bitAt, he_ok.1]
        have hdrop := bitAt_sub_pow2 he15 hbit
        have hlt_32768 : gm - pow2 e < 32768 := by omega
        have hcov_eq := (covCode_valid (gm - pow2 e) hlt_32768).2
        have hle' : v ≤ covSize (gm - pow2 e) := by omega
        rcases ih (gm - pow2 e) hdrop.1 hlt_32768 hle' with ⟨h, hh_mem, hh_sub⟩
        exact ⟨h, hh_mem, isSub15_trans hh_sub hdrop.2⟩
      · simp only [he15, ↓reduceIte] at he_ok
        exact ⟨gm, List.mem_of_elem_eq_true he_ok, isSub15_refl gm⟩

end Erdos811.C7m10
