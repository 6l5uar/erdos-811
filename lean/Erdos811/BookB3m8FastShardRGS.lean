import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon

/-!
# RGS-Factored Precomputed Pure-Kernel Shard Verifier for `Book B_3` (`m = 8`)

Eliminates redundant `12`-permutation `canonV3Flat 2` evaluations and repeated
`colsOfRows` / `CodeTree` / `BitTrie` reconstruction across shard steps:
* `mono` (`ku = 1`): `679` distinct RGS packs (vs `131,328` pairs = `193.4×` reduction)
* `bi`   (`ku = 2`): `2,133` distinct RGS packs (vs `131,328` pairs = `61.6×` reduction)
* `rain` (`ku = 3`): `6,184` distinct RGS packs (vs `131,328` pairs = `21.2×` reduction)

Proves `checkShardStep_of_fastRGS` bridging directly to `shardLoopI` with zero custom axioms.
-/

namespace Erdos811.BookB3Ge8

open Erdos811

/-! ### 1. Split 6-Tuple RGS Packing & Base-8 Decoding -/

def rgsTupleKu (ku a0 a1 a2 a3 a4 a5 : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (r0, n1) := if a0 < ku then (a0, ku) else (ku, ku + 1)
  let (r1, n2) := if a1 < ku then (a1, n1) else if a1 == a0 then (r0, n1) else (n1, n1 + 1)
  let (r2, n3) := if a2 < ku then (a2, n2) else if a2 == a0 then (r0, n2) else if a2 == a1 then (r1, n2) else (n2, n2 + 1)
  let (r3, n4) := if a3 < ku then (a3, n3) else if a3 == a0 then (r0, n3) else if a3 == a1 then (r1, n3) else if a3 == a2 then (r2, n3) else (n3, n3 + 1)
  let (r4, n5) := if a4 < ku then (a4, n4) else if a4 == a0 then (r0, n4) else if a4 == a1 then (r1, n4) else if a4 == a2 then (r2, n4) else if a4 == a3 then (r3, n4) else (n4, n4 + 1)
  let r5 := if a5 < ku then a5 else if a5 == a0 then r0 else if a5 == a1 then r1 else if a5 == a2 then r2 else if a5 == a3 then r3 else if a5 == a4 then r4 else n5
  (r0, r1, r2, r3, r4, r5)

def rgsPack6Prefix (ku a0 a1 a2 : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (r0, n1) := if a0 < ku then (a0, ku) else (ku, ku + 1)
  let (r1, n2) := if a1 < ku then (a1, n1) else if a1 == a0 then (r0, n1) else (n1, n1 + 1)
  let (r2, n3) := if a2 < ku then (a2, n2) else if a2 == a0 then (r0, n2) else if a2 == a1 then (r1, n2) else (n2, n2 + 1)
  (r0, r1, r2, n3, (r0 * 8 + r1) * 8 + r2)

def rgsPack6Suffix (ku a0 a1 a2 r0 r1 r2 n3 pref b0 b1 b2 : ℕ) : ℕ :=
  let (r3, n4) := if b0 < ku then (b0, n3) else if b0 == a0 then (r0, n3) else if b0 == a1 then (r1, n3) else if b0 == a2 then (r2, n3) else (n3, n3 + 1)
  let (r4, n5) := if b1 < ku then (b1, n4) else if b1 == a0 then (r0, n4) else if b1 == a1 then (r1, n4) else if b1 == a2 then (r2, n4) else if b1 == b0 then (r3, n4) else (n4, n4 + 1)
  let r5 := if b2 < ku then b2 else if b2 == a0 then r0 else if b2 == a1 then r1 else if b2 == a2 then r2 else if b2 == b0 then r3 else if b2 == b1 then r4 else n5
  ((pref * 8 + r3) * 8 + r4) * 8 + r5

lemma rgsPack6Suffix_eq (ku a0 a1 a2 b0 b1 b2 : ℕ) :
    let (r0, r1, r2, n3, pref) := rgsPack6Prefix ku a0 a1 a2
    rgsPack6Suffix ku a0 a1 a2 r0 r1 r2 n3 pref b0 b1 b2 = flatRgsPackKu ku 8 a0 a1 a2 b0 b1 b2 := by
  unfold rgsPack6Prefix rgsPack6Suffix flatRgsPackKu
  rfl

def decode6Base8 (pk : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let r5 := pk % 8; let q4 := pk / 8
  let r4 := q4 % 8; let q3 := q4 / 8
  let r3 := q3 % 8; let q2 := q3 / 8
  let r2 := q2 % 8; let q1 := q2 / 8
  let r1 := q1 % 8; let r0 := q1 / 8
  (r0, r1, r2, r3, r4, r5)

private lemma decode6Base8_pack {r0 r1 r2 r3 r4 r5 : ℕ}
    (h1 : r1 < 8) (h2 : r2 < 8) (h3 : r3 < 8) (h4 : r4 < 8) (h5 : r5 < 8) :
    decode6Base8 (((((r0 * 8 + r1) * 8 + r2) * 8 + r3) * 8 + r4) * 8 + r5) =
      (r0, r1, r2, r3, r4, r5) := by
  unfold decode6Base8
  have e : ∀ a b : ℕ, b < 8 → (a * 8 + b) % 8 = b ∧ (a * 8 + b) / 8 = a := fun a b hb => by
    constructor <;> omega
  simp only [e _ _ h5, e _ _ h4, e _ _ h3, e _ _ h2, e _ _ h1]

/-! ### 2. Linear Step-by-Step RGS Invariance -/

private lemma iff_sym {a b c d : ℕ} (h : a = b ↔ c = d) : b = a ↔ d = c :=
  ⟨fun e => (h.mp e.symm).symm, fun e => (h.mpr e.symm).symm⟩

private lemma step0_spec (ku a0 : ℕ) :
    let p := if a0 < ku then (a0, ku) else (ku, ku + 1)
    p.1 < p.2 ∧ ku ≤ p.2 ∧ p.2 ≤ ku + 1 ∧ (p.1 < ku ↔ a0 < ku) ∧ (a0 < ku → p.1 = a0) := by
  dsimp only; split_ifs <;> omega

private lemma step1_spec (ku a0 a1 r0 n1 : ℕ) (h0 : r0 < n1) (hn : ku ≤ n1)
    (hk0 : r0 < ku ↔ a0 < ku) (hv0 : a0 < ku → r0 = a0) :
    let p := if a1 < ku then (a1, n1) else if a1 == a0 then (r0, n1) else (n1, n1 + 1)
    p.1 < p.2 ∧ n1 ≤ p.2 ∧ p.2 ≤ n1 + 1 ∧ (p.1 < ku ↔ a1 < ku) ∧ (a1 < ku → p.1 = a1) ∧ (p.1 = r0 ↔ a1 = a0) := by
  dsimp only
  by_cases h1 : a1 < ku
  · rw [if_pos h1]; dsimp only
    exact ⟨by omega, le_refl _, by omega, by omega, fun _ => rfl,
      ⟨fun he => by have := hv0 (hk0.mp (he ▸ h1)); omega, fun he => he.trans (hv0 (he ▸ h1)).symm⟩⟩
  · rw [if_neg h1]
    by_cases e10 : a1 = a0
    · simp only [e10, beq_self_eq_true, ↓reduceIte]
      exact ⟨h0, le_refl _, by omega, by omega, fun h => (h1 (e10 ▸ h)).elim, by simp⟩
    · simp only [beq_eq_false_iff_ne.mpr e10, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, by omega, by omega, by omega, fun h => (h1 h).elim, ⟨fun h => by omega, fun h => (e10 h).elim⟩⟩

private lemma step2_spec (ku a0 a1 a2 r0 r1 n2 : ℕ) (h0 : r0 < n2) (h1 : r1 < n2) (hn : ku ≤ n2)
    (hk0 : r0 < ku ↔ a0 < ku) (hv0 : a0 < ku → r0 = a0)
    (hk1 : r1 < ku ↔ a1 < ku) (hv1 : a1 < ku → r1 = a1)
    (e10 : r1 = r0 ↔ a1 = a0) :
    let p := if a2 < ku then (a2, n2) else if a2 == a0 then (r0, n2) else if a2 == a1 then (r1, n2) else (n2, n2 + 1)
    p.1 < p.2 ∧ n2 ≤ p.2 ∧ p.2 ≤ n2 + 1 ∧ (p.1 < ku ↔ a2 < ku) ∧ (a2 < ku → p.1 = a2) ∧
    (p.1 = r0 ↔ a2 = a0) ∧ (p.1 = r1 ↔ a2 = a1) := by
  dsimp only
  by_cases h2 : a2 < ku
  · rw [if_pos h2]; dsimp only
    exact ⟨by omega, le_refl _, by omega, by omega, fun _ => rfl,
      ⟨fun he => by have := hv0 (hk0.mp (he ▸ h2)); omega, fun he => he.trans (hv0 (he ▸ h2)).symm⟩,
      ⟨fun he => by have := hv1 (hk1.mp (he ▸ h2)); omega, fun he => he.trans (hv1 (he ▸ h2)).symm⟩⟩
  · rw [if_neg h2]
    by_cases f0 : a2 = a0
    · simp only [f0, beq_self_eq_true, ↓reduceIte]
      exact ⟨h0, le_refl _, by omega, by omega, fun h => (h2 (f0 ▸ h)).elim, by simp, iff_sym e10⟩
    · simp only [beq_eq_false_iff_ne.mpr f0, Bool.false_eq_true, ↓reduceIte]
      by_cases f1 : a2 = a1
      · simp only [f1, beq_self_eq_true, ↓reduceIte]
        exact ⟨h1, le_refl _, by omega, by omega, fun h => (h2 (f1 ▸ h)).elim,
               ⟨fun h => (f0 (f1.trans (e10.mp h))).elim, fun h => (f0 (f1 ▸ h)).elim⟩, by simp⟩
      · simp only [beq_eq_false_iff_ne.mpr f1, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, by omega, by omega, by omega, fun h => (h2 h).elim,
               ⟨fun h => by omega, fun h => (f0 h).elim⟩, ⟨fun h => by omega, fun h => (f1 h).elim⟩⟩

private lemma step3_spec (ku a0 a1 a2 a3 r0 r1 r2 n3 : ℕ)
    (h0 : r0 < n3) (h1 : r1 < n3) (h2 : r2 < n3) (hn : ku ≤ n3)
    (hk0 : r0 < ku ↔ a0 < ku) (hv0 : a0 < ku → r0 = a0)
    (hk1 : r1 < ku ↔ a1 < ku) (hv1 : a1 < ku → r1 = a1)
    (hk2 : r2 < ku ↔ a2 < ku) (hv2 : a2 < ku → r2 = a2)
    (e10 : r1 = r0 ↔ a1 = a0) (e20 : r2 = r0 ↔ a2 = a0) (e21 : r2 = r1 ↔ a2 = a1) :
    let p := if a3 < ku then (a3, n3) else if a3 == a0 then (r0, n3) else if a3 == a1 then (r1, n3) else if a3 == a2 then (r2, n3) else (n3, n3 + 1)
    p.1 < p.2 ∧ n3 ≤ p.2 ∧ p.2 ≤ n3 + 1 ∧ (p.1 < ku ↔ a3 < ku) ∧ (a3 < ku → p.1 = a3) ∧
    (p.1 = r0 ↔ a3 = a0) ∧ (p.1 = r1 ↔ a3 = a1) ∧ (p.1 = r2 ↔ a3 = a2) := by
  dsimp only
  by_cases h3 : a3 < ku
  · rw [if_pos h3]; dsimp only
    exact ⟨by omega, le_refl _, by omega, by omega, fun _ => rfl,
      ⟨fun he => by have := hv0 (hk0.mp (he ▸ h3)); omega, fun he => he.trans (hv0 (he ▸ h3)).symm⟩,
      ⟨fun he => by have := hv1 (hk1.mp (he ▸ h3)); omega, fun he => he.trans (hv1 (he ▸ h3)).symm⟩,
      ⟨fun he => by have := hv2 (hk2.mp (he ▸ h3)); omega, fun he => he.trans (hv2 (he ▸ h3)).symm⟩⟩
  · rw [if_neg h3]
    by_cases f0 : a3 = a0
    · simp only [f0, beq_self_eq_true, ↓reduceIte]
      exact ⟨h0, le_refl _, by omega, by omega, fun h => (h3 (f0 ▸ h)).elim, by simp, iff_sym e10, iff_sym e20⟩
    · simp only [beq_eq_false_iff_ne.mpr f0, Bool.false_eq_true, ↓reduceIte]
      by_cases f1 : a3 = a1
      · simp only [f1, beq_self_eq_true, ↓reduceIte]
        exact ⟨h1, le_refl _, by omega, by omega, fun h => (h3 (f1 ▸ h)).elim,
               ⟨fun h => (f0 (f1.trans (e10.mp h))).elim, fun h => (f0 (f1 ▸ h)).elim⟩, by simp, iff_sym e21⟩
      · simp only [beq_eq_false_iff_ne.mpr f1, Bool.false_eq_true, ↓reduceIte]
        by_cases f2 : a3 = a2
        · simp only [f2, beq_self_eq_true, ↓reduceIte]
          exact ⟨h2, le_refl _, by omega, by omega, fun h => (h3 (f2 ▸ h)).elim,
                 ⟨fun h => (f0 (f2.trans (e20.mp h))).elim, fun h => (f0 (f2 ▸ h)).elim⟩,
                 ⟨fun h => (f1 (f2.trans (e21.mp h))).elim, fun h => (f1 (f2 ▸ h)).elim⟩, by simp⟩
        · simp only [beq_eq_false_iff_ne.mpr f2, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by omega, by omega, by omega, by omega, fun h => (h3 h).elim,
                 ⟨fun h => by omega, fun h => (f0 h).elim⟩,
                 ⟨fun h => by omega, fun h => (f1 h).elim⟩,
                 ⟨fun h => by omega, fun h => (f2 h).elim⟩⟩

private lemma step4_spec (ku a0 a1 a2 a3 a4 r0 r1 r2 r3 n4 : ℕ)
    (h0 : r0 < n4) (h1 : r1 < n4) (h2 : r2 < n4) (h3 : r3 < n4) (hn : ku ≤ n4)
    (hk0 : r0 < ku ↔ a0 < ku) (hv0 : a0 < ku → r0 = a0)
    (hk1 : r1 < ku ↔ a1 < ku) (hv1 : a1 < ku → r1 = a1)
    (hk2 : r2 < ku ↔ a2 < ku) (hv2 : a2 < ku → r2 = a2)
    (hk3 : r3 < ku ↔ a3 < ku) (hv3 : a3 < ku → r3 = a3)
    (e10 : r1 = r0 ↔ a1 = a0) (e20 : r2 = r0 ↔ a2 = a0) (e21 : r2 = r1 ↔ a2 = a1)
    (e30 : r3 = r0 ↔ a3 = a0) (e31 : r3 = r1 ↔ a3 = a1) (e32 : r3 = r2 ↔ a3 = a2) :
    let p := if a4 < ku then (a4, n4) else if a4 == a0 then (r0, n4) else if a4 == a1 then (r1, n4) else if a4 == a2 then (r2, n4) else if a4 == a3 then (r3, n4) else (n4, n4 + 1)
    p.1 < p.2 ∧ n4 ≤ p.2 ∧ p.2 ≤ n4 + 1 ∧ (p.1 < ku ↔ a4 < ku) ∧ (a4 < ku → p.1 = a4) ∧
    (p.1 = r0 ↔ a4 = a0) ∧ (p.1 = r1 ↔ a4 = a1) ∧ (p.1 = r2 ↔ a4 = a2) ∧ (p.1 = r3 ↔ a4 = a3) := by
  dsimp only
  by_cases h4 : a4 < ku
  · rw [if_pos h4]; dsimp only
    exact ⟨by omega, le_refl _, by omega, by omega, fun _ => rfl,
      ⟨fun he => by have := hv0 (hk0.mp (he ▸ h4)); omega, fun he => he.trans (hv0 (he ▸ h4)).symm⟩,
      ⟨fun he => by have := hv1 (hk1.mp (he ▸ h4)); omega, fun he => he.trans (hv1 (he ▸ h4)).symm⟩,
      ⟨fun he => by have := hv2 (hk2.mp (he ▸ h4)); omega, fun he => he.trans (hv2 (he ▸ h4)).symm⟩,
      ⟨fun he => by have := hv3 (hk3.mp (he ▸ h4)); omega, fun he => he.trans (hv3 (he ▸ h4)).symm⟩⟩
  · rw [if_neg h4]
    by_cases f0 : a4 = a0
    · simp only [f0, beq_self_eq_true, ↓reduceIte]
      exact ⟨h0, le_refl _, by omega, by omega, fun h => (h4 (f0 ▸ h)).elim, by simp, iff_sym e10, iff_sym e20, iff_sym e30⟩
    · simp only [beq_eq_false_iff_ne.mpr f0, Bool.false_eq_true, ↓reduceIte]
      by_cases f1 : a4 = a1
      · simp only [f1, beq_self_eq_true, ↓reduceIte]
        exact ⟨h1, le_refl _, by omega, by omega, fun h => (h4 (f1 ▸ h)).elim,
               ⟨fun h => (f0 (f1.trans (e10.mp h))).elim, fun h => (f0 (f1 ▸ h)).elim⟩, by simp, iff_sym e21, iff_sym e31⟩
      · simp only [beq_eq_false_iff_ne.mpr f1, Bool.false_eq_true, ↓reduceIte]
        by_cases f2 : a4 = a2
        · simp only [f2, beq_self_eq_true, ↓reduceIte]
          exact ⟨h2, le_refl _, by omega, by omega, fun h => (h4 (f2 ▸ h)).elim,
                 ⟨fun h => (f0 (f2.trans (e20.mp h))).elim, fun h => (f0 (f2 ▸ h)).elim⟩,
                 ⟨fun h => (f1 (f2.trans (e21.mp h))).elim, fun h => (f1 (f2 ▸ h)).elim⟩, by simp, iff_sym e32⟩
        · simp only [beq_eq_false_iff_ne.mpr f2, Bool.false_eq_true, ↓reduceIte]
          by_cases f3 : a4 = a3
          · simp only [f3, beq_self_eq_true, ↓reduceIte]
            exact ⟨h3, le_refl _, by omega, by omega, fun h => (h4 (f3 ▸ h)).elim,
                   ⟨fun h => (f0 (f3.trans (e30.mp h))).elim, fun h => (f0 (f3 ▸ h)).elim⟩,
                   ⟨fun h => (f1 (f3.trans (e31.mp h))).elim, fun h => (f1 (f3 ▸ h)).elim⟩,
                   ⟨fun h => (f2 (f3.trans (e32.mp h))).elim, fun h => (f2 (f3 ▸ h)).elim⟩, by simp⟩
          · simp only [beq_eq_false_iff_ne.mpr f3, Bool.false_eq_true, ↓reduceIte]
            exact ⟨by omega, by omega, by omega, by omega, fun h => (h4 h).elim,
                   ⟨fun h => by omega, fun h => (f0 h).elim⟩,
                   ⟨fun h => by omega, fun h => (f1 h).elim⟩,
                   ⟨fun h => by omega, fun h => (f2 h).elim⟩,
                   ⟨fun h => by omega, fun h => (f3 h).elim⟩⟩

private lemma step5_spec (ku a0 a1 a2 a3 a4 a5 r0 r1 r2 r3 r4 n5 : ℕ)
    (h0 : r0 < n5) (h1 : r1 < n5) (h2 : r2 < n5) (h3 : r3 < n5) (h4 : r4 < n5) (hn : ku ≤ n5)
    (hk0 : r0 < ku ↔ a0 < ku) (hv0 : a0 < ku → r0 = a0)
    (hk1 : r1 < ku ↔ a1 < ku) (hv1 : a1 < ku → r1 = a1)
    (hk2 : r2 < ku ↔ a2 < ku) (hv2 : a2 < ku → r2 = a2)
    (hk3 : r3 < ku ↔ a3 < ku) (hv3 : a3 < ku → r3 = a3)
    (hk4 : r4 < ku ↔ a4 < ku) (hv4 : a4 < ku → r4 = a4)
    (e10 : r1 = r0 ↔ a1 = a0) (e20 : r2 = r0 ↔ a2 = a0) (e21 : r2 = r1 ↔ a2 = a1)
    (e30 : r3 = r0 ↔ a3 = a0) (e31 : r3 = r1 ↔ a3 = a1) (e32 : r3 = r2 ↔ a3 = a2)
    (e40 : r4 = r0 ↔ a4 = a0) (e41 : r4 = r1 ↔ a4 = a1) (e42 : r4 = r2 ↔ a4 = a2) (e43 : r4 = r3 ↔ a4 = a3) :
    let r5 := if a5 < ku then a5 else if a5 == a0 then r0 else if a5 == a1 then r1 else if a5 == a2 then r2 else if a5 == a3 then r3 else if a5 == a4 then r4 else n5
    r5 < n5 + 1 ∧ (r5 < ku ↔ a5 < ku) ∧ (a5 < ku → r5 = a5) ∧
    (r5 = r0 ↔ a5 = a0) ∧ (r5 = r1 ↔ a5 = a1) ∧ (r5 = r2 ↔ a5 = a2) ∧ (r5 = r3 ↔ a5 = a3) ∧ (r5 = r4 ↔ a5 = a4) := by
  dsimp only
  by_cases h5 : a5 < ku
  · rw [if_pos h5]
    exact ⟨by omega, by omega, fun _ => rfl,
      ⟨fun he => by have := hv0 (hk0.mp (he ▸ h5)); omega, fun he => he.trans (hv0 (he ▸ h5)).symm⟩,
      ⟨fun he => by have := hv1 (hk1.mp (he ▸ h5)); omega, fun he => he.trans (hv1 (he ▸ h5)).symm⟩,
      ⟨fun he => by have := hv2 (hk2.mp (he ▸ h5)); omega, fun he => he.trans (hv2 (he ▸ h5)).symm⟩,
      ⟨fun he => by have := hv3 (hk3.mp (he ▸ h5)); omega, fun he => he.trans (hv3 (he ▸ h5)).symm⟩,
      ⟨fun he => by have := hv4 (hk4.mp (he ▸ h5)); omega, fun he => he.trans (hv4 (he ▸ h5)).symm⟩⟩
  · rw [if_neg h5]
    by_cases f0 : a5 = a0
    · simp only [f0, beq_self_eq_true, ↓reduceIte]
      exact ⟨by omega, by omega, fun h => (h5 (f0 ▸ h)).elim, by simp, iff_sym e10, iff_sym e20, iff_sym e30, iff_sym e40⟩
    · simp only [beq_eq_false_iff_ne.mpr f0, Bool.false_eq_true, ↓reduceIte]
      by_cases f1 : a5 = a1
      · simp only [f1, beq_self_eq_true, ↓reduceIte]
        exact ⟨by omega, by omega, fun h => (h5 (f1 ▸ h)).elim,
               ⟨fun h => (f0 (f1.trans (e10.mp h))).elim, fun h => (f0 (f1 ▸ h)).elim⟩, by simp, iff_sym e21, iff_sym e31, iff_sym e41⟩
      · simp only [beq_eq_false_iff_ne.mpr f1, Bool.false_eq_true, ↓reduceIte]
        by_cases f2 : a5 = a2
        · simp only [f2, beq_self_eq_true, ↓reduceIte]
          exact ⟨by omega, by omega, fun h => (h5 (f2 ▸ h)).elim,
                 ⟨fun h => (f0 (f2.trans (e20.mp h))).elim, fun h => (f0 (f2 ▸ h)).elim⟩,
                 ⟨fun h => (f1 (f2.trans (e21.mp h))).elim, fun h => (f1 (f2 ▸ h)).elim⟩, by simp, iff_sym e32, iff_sym e42⟩
        · simp only [beq_eq_false_iff_ne.mpr f2, Bool.false_eq_true, ↓reduceIte]
          by_cases f3 : a5 = a3
          · simp only [f3, beq_self_eq_true, ↓reduceIte]
            exact ⟨by omega, by omega, fun h => (h5 (f3 ▸ h)).elim,
                   ⟨fun h => (f0 (f3.trans (e30.mp h))).elim, fun h => (f0 (f3 ▸ h)).elim⟩,
                   ⟨fun h => (f1 (f3.trans (e31.mp h))).elim, fun h => (f1 (f3 ▸ h)).elim⟩,
                   ⟨fun h => (f2 (f3.trans (e32.mp h))).elim, fun h => (f2 (f3 ▸ h)).elim⟩, by simp, iff_sym e43⟩
          · simp only [beq_eq_false_iff_ne.mpr f3, Bool.false_eq_true, ↓reduceIte]
            by_cases f4 : a5 = a4
            · simp only [f4, beq_self_eq_true, ↓reduceIte]
              exact ⟨by omega, by omega, fun h => (h5 (f4 ▸ h)).elim,
                     ⟨fun h => (f0 (f4.trans (e40.mp h))).elim, fun h => (f0 (f4 ▸ h)).elim⟩,
                     ⟨fun h => (f1 (f4.trans (e41.mp h))).elim, fun h => (f1 (f4 ▸ h)).elim⟩,
                     ⟨fun h => (f2 (f4.trans (e42.mp h))).elim, fun h => (f2 (f4 ▸ h)).elim⟩,
                     ⟨fun h => (f3 (f4.trans (e43.mp h))).elim, fun h => (f3 (f4 ▸ h)).elim⟩, by simp⟩
            · simp only [beq_eq_false_iff_ne.mpr f4, Bool.false_eq_true, ↓reduceIte]
              exact ⟨by omega, by omega, fun h => (h5 h).elim,
                     ⟨fun h => by omega, fun h => (f0 h).elim⟩,
                     ⟨fun h => by omega, fun h => (f1 h).elim⟩,
                     ⟨fun h => by omega, fun h => (f2 h).elim⟩,
                     ⟨fun h => by omega, fun h => (f3 h).elim⟩,
                     ⟨fun h => by omega, fun h => (f4 h).elim⟩⟩

private lemma rgsTupleKu_all (ku a0 a1 a2 a3 a4 a5 : ℕ) :
    let (r0, r1, r2, r3, r4, r5) := rgsTupleKu ku a0 a1 a2 a3 a4 a5
    r0 < ku + 1 ∧ r1 < ku + 2 ∧ r2 < ku + 3 ∧ r3 < ku + 4 ∧ r4 < ku + 5 ∧ r5 < ku + 6 ∧
    (r5 = ku + 5 → ku ≤ a0 ∧ ku ≤ a1 ∧ ku ≤ a2 ∧ ku ≤ a3 ∧ ku ≤ a4 ∧ ku ≤ a5 ∧
      a1 ≠ a0 ∧ a2 ≠ a0 ∧ a2 ≠ a1 ∧ a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2 ∧
      a4 ≠ a0 ∧ a4 ≠ a1 ∧ a4 ≠ a2 ∧ a4 ≠ a3 ∧
      a5 ≠ a0 ∧ a5 ≠ a1 ∧ a5 ≠ a2 ∧ a5 ≠ a3 ∧ a5 ≠ a4) ∧
    (r0 < ku ↔ a0 < ku) ∧ (a0 < ku → r0 = a0) ∧
    (r1 < ku ↔ a1 < ku) ∧ (a1 < ku → r1 = a1) ∧
    (r2 < ku ↔ a2 < ku) ∧ (a2 < ku → r2 = a2) ∧
    (r3 < ku ↔ a3 < ku) ∧ (a3 < ku → r3 = a3) ∧
    (r4 < ku ↔ a4 < ku) ∧ (a4 < ku → r4 = a4) ∧
    (r5 < ku ↔ a5 < ku) ∧ (a5 < ku → r5 = a5) ∧
    (r1 = r0 ↔ a1 = a0) ∧
    (r2 = r0 ↔ a2 = a0) ∧ (r2 = r1 ↔ a2 = a1) ∧
    (r3 = r0 ↔ a3 = a0) ∧ (r3 = r1 ↔ a3 = a1) ∧ (r3 = r2 ↔ a3 = a2) ∧
    (r4 = r0 ↔ a4 = a0) ∧ (r4 = r1 ↔ a4 = a1) ∧ (r4 = r2 ↔ a4 = a2) ∧ (r4 = r3 ↔ a4 = a3) ∧
    (r5 = r0 ↔ a5 = a0) ∧ (r5 = r1 ↔ a5 = a1) ∧ (r5 = r2 ↔ a5 = a2) ∧ (r5 = r3 ↔ a5 = a3) ∧ (r5 = r4 ↔ a5 = a4) := by
  unfold rgsTupleKu
  have s0 := step0_spec ku a0
  rcases hp0 : (if a0 < ku then (a0, ku) else (ku, ku + 1)) with ⟨r0, n1⟩
  rw [hp0] at s0; dsimp only at s0 ⊢
  have s1 := step1_spec ku a0 a1 r0 n1 s0.1 s0.2.1 s0.2.2.2.1 s0.2.2.2.2
  rcases hp1 : (if a1 < ku then (a1, n1) else if a1 == a0 then (r0, n1) else (n1, n1 + 1)) with ⟨r1, n2⟩
  rw [hp1] at s1; dsimp only at s1 ⊢
  have s2 := step2_spec ku a0 a1 a2 r0 r1 n2 (by omega) s1.1 (by omega)
    s0.2.2.2.1 s0.2.2.2.2 s1.2.2.2.1 s1.2.2.2.2.1 s1.2.2.2.2.2
  rcases hp2 : (if a2 < ku then (a2, n2) else if a2 == a0 then (r0, n2) else if a2 == a1 then (r1, n2) else (n2, n2 + 1)) with ⟨r2, n3⟩
  rw [hp2] at s2; dsimp only at s2 ⊢
  have s3 := step3_spec ku a0 a1 a2 a3 r0 r1 r2 n3 (by omega) (by omega) s2.1 (by omega)
    s0.2.2.2.1 s0.2.2.2.2 s1.2.2.2.1 s1.2.2.2.2.1 s2.2.2.2.1 s2.2.2.2.2.1
    s1.2.2.2.2.2 s2.2.2.2.2.2.1 s2.2.2.2.2.2.2
  rcases hp3 : (if a3 < ku then (a3, n3) else if a3 == a0 then (r0, n3) else if a3 == a1 then (r1, n3) else if a3 == a2 then (r2, n3) else (n3, n3 + 1)) with ⟨r3, n4⟩
  rw [hp3] at s3; dsimp only at s3 ⊢
  have s4 := step4_spec ku a0 a1 a2 a3 a4 r0 r1 r2 r3 n4 (by omega) (by omega) (by omega) s3.1 (by omega)
    s0.2.2.2.1 s0.2.2.2.2 s1.2.2.2.1 s1.2.2.2.2.1 s2.2.2.2.1 s2.2.2.2.2.1 s3.2.2.2.1 s3.2.2.2.2.1
    s1.2.2.2.2.2 s2.2.2.2.2.2.1 s2.2.2.2.2.2.2 s3.2.2.2.2.2.1 s3.2.2.2.2.2.2.1 s3.2.2.2.2.2.2.2
  rcases hp4 : (if a4 < ku then (a4, n4) else if a4 == a0 then (r0, n4) else if a4 == a1 then (r1, n4) else if a4 == a2 then (r2, n4) else if a4 == a3 then (r3, n4) else (n4, n4 + 1)) with ⟨r4, n5⟩
  rw [hp4] at s4; dsimp only at s4 ⊢
  have s5 := step5_spec ku a0 a1 a2 a3 a4 a5 r0 r1 r2 r3 r4 n5 (by omega) (by omega) (by omega) (by omega) s4.1 (by omega)
    s0.2.2.2.1 s0.2.2.2.2 s1.2.2.2.1 s1.2.2.2.2.1 s2.2.2.2.1 s2.2.2.2.2.1 s3.2.2.2.1 s3.2.2.2.2.1 s4.2.2.2.1 s4.2.2.2.2.1
    s1.2.2.2.2.2 s2.2.2.2.2.2.1 s2.2.2.2.2.2.2 s3.2.2.2.2.2.1 s3.2.2.2.2.2.2.1 s3.2.2.2.2.2.2.2
    s4.2.2.2.2.2.1 s4.2.2.2.2.2.2.1 s4.2.2.2.2.2.2.2.1 s4.2.2.2.2.2.2.2.2
  generalize hr5 : (if a5 < ku then a5 else if a5 == a0 then r0 else if a5 == a1 then r1 else if a5 == a2 then r2 else if a5 == a3 then r3 else if a5 == a4 then r4 else n5) = r5 at s5 ⊢
  dsimp only at s5 ⊢
  have hr5_eq : r5 = ku + 5 → ku ≤ a0 ∧ ku ≤ a1 ∧ ku ≤ a2 ∧ ku ≤ a3 ∧ ku ≤ a4 ∧ ku ≤ a5 ∧
      a1 ≠ a0 ∧ a2 ≠ a0 ∧ a2 ≠ a1 ∧ a3 ≠ a0 ∧ a3 ≠ a1 ∧ a3 ≠ a2 ∧
      a4 ≠ a0 ∧ a4 ≠ a1 ∧ a4 ≠ a2 ∧ a4 ≠ a3 ∧
      a5 ≠ a0 ∧ a5 ≠ a1 ∧ a5 ≠ a2 ∧ a5 ≠ a3 ∧ a5 ≠ a4 := fun h5eq => by
    have hn1 : n1 = ku + 1 := by omega
    have hn2 : n2 = ku + 2 := by omega
    have hn3 : n3 = ku + 3 := by omega
    have hn4 : n4 = ku + 4 := by omega
    have hn5 : n5 = ku + 5 := by omega
    have hk0 : ¬ a0 < ku := fun h => by rw [if_pos h] at hp0; have := (Prod.mk.inj hp0).2; omega
    have hk1 : ¬ a1 < ku := fun h => by rw [if_pos h] at hp1; have := (Prod.mk.inj hp1).2; omega
    have hk2 : ¬ a2 < ku := fun h => by rw [if_pos h] at hp2; have := (Prod.mk.inj hp2).2; omega
    have hk3 : ¬ a3 < ku := fun h => by rw [if_pos h] at hp3; have := (Prod.mk.inj hp3).2; omega
    have hk4 : ¬ a4 < ku := fun h => by rw [if_pos h] at hp4; have := (Prod.mk.inj hp4).2; omega
    have hk5 : ¬ a5 < ku := fun h => by rw [if_pos h] at hr5; omega
    have hneq_r : ∀ {x y rx ry : ℕ}, rx ≠ ry → (rx = ry ↔ x = y) → x ≠ y := fun hr hiff he => hr (hiff.mpr he)
    have hr0_v : r0 = ku := by rw [if_neg hk0] at hp0; exact (Prod.mk.inj hp0).1.symm
    have hr1_v : r1 = ku + 1 := by
      rw [if_neg hk1] at hp1; split_ifs at hp1 <;> (have := (Prod.mk.inj hp1).1; have := (Prod.mk.inj hp1).2; omega)
    have hr2_v : r2 = ku + 2 := by
      rw [if_neg hk2] at hp2; split_ifs at hp2 <;> (have := (Prod.mk.inj hp2).1; have := (Prod.mk.inj hp2).2; omega)
    have hr3_v : r3 = ku + 3 := by
      rw [if_neg hk3] at hp3; split_ifs at hp3 <;> (have := (Prod.mk.inj hp3).1; have := (Prod.mk.inj hp3).2; omega)
    have hr4_v : r4 = ku + 4 := by
      rw [if_neg hk4] at hp4; split_ifs at hp4 <;> (have := (Prod.mk.inj hp4).1; have := (Prod.mk.inj hp4).2; omega)
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      hneq_r (by omega) s1.2.2.2.2.2,
      hneq_r (by omega) s2.2.2.2.2.2.1, hneq_r (by omega) s2.2.2.2.2.2.2,
      hneq_r (by omega) s3.2.2.2.2.2.1, hneq_r (by omega) s3.2.2.2.2.2.2.1, hneq_r (by omega) s3.2.2.2.2.2.2.2,
      hneq_r (by omega) s4.2.2.2.2.2.1, hneq_r (by omega) s4.2.2.2.2.2.2.1, hneq_r (by omega) s4.2.2.2.2.2.2.2.1, hneq_r (by omega) s4.2.2.2.2.2.2.2.2,
      hneq_r (by omega) s5.2.2.2.1, hneq_r (by omega) s5.2.2.2.2.1, hneq_r (by omega) s5.2.2.2.2.2.1, hneq_r (by omega) s5.2.2.2.2.2.2.1, hneq_r (by omega) s5.2.2.2.2.2.2.2⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hr5_eq,
    s0.2.2.2.1, s0.2.2.2.2, s1.2.2.2.1, s1.2.2.2.2.1, s2.2.2.2.1, s2.2.2.2.2.1,
    s3.2.2.2.1, s3.2.2.2.2.1, s4.2.2.2.1, s4.2.2.2.2.1, s5.2.1, s5.2.2.1,
    s1.2.2.2.2.2, s2.2.2.2.2.2.1, s2.2.2.2.2.2.2,
    s3.2.2.2.2.2.1, s3.2.2.2.2.2.2.1, s3.2.2.2.2.2.2.2,
    s4.2.2.2.2.2.1, s4.2.2.2.2.2.2.1, s4.2.2.2.2.2.2.2.1, s4.2.2.2.2.2.2.2.2,
    s5.2.2.2.1, s5.2.2.2.2.1, s5.2.2.2.2.2.1, s5.2.2.2.2.2.2.1, s5.2.2.2.2.2.2.2⟩

lemma decode6Base8_flatRgsPackKu {ku : ℕ} (hku : ku ≤ 3) {a0 a1 a2 a3 a4 a5 : ℕ}
    (ha0 : a0 < 8) (ha1 : a1 < 8) (ha2 : a2 < 8) (ha3 : a3 < 8) (ha4 : a4 < 8) (ha5 : a5 < 8) :
    decode6Base8 (flatRgsPackKu ku 8 a0 a1 a2 a3 a4 a5) = rgsTupleKu ku a0 a1 a2 a3 a4 a5 := by
  have hall := rgsTupleKu_all ku a0 a1 a2 a3 a4 a5
  have heq : flatRgsPackKu ku 8 a0 a1 a2 a3 a4 a5 =
      let (r0, r1, r2, r3, r4, r5) := rgsTupleKu ku a0 a1 a2 a3 a4 a5
      ((((r0 * 8 + r1) * 8 + r2) * 8 + r3) * 8 + r4) * 8 + r5 := by
    unfold flatRgsPackKu rgsTupleKu; rfl
  rw [heq]
  rcases hrt : rgsTupleKu ku a0 a1 a2 a3 a4 a5 with ⟨r0, r1, r2, r3, r4, r5⟩
  rw [hrt] at hall
  dsimp only at hall
  have hr5_lt8 : r5 < 8 := by
    by_cases hk : ku ≤ 2
    · omega
    · have hk3 : ku = 3 := by omega
      by_cases h58 : r5 = ku + 5
      · have hd := hall.2.2.2.2.2.2.1 h58
        rcases hd with ⟨g0, g1, g2, g3, g4, g5, n10, n20, n21, n30, n31, n32, n40, n41, n42, n43, n50, n51, n52, n53, n54⟩
        let S : Finset ℕ := {a0, a1, a2, a3, a4, a5}
        have hsub : S ⊆ Finset.Ico 3 8 := fun x hx => by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_Ico]
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hcard6 : S.card = 6 := by
          dsimp only [S]
          rw [Finset.card_insert_of_notMem (by simp [Ne.symm n10, Ne.symm n20, Ne.symm n30, Ne.symm n40, Ne.symm n50]),
              Finset.card_insert_of_notMem (by simp [Ne.symm n21, Ne.symm n31, Ne.symm n41, Ne.symm n51]),
              Finset.card_insert_of_notMem (by simp [Ne.symm n32, Ne.symm n42, Ne.symm n52]),
              Finset.card_insert_of_notMem (by simp [Ne.symm n43, Ne.symm n53]),
              Finset.card_insert_of_notMem (by simp [Ne.symm n54]),
              Finset.card_singleton]
        have hle5 : S.card ≤ 5 := le_trans (Finset.card_le_card hsub) (by decide)
        omega
      · omega
  exact decode6Base8_pack (by omega) (by omega) (by omega) (by omega) hr5_lt8

private lemma flatRgsPackKu_congr_rel (ku base : ℕ)
    (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : ℕ)
    (h0k : y0 < ku ↔ x0 < ku) (h0v : x0 < ku → y0 = x0)
    (h1k : y1 < ku ↔ x1 < ku) (h1v : x1 < ku → y1 = x1)
    (h2k : y2 < ku ↔ x2 < ku) (h2v : x2 < ku → y2 = x2)
    (h3k : y3 < ku ↔ x3 < ku) (h3v : x3 < ku → y3 = x3)
    (h4k : y4 < ku ↔ x4 < ku) (h4v : x4 < ku → y4 = x4)
    (h5k : y5 < ku ↔ x5 < ku) (h5v : x5 < ku → y5 = x5)
    (e10 : y1 = y0 ↔ x1 = x0)
    (e20 : y2 = y0 ↔ x2 = x0) (e21 : y2 = y1 ↔ x2 = x1)
    (e30 : y3 = y0 ↔ x3 = x0) (e31 : y3 = y1 ↔ x3 = x1) (e32 : y3 = y2 ↔ x3 = x2)
    (e40 : y4 = y0 ↔ x4 = x0) (e41 : y4 = y1 ↔ x4 = x1) (e42 : y4 = y2 ↔ x4 = x2) (e43 : y4 = y3 ↔ x4 = x3)
    (e50 : y5 = y0 ↔ x5 = x0) (e51 : y5 = y1 ↔ x5 = x1) (e52 : y5 = y2 ↔ x5 = x2) (e53 : y5 = y3 ↔ x5 = x3) (e54 : y5 = y4 ↔ x5 = x4) :
    flatRgsPackKu ku base y0 y1 y2 y3 y4 y5 = flatRgsPackKu ku base x0 x1 x2 x3 x4 x5 := by
  have if_lt_eq : ∀ {α : Type} {a b : ℕ} {t1 t2 f1 f2 : α},
      (a < ku ↔ b < ku) → (b < ku → t1 = t2) → (¬ b < ku → f1 = f2) →
      (if a < ku then t1 else f1) = (if b < ku then t2 else f2) := fun {_ a b _ _ _ _} h ht hf => by
    by_cases hb : b < ku
    · rw [if_pos (h.mpr hb), if_pos hb, ht hb]
    · rw [if_neg (mt h.mp hb), if_neg hb, hf hb]
  have if_beq_eq : ∀ {α : Type} {a b c d : ℕ} {t f : α},
      (a = b ↔ c = d) →
      (if a == b then t else f) = (if c == d then t else f) := fun {_ a b c d _ _} h => by
    have : (a == b) = (c == d) := by
      cases h1 : a == b <;> cases h2 : c == d
      · rfl
      · exact absurd (h.mpr (beq_iff_eq.mp h2)) (beq_eq_false_iff_ne.mp h1)
      · exact absurd (h.mp (beq_iff_eq.mp h1)) (beq_eq_false_iff_ne.mp h2)
      · rfl
    rw [this]
  unfold flatRgsPackKu
  have s0 : (if y0 < ku then (y0, ku) else (ku, ku + 1)) = (if x0 < ku then (x0, ku) else (ku, ku + 1)) :=
    if_lt_eq h0k (fun hx => by rw [h0v hx]) (fun _ => rfl)
  rw [s0]
  rcases hp0 : (if x0 < ku then (x0, ku) else (ku, ku + 1)) with ⟨r0, n1⟩
  dsimp only
  have s1 : (if y1 < ku then (y1, n1) else if y1 == y0 then (r0, n1) else (n1, n1 + 1)) =
            (if x1 < ku then (x1, n1) else if x1 == x0 then (r0, n1) else (n1, n1 + 1)) :=
    if_lt_eq h1k (fun hx => by rw [h1v hx]) (fun _ => if_beq_eq e10)
  rw [s1]
  rcases hp1 : (if x1 < ku then (x1, n1) else if x1 == x0 then (r0, n1) else (n1, n1 + 1)) with ⟨r1, n2⟩
  dsimp only
  have s2 : (if y2 < ku then (y2, n2) else if y2 == y0 then (r0, n2) else if y2 == y1 then (r1, n2) else (n2, n2 + 1)) =
            (if x2 < ku then (x2, n2) else if x2 == x0 then (r0, n2) else if x2 == x1 then (r1, n2) else (n2, n2 + 1)) :=
    if_lt_eq h2k (fun hx => by rw [h2v hx]) (fun _ => by rw [if_beq_eq e20, if_beq_eq e21])
  rw [s2]
  rcases hp2 : (if x2 < ku then (x2, n2) else if x2 == x0 then (r0, n2) else if x2 == x1 then (r1, n2) else (n2, n2 + 1)) with ⟨r2, n3⟩
  dsimp only
  have s3 : (if y3 < ku then (y3, n3) else if y3 == y0 then (r0, n3) else if y3 == y1 then (r1, n3) else if y3 == y2 then (r2, n3) else (n3, n3 + 1)) =
            (if x3 < ku then (x3, n3) else if x3 == x0 then (r0, n3) else if x3 == x1 then (r1, n3) else if x3 == x2 then (r2, n3) else (n3, n3 + 1)) :=
    if_lt_eq h3k (fun hx => by rw [h3v hx]) (fun _ => by rw [if_beq_eq e30, if_beq_eq e31, if_beq_eq e32])
  rw [s3]
  rcases hp3 : (if x3 < ku then (x3, n3) else if x3 == x0 then (r0, n3) else if x3 == x1 then (r1, n3) else if x3 == x2 then (r2, n3) else (n3, n3 + 1)) with ⟨r3, n4⟩
  dsimp only
  have s4 : (if y4 < ku then (y4, n4) else if y4 == y0 then (r0, n4) else if y4 == y1 then (r1, n4) else if y4 == y2 then (r2, n4) else if y4 == y3 then (r3, n4) else (n4, n4 + 1)) =
            (if x4 < ku then (x4, n4) else if x4 == x0 then (r0, n4) else if x4 == x1 then (r1, n4) else if x4 == x2 then (r2, n4) else if x4 == x3 then (r3, n4) else (n4, n4 + 1)) :=
    if_lt_eq h4k (fun hx => by rw [h4v hx]) (fun _ => by rw [if_beq_eq e40, if_beq_eq e41, if_beq_eq e42, if_beq_eq e43])
  rw [s4]
  rcases hp4 : (if x4 < ku then (x4, n4) else if x4 == x0 then (r0, n4) else if x4 == x1 then (r1, n4) else if x4 == x2 then (r2, n4) else if x4 == x3 then (r3, n4) else (n4, n4 + 1)) with ⟨r4, n5⟩
  dsimp only
  have s5 : (if y5 < ku then y5 else if y5 == y0 then r0 else if y5 == y1 then r1 else if y5 == y2 then r2 else if y5 == y3 then r3 else if y5 == y4 then r4 else n5) =
            (if x5 < ku then x5 else if x5 == x0 then r0 else if x5 == x1 then r1 else if x5 == x2 then r2 else if x5 == x3 then r3 else if x5 == x4 then r4 else n5) :=
    if_lt_eq h5k (fun hx => h5v hx) (fun _ => by rw [if_beq_eq e50, if_beq_eq e51, if_beq_eq e52, if_beq_eq e53, if_beq_eq e54])
  rw [s5]

/-- Invariance of `canonV3FlatN` under replacing `(a0..b2)` by its `rgsTupleKu (b.val + 1)` representative. -/
lemma canonV3FlatN_rgs_invar (b : Fin 3) (a0 a1 a2 b0 b1 b2 : ℕ) :
    let (r0, r1, r2, r3, r4, r5) := rgsTupleKu (b.val + 1) a0 a1 a2 b0 b1 b2
    canonV3FlatN b 8 r0 r1 r2 r3 r4 r5 = canonV3FlatN b 8 a0 a1 a2 b0 b1 b2 := by
  dsimp only
  have hp := rgsTupleKu_all (b.val + 1) a0 a1 a2 b0 b1 b2
  rcases hr : rgsTupleKu (b.val + 1) a0 a1 a2 b0 b1 b2 with ⟨r0, r1, r2, r3, r4, r5⟩
  rw [hr] at hp
  rcases hp with ⟨_, _, _, _, _, _, _, h0k, h0v, h1k, h1v, h2k, h2v, h3k, h3v, h4k, h4v, h5k, h5v,
    e10, e20, e21, e30, e31, e32, e40, e41, e42, e43, e50, e51, e52, e53, e54⟩
  have hsym : ∀ {p q s t : ℕ}, (p = q ↔ s = t) → (q = p ↔ t = s) := fun h =>
    ⟨fun he => (h.mp he.symm).symm, fun he => (h.mpr he.symm).symm⟩
  have h10' := hsym e10; have h20' := hsym e20; have h21' := hsym e21
  have h30' := hsym e30; have h31' := hsym e31; have h32' := hsym e32
  have h40' := hsym e40; have h41' := hsym e41; have h42' := hsym e42; have h43' := hsym e43
  have h50' := hsym e50; have h51' := hsym e51; have h52' := hsym e52; have h53' := hsym e53; have h54' := hsym e54
  fin_cases b
  · dsimp only at h0k h0v h1k h1v h2k h2v h3k h3v h4k h4v h5k h5v
    unfold canonV3FlatN
    simp only [
      flatRgsPackKu_congr_rel 1 8 a0 a1 a2 b0 b1 b2 r0 r1 r2 r3 r4 r5 h0k h0v h1k h1v h2k h2v h3k h3v h4k h4v h5k h5v e10 e20 e21 e30 e31 e32 e40 e41 e42 e43 e50 e51 e52 e53 e54,
      flatRgsPackKu_congr_rel 1 8 a0 a2 a1 b0 b2 b1 r0 r2 r1 r3 r5 r4 h0k h0v h2k h2v h1k h1v h3k h3v h5k h5v h4k h4v e20 e10 h21' e30 e32 e31 e50 e52 e51 e53 e40 e42 e41 e43 h54',
      flatRgsPackKu_congr_rel 1 8 a1 a0 a2 b1 b0 b2 r1 r0 r2 r4 r3 r5 h1k h1v h0k h0v h2k h2v h4k h4v h3k h3v h5k h5v h10' e21 e20 e41 e40 e42 e31 e30 e32 h43' e51 e50 e52 e54 e53,
      flatRgsPackKu_congr_rel 1 8 a2 a0 a1 b2 b0 b1 r2 r0 r1 r5 r3 r4 h2k h2v h0k h0v h1k h1v h5k h5v h3k h3v h4k h4v h20' h21' e10 e52 e50 e51 e32 e30 e31 h53' e42 e40 e41 h54' e43,
      flatRgsPackKu_congr_rel 1 8 a1 a2 a0 b1 b2 b0 r1 r2 r0 r4 r5 r3 h1k h1v h2k h2v h0k h0v h4k h4v h5k h5v h3k h3v e21 h10' h20' e41 e42 e40 e51 e52 e50 e54 e31 e32 e30 h43' h53',
      flatRgsPackKu_congr_rel 1 8 a2 a1 a0 b2 b1 b0 r2 r1 r0 r5 r4 r3 h2k h2v h1k h1v h0k h0v h5k h5v h4k h4v h3k h3v h21' h20' h10' e52 e51 e50 e42 e41 e40 h54' e32 e31 e30 h53' h43',
      flatRgsPackKu_congr_rel 1 8 b0 b1 b2 a0 a1 a2 r3 r4 r5 r0 r1 r2 h3k h3v h4k h4v h5k h5v h0k h0v h1k h1v h2k h2v e43 e53 e54 h30' h40' h50' h31' h41' h51' e10 h32' h42' h52' e20 e21,
      flatRgsPackKu_congr_rel 1 8 b0 b2 b1 a0 a2 a1 r3 r5 r4 r0 r2 r1 h3k h3v h5k h5v h4k h4v h0k h0v h2k h2v h1k h1v e53 e43 h54' h30' h50' h40' h32' h52' h42' e20 h31' h51' h41' e10 h21',
      flatRgsPackKu_congr_rel 1 8 b1 b0 b2 a1 a0 a2 r4 r3 r5 r1 r0 r2 h4k h4v h3k h3v h5k h5v h1k h1v h0k h0v h2k h2v h43' e54 e53 h41' h31' h51' h40' h30' h50' h10' h42' h32' h52' e21 e20,
      flatRgsPackKu_congr_rel 1 8 b2 b0 b1 a2 a0 a1 r5 r3 r4 r2 r0 r1 h5k h5v h3k h3v h4k h4v h2k h2v h0k h0v h1k h1v h53' h54' e43 h52' h32' h42' h50' h30' h40' h20' h51' h31' h41' h21' e10,
      flatRgsPackKu_congr_rel 1 8 b1 b2 b0 a1 a2 a0 r4 r5 r3 r1 r2 r0 h4k h4v h5k h5v h3k h3v h1k h1v h2k h2v h0k h0v e54 h43' h53' h41' h51' h31' h42' h52' h32' e21 h40' h50' h30' h10' h20',
      flatRgsPackKu_congr_rel 1 8 b2 b1 b0 a2 a1 a0 r5 r4 r3 r2 r1 r0 h5k h5v h4k h4v h3k h3v h2k h2v h1k h1v h0k h0v h54' h53' h43' h52' h42' h32' h51' h41' h31' h21' h50' h40' h30' h20' h10']
  · dsimp only at h0k h0v h1k h1v h2k h2v h3k h3v h4k h4v h5k h5v
    unfold canonV3FlatN
    simp only [
      flatRgsPackKu_congr_rel 2 8 a0 a1 a2 b0 b1 b2 r0 r1 r2 r3 r4 r5 h0k h0v h1k h1v h2k h2v h3k h3v h4k h4v h5k h5v e10 e20 e21 e30 e31 e32 e40 e41 e42 e43 e50 e51 e52 e53 e54,
      flatRgsPackKu_congr_rel 2 8 a1 a0 a2 b1 b0 b2 r1 r0 r2 r4 r3 r5 h1k h1v h0k h0v h2k h2v h4k h4v h3k h3v h5k h5v h10' e21 e20 e41 e40 e42 e31 e30 e32 h43' e51 e50 e52 e54 e53,
      flatRgsPackKu_congr_rel 2 8 b0 b1 b2 a0 a1 a2 r3 r4 r5 r0 r1 r2 h3k h3v h4k h4v h5k h5v h0k h0v h1k h1v h2k h2v e43 e53 e54 h30' h40' h50' h31' h41' h51' e10 h32' h42' h52' e20 e21,
      flatRgsPackKu_congr_rel 2 8 b1 b0 b2 a1 a0 a2 r4 r3 r5 r1 r0 r2 h4k h4v h3k h3v h5k h5v h1k h1v h0k h0v h2k h2v h43' e54 e53 h41' h31' h51' h40' h30' h50' h10' h42' h32' h52' e21 e20]
  · dsimp only at h0k h0v h1k h1v h2k h2v h3k h3v h4k h4v h5k h5v
    unfold canonV3FlatN
    dsimp only
    have hpack_mp : ∀ (c0 c1 c2 : ℕ),
        c0 < 3 → c1 < 3 → c2 < 3 → c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
        ∀ (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : ℕ),
          (y0 < 3 ↔ x0 < 3) → (x0 < 3 → y0 = x0) →
          (y1 < 3 ↔ x1 < 3) → (x1 < 3 → y1 = x1) →
          (y2 < 3 ↔ x2 < 3) → (x2 < 3 → y2 = x2) →
          (y3 < 3 ↔ x3 < 3) → (x3 < 3 → y3 = x3) →
          (y4 < 3 ↔ x4 < 3) → (x4 < 3 → y4 = x4) →
          (y5 < 3 ↔ x5 < 3) → (x5 < 3 → y5 = x5) →
          (y1 = y0 ↔ x1 = x0) →
          (y2 = y0 ↔ x2 = x0) → (y2 = y1 ↔ x2 = x1) →
          (y3 = y0 ↔ x3 = x0) → (y3 = y1 ↔ x3 = x1) → (y3 = y2 ↔ x3 = x2) →
          (y4 = y0 ↔ x4 = x0) → (y4 = y1 ↔ x4 = x1) → (y4 = y2 ↔ x4 = x2) → (y4 = y3 ↔ x4 = x3) →
          (y5 = y0 ↔ x5 = x0) → (y5 = y1 ↔ x5 = x1) → (y5 = y2 ↔ x5 = x2) → (y5 = y3 ↔ x5 = x3) → (y5 = y4 ↔ x5 = x4) →
          let mp (c : ℕ) : ℕ := if c == 0 then c0 else if c == 1 then c1 else if c == 2 then c2 else c
          flatRgsPackKu 3 8 (mp y0) (mp y1) (mp y2) (mp y3) (mp y4) (mp y5) =
          flatRgsPackKu 3 8 (mp x0) (mp x1) (mp x2) (mp x3) (mp x4) (mp x5) := by
      intro c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5
        k0 v0 k1 v1 k2 v2 k3 v3 k4 v4 k5 v5
        f10 f20 f21 f30 f31 f32 f40 f41 f42 f43 f50 f51 f52 f53 f54
      dsimp only
      let mp (c : ℕ) : ℕ := if c == 0 then c0 else if c == 1 then c1 else if c == 2 then c2 else c
      have hmp_id : ∀ u, 3 ≤ u → mp u = u := fun u hu => by
        dsimp only [mp]
        rw [if_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp; omega)]
      have hlt3 : ∀ u, mp u < 3 ↔ u < 3 := fun u => by
        match u with
        | 0 => change c0 < 3 ↔ 0 < 3; exact ⟨fun _ => by omega, fun _ => hc0⟩
        | 1 => change c1 < 3 ↔ 1 < 3; exact ⟨fun _ => by omega, fun _ => hc1⟩
        | 2 => change c2 < 3 ↔ 2 < 3; exact ⟨fun _ => by omega, fun _ => hc2⟩
        | n + 3 => rw [hmp_id (n + 3) (by omega)]
      have hinj : ∀ u v, mp u = mp v ↔ u = v := fun u v => by
        refine ⟨fun he => ?_, fun he => he ▸ rfl⟩
        by_cases hu : u < 3
        · have hv : v < 3 := (hlt3 v).mp (he ▸ (hlt3 u).mpr hu)
          match u, hu, v, hv with
          | 0, _, 0, _ => rfl | 1, _, 1, _ => rfl | 2, _, 2, _ => rfl
          | 0, _, 1, _ => exact (h01 he).elim | 0, _, 2, _ => exact (h02 he).elim
          | 1, _, 0, _ => exact (h01 he.symm).elim | 1, _, 2, _ => exact (h12 he).elim
          | 2, _, 0, _ => exact (h02 he.symm).elim | 2, _, 1, _ => exact (h12 he.symm).elim
        · have hv : ¬ v < 3 := fun hv => hu ((hlt3 u).mp (he.symm ▸ (hlt3 v).mpr hv))
          rw [hmp_id u (by omega), hmp_id v (by omega)] at he
          exact he
      have hL : ∀ {u v}, (v < 3 ↔ u < 3) → (mp v < 3 ↔ mp u < 3) := fun hk => by rw [hlt3, hlt3]; exact hk
      have hV : ∀ {u v}, (v < 3 ↔ u < 3) → (u < 3 → v = u) → (mp u < 3 → mp v = mp u) :=
        fun _ hv hu => by rw [hv ((hlt3 _).mp hu)]
      have hI : ∀ {u1 v1 u2 v2}, (u1 = v1 ↔ u2 = v2) → (mp u1 = mp v1 ↔ mp u2 = mp v2) :=
        fun hf => by rw [hinj, hinj]; exact hf
      exact flatRgsPackKu_congr_rel 3 8 _ _ _ _ _ _ _ _ _ _ _ _
        (hL k0) (hV k0 v0) (hL k1) (hV k1 v1) (hL k2) (hV k2 v2)
        (hL k3) (hV k3 v3) (hL k4) (hV k4 v4) (hL k5) (hV k5 v5)
        (hI f10) (hI f20) (hI f21) (hI f30) (hI f31) (hI f32)
        (hI f40) (hI f41) (hI f42) (hI f43) (hI f50) (hI f51) (hI f52) (hI f53) (hI f54)
    simp only [
      hpack_mp 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a0 a1 a2 b0 b1 b2 r0 r1 r2 r3 r4 r5 h0k h0v h1k h1v h2k h2v h3k h3v h4k h4v h5k h5v e10 e20 e21 e30 e31 e32 e40 e41 e42 e43 e50 e51 e52 e53 e54,
      hpack_mp 1 0 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a0 a2 a1 b0 b2 b1 r0 r2 r1 r3 r5 r4 h0k h0v h2k h2v h1k h1v h3k h3v h5k h5v h4k h4v e20 e10 h21' e30 e32 e31 e50 e52 e51 e53 e40 e42 e41 e43 h54',
      hpack_mp 0 2 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a1 a0 a2 b1 b0 b2 r1 r0 r2 r4 r3 r5 h1k h1v h0k h0v h2k h2v h4k h4v h3k h3v h5k h5v h10' e21 e20 e41 e40 e42 e31 e30 e32 h43' e51 e50 e52 e54 e53,
      hpack_mp 2 0 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a2 a0 a1 b2 b0 b1 r2 r0 r1 r5 r3 r4 h2k h2v h0k h0v h1k h1v h5k h5v h3k h3v h4k h4v h20' h21' e10 e52 e50 e51 e32 e30 e31 h53' e42 e40 e41 h54' e43,
      hpack_mp 1 2 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a1 a2 a0 b1 b2 b0 r1 r2 r0 r4 r5 r3 h1k h1v h2k h2v h0k h0v h4k h4v h5k h5v h3k h3v e21 h10' h20' e41 e42 e40 e51 e52 e50 e54 e31 e32 e30 h43' h53',
      hpack_mp 2 1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a2 a1 a0 b2 b1 b0 r2 r1 r0 r5 r4 r3 h2k h2v h1k h1v h0k h0v h5k h5v h4k h4v h3k h3v h21' h20' h10' e52 e51 e50 e42 e41 e40 h54' e32 e31 e30 h53' h43',
      hpack_mp 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) b0 b1 b2 a0 a1 a2 r3 r4 r5 r0 r1 r2 h3k h3v h4k h4v h5k h5v h0k h0v h1k h1v h2k h2v e43 e53 e54 h30' h40' h50' h31' h41' h51' e10 h32' h42' h52' e20 e21,
      hpack_mp 1 0 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) b0 b2 b1 a0 a2 a1 r3 r5 r4 r0 r2 r1 h3k h3v h5k h5v h4k h4v h0k h0v h2k h2v h1k h1v e53 e43 h54' h30' h50' h40' h32' h52' h42' e20 h31' h51' h41' e10 h21',
      hpack_mp 0 2 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) b1 b0 b2 a1 a0 a2 r4 r3 r5 r1 r0 r2 h4k h4v h3k h3v h5k h5v h1k h1v h0k h0v h2k h2v h43' e54 e53 h41' h31' h51' h40' h30' h50' h10' h42' h32' h52' e21 e20,
      hpack_mp 2 0 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) b2 b0 b1 a2 a0 a1 r5 r3 r4 r2 r0 r1 h5k h5v h3k h3v h4k h4v h2k h2v h0k h0v h1k h1v h53' h54' e43 h52' h32' h42' h50' h30' h40' h20' h51' h31' h41' h21' e10,
      hpack_mp 1 2 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) b1 b2 b0 a1 a2 a0 r4 r5 r3 r1 r2 r0 h4k h4v h5k h5v h3k h3v h1k h1v h2k h2v h0k h0v e54 h43' h53' h41' h51' h31' h42' h52' h32' e21 h40' h50' h30' h10' h20',
      hpack_mp 2 1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) b2 b1 b0 a2 a1 a0 r5 r4 r3 r2 r1 r0 h5k h5v h4k h4v h3k h3v h2k h2v h1k h1v h0k h0v h54' h53' h43' h52' h42' h32' h51' h41' h31' h21' h50' h40' h30' h20' h10']

/-! ### 3. RGS-Keyed `CodeTree` Verification (Subtree-Splittable) -/

def wfRgsNode (b : Fin 3) (n : ℕ) (bt : BitTrie ℕ) (pk idx : ℕ) : Bool :=
  let (r0, r1, r2, r3, r4, r5) := decode6Base8 pk
  decide (idx < n) && (canonV3FlatN b 8 r0 r1 r2 r3 r4 r5 == bt.get 10 idx)

def wfRgs (b : Fin 3) (n : ℕ) (bt : BitTrie ℕ) : CodeTree → Bool
  | .leaf => true
  | .node pk idx l r => wfRgsNode b n bt pk idx && wfRgs b n bt l && wfRgs b n bt r

lemma wfRgs_node {b : Fin 3} {n : ℕ} {bt : BitTrie ℕ} {pk idx : ℕ} {l r : CodeTree}
    (hn : wfRgsNode b n bt pk idx = true)
    (hl : wfRgs b n bt l = true)
    (hr : wfRgs b n bt r = true) :
    wfRgs b n bt (.node pk idx l r) = true := by
  simp [wfRgs, hn, hl, hr]

private lemma array_getElem!_eq_toList' {α : Type} [Inhabited α] (a : Array α) (i : ℕ) (hi : i < a.size) :
    a[i]! = a.toList[i]! := by
  have hi' : i < a.toList.length := by simpa using hi
  rw [getElem!_pos a i hi, getElem!_pos a.toList i hi']
  rfl

lemma lookup_rgs_sound (b : Fin 3) (codes : Array ℕ) (hlen : codes.size ≤ 2 ^ 10)
    (ct : CodeTree) (hwf : wfRgs b codes.size (BitTrie.ofList 10 codes.toList 0) ct = true)
    (a0 a1 a2 b0 b1 b2 idx : ℕ)
    (ha0 : a0 < 8) (ha1 : a1 < 8) (ha2 : a2 < 8) (hb0 : b0 < 8) (hb1 : b1 < 8) (hb2 : b2 < 8)
    (hlk : ct.lookup? (flatRgsPackKu (b.val + 1) 8 a0 a1 a2 b0 b1 b2) = some idx) :
    idx < codes.size ∧ codes[idx]! = canonV3FlatN b 8 a0 a1 a2 b0 b1 b2 := by
  induction ct with
  | leaf => cases hlk
  | node pk v l r ihl ihr =>
      simp only [wfRgs, wfRgsNode, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwf
      rcases hwf with ⟨⟨⟨hv_lt, hbt⟩, hwl⟩, hwr⟩
      unfold CodeTree.lookup? at hlk
      split_ifs at hlk with hlt heq
      · exact ihl hwl hlk
      · injection hlk with hvi
        subst hvi
        have hpk : flatRgsPackKu (b.val + 1) 8 a0 a1 a2 b0 b1 b2 = pk := beq_iff_eq.mp heq
        have hget := BitTrie.get_ofList 10 codes.toList 0 (by simpa using hlen) v (by simpa using hv_lt)
        rw [hget, ← array_getElem!_eq_toList' codes v hv_lt] at hbt
        have hdec : decode6Base8 pk = rgsTupleKu (b.val + 1) a0 a1 a2 b0 b1 b2 := by
          rw [← hpk]; exact decode6Base8_flatRgsPackKu (by omega) ha0 ha1 ha2 hb0 hb1 hb2
        have hinv := canonV3FlatN_rgs_invar b a0 a1 a2 b0 b1 b2
        rw [hdec] at hbt
        rcases hr : rgsTupleKu (b.val + 1) a0 a1 a2 b0 b1 b2 with ⟨r0, r1, r2, r3, r4, r5⟩
        rw [hr] at hbt hinv
        exact ⟨hv_lt, hbt.symm.trans hinv⟩
      · exact ihr hwr hlk

/-! ### 4. Per-Cut Precomputed Column Matrix Verification -/

def checkCutRow (cols : List (List ℤ)) (k : ℕ) (row : List ℤ) : Bool :=
  (cols.map (fun c => c[k]!)) == row

def checkColsSpec (cols : List (List ℤ)) (d : ℕ) (vs : Array (Array ℤ)) : Bool :=
  (cols.length == d) &&
  (cols.all fun c => c.length == vs.size) &&
  (List.range vs.size).all fun k => checkCutRow cols k vs[k]!.toList

lemma checkColsSpec_of_rows {cols : List (List ℤ)} {d : ℕ} {vs : Array (Array ℤ)}
    (hlen : cols.length = d)
    (hclen : cols.all (fun c => c.length == vs.size) = true)
    (hrows : ∀ k, k < vs.size → checkCutRow cols k vs[k]!.toList = true) :
    checkColsSpec cols d vs = true := by
  unfold checkColsSpec
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  exact ⟨⟨hlen, fun c hc => beq_iff_eq.mp (List.all_eq_true.mp hclen c hc)⟩, hrows⟩

lemma checkColsSpec_sound {cols : List (List ℤ)} {d : ℕ} {vs : Array (Array ℤ)}
    (h : checkColsSpec cols d vs = true) :
    cols.length = d ∧
    (∀ j, j < d → cols[j]!.length = vs.size) ∧
    (∀ j k, j < d → k < vs.size → (cols[j]!)[k]! = (vs[k]!)[j]!) := by
  unfold checkColsSpec checkCutRow at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨hlen, hclen⟩, hrows⟩
  refine ⟨hlen, fun j hj => ?_, fun j k hj hk => ?_⟩
  · have hmem : cols[j]! ∈ cols := by
      rw [getElem!_pos cols j (by omega)]; exact List.getElem_mem _
    exact hclen _ hmem
  · have hrk := hrows k hk
    have hj_m : j < (cols.map (fun c => c[k]!)).length := by simp [hlen, hj]
    have hval := congrArg (fun l => l[j]!) hrk
    rw [getElem!_pos _ j hj_m, List.getElem_map] at hval
    have hcj : cols[j]'(by omega) = cols[j]! := (getElem!_pos cols j (by omega)).symm
    rw [hcj] at hval
    have hj_v : j < vs[k]!.size := by
      have := congrArg List.length hrk
      simp only [List.length_map, Array.length_toList, hlen] at this
      omega
    rwa [← array_getElem!_eq_toList' vs[k]! j hj_v] at hval

/-! ### 5. Fast RGS Shard Loops & Soundness Bridge (Abstract `flags`!) -/

def shardLoopJFastRGS (ku a0 a1 a2 r0 r1 r2 n3 pref : ℕ) (ct : CodeTree) (wcol : List ℤ) :
    Bool → List (V3Flag 8) → List (List ℤ) → BitTrie (ℕ × ℤ) → Option (BitTrie (ℕ × ℤ))
  | _, [], _, acc => some acc
  | _, _, [], acc => some acc
  | isFirst, y :: fy, cy :: ry, acc =>
      match ct.lookup? (rgsPack6Suffix ku a0 a1 a2 r0 r1 r2 n3 pref y.1.val y.2.1.val y.2.2.val) with
      | none => none
      | some idx =>
          let mult : ℕ := if isFirst then 1 else 2
          let dot : ℤ := dotList 0 wcol cy
          let acc' := acc.updStrict 10 idx mult ((mult : ℤ) * dot)
          shardLoopJFastRGS ku a0 a1 a2 r0 r1 r2 n3 pref ct wcol false fy ry acc'

def shardLoopIFastRGS (ku : ℕ) (ct : CodeTree) (wsL : List ℤ) :
    ℕ → List (V3Flag 8) → List (List ℤ) → BitTrie (ℕ × ℤ) → Option (BitTrie (ℕ × ℤ))
  | 0, _, _, acc => some acc
  | _, [], _, acc => some acc
  | _, _, [], acc => some acc
  | rem + 1, x :: fx, cx :: rx, acc =>
      let a0 := x.1.val; let a1 := x.2.1.val; let a2 := x.2.2.val
      let (r0, r1, r2, n3, pref) := rgsPack6Prefix ku a0 a1 a2
      let wcol := List.zipWith (· * ·) wsL cx
      match shardLoopJFastRGS ku a0 a1 a2 r0 r1 r2 n3 pref ct wcol true (x :: fx) (cx :: rx) acc with
      | none => none
      | some acc' => shardLoopIFastRGS ku ct wsL rem fx rx acc'

def checkShardStepFastRGS (b : Fin 3) (ct : CodeTree) (ws : Array ℤ) (cols : List (List ℤ))
    (codes : Array ℕ) (lo hi : ℕ) (inCnt : Array ℕ) (inQsum : Array ℤ)
    (expCnt : Array ℕ) (expQsum : Array ℤ) : Bool :=
  if decide (lo ≤ hi ∧ hi ≤ (v3FlagsArr 8).size ∧ codes.size ≤ 1024 ∧
      inCnt.size = codes.size ∧ inQsum.size = codes.size ∧
      expCnt.size = codes.size ∧ expQsum.size = codes.size) then
    let acc0 := BitTrie.ofList 10 (inCnt.toList.zip inQsum.toList) ((0 : ℕ), (0 : ℤ))
    match shardLoopIFastRGS (b.val + 1) ct ws.toList (hi - lo)
        ((v3FlagsArr 8).toList.drop lo) (cols.drop lo) acc0 with
    | none => false
    | some accFin => checkTrieMatches codes.size accFin 0 expCnt.toList expQsum.toList
  else false

private lemma dotList_eq_sum' (acc : ℤ) (a b : List ℤ) (hlen : a.length = b.length) :
    dotList acc a b = acc + ∑ k ∈ Finset.range a.length, a[k]! * b[k]! := by
  induction a generalizing acc b with
  | nil =>
      cases b with
      | nil => simp [dotList]
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons] at hlen
          rw [dotList, ih (acc + x * y) ys (by omega), List.length_cons, Finset.sum_range_succ']
          simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]; ring

private lemma dotList_eq_dotCut' (ws : Array ℤ) (vs : Array (Array ℤ))
    (i j : ℕ) (wcol colj : List ℤ)
    (hwl : wcol.length = ws.size) (hcl : colj.length = ws.size)
    (hwk : ∀ k, k < ws.size → wcol[k]! = ws[k]! * (vs[k]!)[i]!)
    (hck : ∀ k, k < ws.size → colj[k]! = (vs[k]!)[j]!) :
    dotList 0 wcol colj = dotCut ws vs i j := by
  rw [dotList_eq_sum' 0 wcol colj (by omega), zero_add, dotCut_eq_sum, hwl]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [hwk k hk', hck k hk']

private lemma list_getElem!_zipWith_mul' (a b : List ℤ) (hlen : a.length = b.length)
    (k : ℕ) (hk : k < a.length) :
    (List.zipWith (· * ·) a b)[k]! = a[k]! * b[k]! := by
  induction a generalizing b k with
  | nil => simp at hk
  | cons x xs ih =>
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          cases k with
          | zero => rfl
          | succ k' =>
              simp only [List.length_cons] at hlen hk
              simpa [List.zipWith] using ih ys (by omega) k' (by omega)

private lemma checkTrieMatches_sound' (n : ℕ) (t : BitTrie (ℕ × ℤ))
    (cs : List ℕ) (qs : List ℤ) (idx : ℕ)
    (h : checkTrieMatches n t idx cs qs = true) :
    cs.length = qs.length ∧
    ∀ k, k < cs.length → t.get 10 (idx + k) = (cs[k]!, qs[k]!) := by
  induction cs generalizing idx qs with
  | nil =>
      cases qs with
      | nil => simp
      | cons _ _ => simp [checkTrieMatches] at h
  | cons c cs ih =>
      cases qs with
      | nil => simp [checkTrieMatches] at h
      | cons q qs =>
          simp only [checkTrieMatches, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
          rcases h with ⟨⟨_, hget⟩, hrest⟩
          obtain ⟨hlen, hk⟩ := ih qs (idx + 1) hrest
          refine ⟨by simp [hlen], fun k hk' => ?_⟩
          cases k with
          | zero => simpa using hget
          | succ k' =>
              have hk'' : k' < cs.length := by simp at hk'; omega
              have hres := hk k' hk''
              have hadd : idx + (k' + 1) = idx + 1 + k' := by omega
              rw [hadd]; simpa using hres

private lemma shardLoopJ_eq_fastRGS (b : Fin 3) (flags : Array (V3Flag 8))
    (ws : Array ℤ) (vs : Array (Array ℤ))
    (codes : Array ℕ) (hsort : checkSorted codes = true) (hcs_pow : codes.size ≤ 2 ^ 10)
    (ct : CodeTree) (hwf_ct : wfRgs b codes.size (BitTrie.ofList 10 codes.toList 0) ct = true)
    (cols : List (List ℤ)) (hcols_len : cols.length = flags.size)
    (hcols_row_len : ∀ j, j < flags.size → cols[j]!.length = ws.size)
    (hcols_val : ∀ j k, j < flags.size → k < ws.size → (cols[j]!)[k]! = (vs[k]!)[j]!)
    (i : ℕ) (_hi_lt : i < flags.size) (wcol : List ℤ)
    (hwcol_len : wcol.length = ws.size)
    (hwcol_val : ∀ k, k < ws.size → wcol[k]! = ws[k]! * (vs[k]!)[i]!)
    (fuel j : ℕ) (hij : i ≤ j) (hj_le : j ≤ flags.size)
    (hfuel : flags.size - j < fuel)
    (cnt : Array ℕ) (qsum : Array ℤ)
    (hsz1 : cnt.size = codes.size) (hsz2 : qsum.size = codes.size)
    (acc : BitTrie (ℕ × ℤ)) (hwf_acc : acc.WF 10)
    (hmatch : ∀ o, o < codes.size → (cnt[o]!, qsum[o]!) = acc.get 10 o)
    (finalAcc : BitTrie (ℕ × ℤ))
    (hfast : let x := flags[i]!
      let (r0, r1, r2, n3, pref) := rgsPack6Prefix (b.val + 1) x.1.val x.2.1.val x.2.2.val
      shardLoopJFastRGS (b.val + 1) x.1.val x.2.1.val x.2.2.val r0 r1 r2 n3 pref ct wcol
        (decide (i = j)) (flags.toList.drop j) (cols.drop j) acc = some finalAcc) :
    ∃ cnt' qsum',
      shardLoopJ (fun x y => canonV3Flat b (x, y)) flags ws vs codes i fuel j cnt qsum = some (cnt', qsum') ∧
      cnt'.size = codes.size ∧ qsum'.size = codes.size ∧
      (∀ o, o < codes.size → (cnt'[o]!, qsum'[o]!) = finalAcc.get 10 o) := by
  dsimp only at hfast
  induction fuel generalizing j cnt qsum acc with
  | zero => omega
  | succ k ih =>
      unfold shardLoopJ
      by_cases hj_lt : j < flags.size
      · rw [if_pos hj_lt]
        have hf_drop : flags.toList.drop j = flags[j]! :: flags.toList.drop (j + 1) := by
          have hj_l : j < flags.toList.length := by simpa using hj_lt
          rw [List.drop_eq_getElem_cons hj_l]; simp [hj_lt]
        have hc_drop : cols.drop j = cols[j]! :: cols.drop (j + 1) := by
          have hj_c : j < cols.length := by omega
          rw [List.drop_eq_getElem_cons hj_c]; simp [hj_c]
        rw [hf_drop, hc_drop] at hfast
        unfold shardLoopJFastRGS at hfast
        have hpk := rgsPack6Suffix_eq (b.val + 1)
          flags[i]!.1.val flags[i]!.2.1.val flags[i]!.2.2.val
          flags[j]!.1.val flags[j]!.2.1.val flags[j]!.2.2.val
        dsimp only at hpk
        rw [hpk] at hfast
        cases hct : ct.lookup? (flatRgsPackKu (b.val + 1) 8
            flags[i]!.1.val flags[i]!.2.1.val flags[i]!.2.2.val
            flags[j]!.1.val flags[j]!.2.1.val flags[j]!.2.2.val) with
        | none => rw [hct] at hfast; simp at hfast
        | some idx =>
            rw [hct] at hfast
            dsimp only at hfast
            obtain ⟨hidx_lt, hidx_eq⟩ := lookup_rgs_sound b codes hcs_pow ct hwf_ct _ _ _ _ _ _ idx
              flags[i]!.1.isLt flags[i]!.2.1.isLt flags[i]!.2.2.isLt
              flags[j]!.1.isLt flags[j]!.2.1.isLt flags[j]!.2.2.isLt hct
            have hbs : bsearchIdx codes (canonV3Flat b (flags[i]!, flags[j]!)) = some idx :=
              bsearchIdx_eq_of_mem hsort hidx_lt hidx_eq
            rw [hbs]
            change ∃ cnt' qsum',
              (if hidx : idx < cnt.size ∧ idx < qsum.size then
                let mult : ℕ := if i = j then 1 else 2
                let dot : ℤ := dotCut ws vs i j
                let cnt' := cnt.set idx (cnt[idx]! + mult) hidx.1
                let qsum' := qsum.set idx (qsum[idx]! + (mult : ℤ) * dot) hidx.2
                shardLoopJ (fun x y => canonV3Flat b (x, y)) flags ws vs codes i k (j + 1) cnt' qsum'
              else none) = some (cnt', qsum') ∧
              cnt'.size = codes.size ∧ qsum'.size = codes.size ∧
              (∀ o, o < codes.size → (cnt'[o]!, qsum'[o]!) = finalAcc.get 10 o)
            have hidx_bounds : idx < cnt.size ∧ idx < qsum.size := ⟨by omega, by omega⟩
            rw [dif_pos hidx_bounds]; dsimp only
            have hdot : dotList 0 wcol cols[j]! = dotCut ws vs i j :=
              dotList_eq_dotCut' ws vs i j wcol cols[j]! hwcol_len
                (hcols_row_len j hj_lt) hwcol_val (fun kk hkk => hcols_val j kk hj_lt hkk)
            let mult : ℕ := if i = j then 1 else 2
            let fupd : ℕ × ℤ → ℕ × ℤ := fun p => (p.1 + mult, p.2 + (mult : ℤ) * dotCut ws vs i j)
            let cnt' := cnt.set idx (cnt[idx]! + mult) hidx_bounds.1
            let qsum' := qsum.set idx (qsum[idx]! + (mult : ℤ) * dotCut ws vs i j) hidx_bounds.2
            let acc' := acc.upd 10 idx fupd
            have hmult_eq : (if decide (i = j) = true then 1 else 2) = mult := by
              by_cases h : i = j <;> simp [mult, h]
            have hacc_eq : acc.updStrict 10 idx (if decide (i = j) = true then 1 else 2)
                (((if decide (i = j) = true then 1 else 2 : ℕ) : ℤ) * dotList 0 wcol cols[j]!) = acc' := by
              rw [BitTrie.updStrict_eq_upd]; dsimp only [acc', fupd]; rw [hdot, hmult_eq]
            rw [hacc_eq] at hfast
            have hdec_false : decide (i = j + 1) = false := decide_eq_false (by omega)
            rw [← hdec_false] at hfast
            have hwf_acc' : acc'.WF 10 := BitTrie.wf_upd hwf_acc idx fupd
            have hsz1' : cnt'.size = codes.size := by simp [cnt', hsz1]
            have hsz2' : qsum'.size = codes.size := by simp [qsum', hsz2]
            have hmatch' : ∀ o, o < codes.size → (cnt'[o]!, qsum'[o]!) = acc'.get 10 o := by
              intro o ho
              have ho_pow : o < 2 ^ 10 := lt_of_lt_of_le ho hcs_pow
              have hi_pow : idx < 2 ^ 10 := lt_of_lt_of_le hidx_lt hcs_pow
              rw [BitTrie.get_upd hwf_acc fupd idx o hi_pow ho_pow]
              by_cases hoi : o = idx
              · subst hoi; rw [if_pos rfl]
                have hci : cnt'[o]! = cnt[o]! + mult := by rw [getElem!_pos cnt' o (by omega)]; simp [cnt']
                have hqi : qsum'[o]! = qsum[o]! + (mult : ℤ) * dotCut ws vs i j := by rw [getElem!_pos qsum' o (by omega)]; simp [qsum']
                rw [hci, hqi, ← hmatch o hidx_lt]
              · rw [if_neg hoi]
                have hci : cnt'[o]! = cnt[o]! := by
                  rw [getElem!_pos cnt' o (by omega), getElem!_pos cnt o (by omega)]
                  dsimp only [cnt']; rw [Array.getElem_set_ne _ _ (Ne.symm hoi)]
                have hqi : qsum'[o]! = qsum[o]! := by
                  rw [getElem!_pos qsum' o (by omega), getElem!_pos qsum o (by omega)]
                  dsimp only [qsum']; rw [Array.getElem_set_ne _ _ (Ne.symm hoi)]
                rw [hci, hqi, hmatch o ho]
            exact ih (j + 1) (by omega) hj_lt (by omega) cnt' qsum' hsz1' hsz2' acc' hwf_acc' hmatch' hfast
      · rw [if_neg hj_lt]
        have hnil : flags.toList.drop j = [] := by apply List.drop_eq_nil_of_le; simp; omega
        rw [hnil] at hfast
        unfold shardLoopJFastRGS at hfast
        injection hfast with hacc; subst hacc
        exact ⟨cnt, qsum, rfl, hsz1, hsz2, hmatch⟩

private lemma shardLoopJFastRGS_wf (ku a0 a1 a2 r0 r1 r2 n3 pref : ℕ) (ct : CodeTree) (wcol : List ℤ) :
    ∀ (isFirst : Bool) (fy : List (V3Flag 8)) (ry : List (List ℤ))
      (acc acc' : BitTrie (ℕ × ℤ)),
      acc.WF 10 →
      shardLoopJFastRGS ku a0 a1 a2 r0 r1 r2 n3 pref ct wcol isFirst fy ry acc = some acc' →
      acc'.WF 10 := by
  intro isFirst fy ry acc acc' hwf h
  induction fy generalizing isFirst ry acc with
  | nil =>
      cases ry <;> unfold shardLoopJFastRGS at h <;> injection h with heq <;> subst heq <;> exact hwf
  | cons y fy ih =>
      cases ry with
      | nil => unfold shardLoopJFastRGS at h; injection h with heq; subst heq; exact hwf
      | cons cy ry =>
          unfold shardLoopJFastRGS at h
          cases hct : ct.lookup? (rgsPack6Suffix ku a0 a1 a2 r0 r1 r2 n3 pref y.1.val y.2.1.val y.2.2.val) with
          | none => rw [hct] at h; simp at h
          | some idx =>
              rw [hct] at h; dsimp only at h
              rw [BitTrie.updStrict_eq_upd] at h
              exact ih false ry _ (BitTrie.wf_upd hwf idx _) h

private lemma shardLoopI_eq_fastRGS (b : Fin 3) (flags : Array (V3Flag 8))
    (ws : Array ℤ) (vs : Array (Array ℤ))
    (codes : Array ℕ) (hsort : checkSorted codes = true) (hcs_pow : codes.size ≤ 2 ^ 10)
    (ct : CodeTree) (hwf_ct : wfRgs b codes.size (BitTrie.ofList 10 codes.toList 0) ct = true)
    (cols : List (List ℤ)) (hcols_len : cols.length = flags.size)
    (hcols_row_len : ∀ j, j < flags.size → cols[j]!.length = ws.size)
    (hcols_val : ∀ j k, j < flags.size → k < ws.size → (cols[j]!)[k]! = (vs[k]!)[j]!)
    (hi : ℕ) (hhi_le : hi ≤ flags.size)
    (fuel i : ℕ) (hi_le : i ≤ hi) (hfuel : hi - i < fuel)
    (cnt : Array ℕ) (qsum : Array ℤ)
    (hsz1 : cnt.size = codes.size) (hsz2 : qsum.size = codes.size)
    (acc : BitTrie (ℕ × ℤ)) (hwf_acc : acc.WF 10)
    (hmatch : ∀ o, o < codes.size → (cnt[o]!, qsum[o]!) = acc.get 10 o)
    (finalAcc : BitTrie (ℕ × ℤ))
    (hfast : shardLoopIFastRGS (b.val + 1) ct ws.toList (hi - i)
      (flags.toList.drop i) (cols.drop i) acc = some finalAcc) :
    ∃ cnt' qsum',
      shardLoopI (fun x y => canonV3Flat b (x, y)) flags ws vs codes fuel i hi cnt qsum = some (cnt', qsum') ∧
      cnt'.size = codes.size ∧ qsum'.size = codes.size ∧
      (∀ o, o < codes.size → (cnt'[o]!, qsum'[o]!) = finalAcc.get 10 o) := by
  induction fuel generalizing i cnt qsum acc with
  | zero => omega
  | succ k ih =>
      unfold shardLoopI
      by_cases hilt : i < hi
      · rw [if_pos hilt]
        have hi_lt : i < flags.size := by omega
        have hrem : hi - i = (hi - (i + 1)) + 1 := by omega
        have hf_drop : flags.toList.drop i = flags[i]! :: flags.toList.drop (i + 1) := by
          have hi_l : i < flags.toList.length := by simpa using hi_lt
          rw [List.drop_eq_getElem_cons hi_l]; simp [hi_lt]
        have hc_drop : cols.drop i = cols[i]! :: cols.drop (i + 1) := by
          have hi_c : i < cols.length := by omega
          rw [List.drop_eq_getElem_cons hi_c]; simp [hi_c]
        rw [hrem, hf_drop, hc_drop] at hfast
        unfold shardLoopIFastRGS at hfast
        dsimp only at hfast
        cases hJ : shardLoopJFastRGS (b.val + 1)
            flags[i]!.1.val flags[i]!.2.1.val flags[i]!.2.2.val
            (rgsPack6Prefix (b.val + 1) flags[i]!.1.val flags[i]!.2.1.val flags[i]!.2.2.val).1
            (rgsPack6Prefix (b.val + 1) flags[i]!.1.val flags[i]!.2.1.val flags[i]!.2.2.val).2.1
            (rgsPack6Prefix (b.val + 1) flags[i]!.1.val flags[i]!.2.1.val flags[i]!.2.2.val).2.2.1
            (rgsPack6Prefix (b.val + 1) flags[i]!.1.val flags[i]!.2.1.val flags[i]!.2.2.val).2.2.2.1
            (rgsPack6Prefix (b.val + 1) flags[i]!.1.val flags[i]!.2.1.val flags[i]!.2.2.val).2.2.2.2
            ct (List.zipWith (· * ·) ws.toList cols[i]!) true
            (flags[i]! :: flags.toList.drop (i + 1)) (cols[i]! :: cols.drop (i + 1)) acc with
        | none => rw [hJ] at hfast; simp at hfast
        | some accJ =>
            rw [hJ] at hfast; dsimp only at hfast
            have hwf_accJ : accJ.WF 10 := shardLoopJFastRGS_wf _ _ _ _ _ _ _ _ _ _ _ true _ _ acc accJ hwf_acc hJ
            rw [← hf_drop, ← hc_drop] at hJ
            have hdec_true : decide (i = i) = true := decide_eq_true rfl
            rw [← hdec_true] at hJ
            have hwcol_len : (List.zipWith (· * ·) ws.toList cols[i]!).length = ws.size := by
              rw [List.length_zipWith, hcols_row_len i hi_lt]; simp
            have hwcol_val : ∀ kk, kk < ws.size →
                (List.zipWith (· * ·) ws.toList cols[i]!)[kk]! = ws[kk]! * (vs[kk]!)[i]! := by
              intro kk hkk
              have hle_eq : ws.toList.length = cols[i]!.length := by
                rw [hcols_row_len i hi_lt]; simp
              rw [list_getElem!_zipWith_mul' ws.toList cols[i]! hle_eq kk (by simpa using hkk)]
              rw [hcols_val i kk hi_lt hkk]; simp [hkk]
            obtain ⟨cntJ, qsumJ, hJ_orig, hszJ1, hszJ2, hmatchJ⟩ :=
              shardLoopJ_eq_fastRGS b flags ws vs codes hsort hcs_pow ct hwf_ct cols hcols_len
                hcols_row_len hcols_val i hi_lt _ hwcol_len hwcol_val (flags.size - i + 1) i
                (le_refl i) (by omega) (by omega) cnt qsum hsz1 hsz2 acc hwf_acc hmatch accJ hJ
            rw [hJ_orig]; dsimp only
            exact ih (i + 1) (by omega) (by omega) cntJ qsumJ hszJ1 hszJ2 accJ hwf_accJ hmatchJ hfast
      · rw [if_neg hilt]
        have hzero : hi - i = 0 := by omega
        rw [hzero] at hfast
        unfold shardLoopIFastRGS at hfast
        injection hfast with hacc; subst hacc
        exact ⟨cnt, qsum, rfl, hsz1, hsz2, hmatch⟩

/-- Main RGS-factored shard step soundness theorem. -/
theorem checkShardStep_of_fastRGS (b : Fin 3) (ws : Array ℤ) (vs : Array (Array ℤ))
    (codes : Array ℕ) (hsort : checkSorted codes = true)
    (ct : CodeTree) (hwf_ct : wfRgs b codes.size (BitTrie.ofList 10 codes.toList 0) ct = true)
    (cols : List (List ℤ)) (hcols_ok : checkColsSpec cols (v3FlagsArr 8).size vs = true)
    (hvs_sz : vs.size = ws.size)
    (lo hi : ℕ) (inCnt : Array ℕ) (inQsum : Array ℤ)
    (expCnt : Array ℕ) (expQsum : Array ℤ)
    (h : checkShardStepFastRGS b ct ws cols codes lo hi inCnt inQsum expCnt expQsum = true) :
    shardLoopI (fun x y => canonV3Flat b (x, y)) (v3FlagsArr 8) ws vs codes (hi - lo + 1) lo hi inCnt inQsum = some (expCnt, expQsum) := by
  unfold checkShardStepFastRGS at h
  dsimp only at h
  by_cases hdims : decide (lo ≤ hi ∧ hi ≤ (v3FlagsArr 8).size ∧ codes.size ≤ 1024 ∧
      inCnt.size = codes.size ∧ inQsum.size = codes.size ∧
      expCnt.size = codes.size ∧ expQsum.size = codes.size) = true
  · rw [if_pos hdims] at h
    simp only [decide_eq_true_eq] at hdims
    rcases hdims with ⟨hlohi, hhi_le, hcs_le, hinC, hinQ, hexpC, hexpQ⟩
    have hcs_pow : codes.size ≤ 2 ^ 10 := by omega
    obtain ⟨hcols_len, hcols_rlen, hcols_val⟩ := checkColsSpec_sound hcols_ok
    have hcols_rlen' : ∀ j, j < (v3FlagsArr 8).size → cols[j]!.length = ws.size := fun j hj => by
      rw [hcols_rlen j hj, hvs_sz]
    have hcols_val' : ∀ j k, j < (v3FlagsArr 8).size → k < ws.size → (cols[j]!)[k]! = (vs[k]!)[j]! := fun j k hj hk =>
      hcols_val j k hj (by omega)
    let initPairs := inCnt.toList.zip inQsum.toList
    let acc0 := BitTrie.ofList 10 initPairs ((0 : ℕ), (0 : ℤ))
    cases hloop : shardLoopIFastRGS (b.val + 1) ct ws.toList (hi - lo)
        ((v3FlagsArr 8).toList.drop lo) (cols.drop lo) acc0 with
    | none => rw [hloop] at h; simp at h
    | some accFin =>
        rw [hloop] at h; dsimp only at h
        obtain ⟨_, hmatchFin⟩ := checkTrieMatches_sound' codes.size accFin expCnt.toList expQsum.toList 0 h
        have hzip_len : initPairs.length = codes.size := by simp [initPairs, hinC, hinQ]
        have hwf0 : acc0.WF 10 := BitTrie.wf_ofList 10 initPairs (0, 0)
        have hmatch0 : ∀ o, o < codes.size → (inCnt[o]!, inQsum[o]!) = acc0.get 10 o := by
          intro o ho
          have hget := BitTrie.get_ofList 10 initPairs (0, 0) (by omega) o (by omega)
          rw [hget]
          have ho_zip : o < initPairs.length := by omega
          rw [getElem!_pos initPairs o ho_zip]
          simp only [initPairs, List.getElem_zip]
          rw [getElem!_pos inCnt o (by omega), getElem!_pos inQsum o (by omega)]; rfl
        obtain ⟨cnt', qsum', hI_orig, hsz1', hsz2', hmatchI⟩ :=
          shardLoopI_eq_fastRGS b (v3FlagsArr 8) ws vs codes hsort hcs_pow ct hwf_ct cols hcols_len
            hcols_rlen' hcols_val' hi hhi_le (hi - lo + 1) lo hlohi (by omega)
            inCnt inQsum hinC hinQ acc0 hwf0 hmatch0 accFin hloop
        have hcnt_eq : cnt' = expCnt := by
          apply Array.ext
          · omega
          · intro o h1 h2
            have hm1 := hmatchI o (by omega)
            have hm2 := hmatchFin o (by simp; omega)
            simp only [Nat.zero_add] at hm2; rw [hm2] at hm1
            have h1' : cnt'[o]! = expCnt.toList[o]! := congrArg Prod.fst hm1
            rw [getElem!_pos cnt' o h1, ← array_getElem!_eq_toList' expCnt o h2,
                getElem!_pos expCnt o h2] at h1'
            exact h1'
        have hqsum_eq : qsum' = expQsum := by
          apply Array.ext
          · omega
          · intro o h1 h2
            have hm1 := hmatchI o (by omega)
            have hm2 := hmatchFin o (by simp; omega)
            simp only [Nat.zero_add] at hm2; rw [hm2] at hm1
            have h2' : qsum'[o]! = expQsum.toList[o]! := congrArg Prod.snd hm1
            rw [getElem!_pos qsum' o h1, ← array_getElem!_eq_toList' expQsum o h2,
                getElem!_pos expQsum o h2] at h2'
            exact h2'
        rw [hI_orig, hcnt_eq, hqsum_eq]
  · rw [if_neg hdims] at h; simp at h

end Erdos811.BookB3Ge8
