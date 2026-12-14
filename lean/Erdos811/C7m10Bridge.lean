import Erdos811.C7m10Analytic
import Erdos811.C7m10Stage2B
import Erdos811.C7m10DPLL
import Mathlib.Tactic

namespace Erdos811.C7m10

/-!
# C7 at m = 10: End-to-End Bridge from Balanced 10-Colorings to Stage 2B + DPLL

Connects `CkUniform.lean`, `C7m10Analytic.lean`, `C7m10Stage2B.lean`, and `C7m10DPLL.lean`:
1. Color-permutation equivariance of `pathsUVR`, `Heavy`, `heavyToM210`, and `permM210`.
2. Normalization of `R₀ ∈ Heavy` to `{0,1,2,3}` and descending `covSize` sort of `gm₀..gm₃`.
3. Extraction of a `21`-element surviving subset `F` inside `getClassList cid` satisfying `ValidF`
   (using `heavy_vc_sum_ge_18_of_masks` + `covBDD_eq_covSize` + `caseA_tau1_contra`),
   contradicting `allClasses_refuted`.
-/

/-! ## 1. Finite Data Correspondences & Bitmask Helpers -/

private theorem bridge_data_ok :
    ((getRSet 0 == [0, 1, 2, 3]) &&
    (List.range 210).all (fun ri =>
      let rs := getRSet ri
      let rb := getRBool ri
      let b1 := rb.bList
      (rs.length == 4) &&
      (rs.all (· < 10)) &&
      ((List.range 3).all (fun t => rs[t]! < rs[t + 1]!)) &&
      ((List.range 10).all (fun k => rb.get k == rs.elem k)) &&
      ((List.range 6).all (fun u => b1.get u < 10 && !(rb.get (b1.get u)))) &&
      ((List.range 5).all (fun u => b1.get u < b1.get (u + 1))) &&
      ((List.range 10).all (fun k => rb.get k || (List.range 6).any (fun u => b1.get u == k))))) &&
    ((List.range 812).all (fun cid =>
      let l := getClassList cid
      l.all (fun x => l.count x == 1))) = true := by
  decide +kernel

private lemma getRSet_zero : getRSet 0 = [0, 1, 2, 3] := by
  have h := bridge_data_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

private lemma getRSet_len {ri : Nat} (hri : ri < 210) : (getRSet ri).length = 4 := by
  have h := bridge_data_ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at h
  exact (h.1.2 ri hri).1.1.1.1.1.1

private lemma getRSet_lt10 {ri t : Nat} (hri : ri < 210) (ht : t < 4) : (getRSet ri)[t]! < 10 := by
  have h := bridge_data_ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have hall := (h.1.2 ri hri).1.1.1.1.1.2
  have hlen := getRSet_len hri
  have hget : (getRSet ri)[t]! = (getRSet ri)[t]'(by omega) := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  rw [hget]
  exact hall _ (List.getElem_mem _)

private lemma getRSet_strictMono {ri t₁ t₂ : Nat} (hri : ri < 210)
    (ht₁ : t₁ < 4) (ht₂ : t₂ < 4) (hlt : t₁ < t₂) :
    (getRSet ri)[t₁]! < (getRSet ri)[t₂]! := by
  have h := bridge_data_ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have hstep : ∀ t < 3, (getRSet ri)[t]! < (getRSet ri)[t + 1]! := (h.1.2 ri hri).1.1.1.1.2
  have h01 := hstep 0 (by omega); have h12 := hstep 1 (by omega); have h23 := hstep 2 (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at h01 h12 h23
  rcases (by omega : t₁ = 0 ∨ t₁ = 1 ∨ t₁ = 2) with rfl | rfl | rfl <;>
  rcases (by omega : t₂ = 1 ∨ t₂ = 2 ∨ t₂ = 3) with rfl | rfl | rfl <;>
  omega

private lemma getRBool_iff_getRSet {ri k : Nat} (hri : ri < 210) (hk : k < 10) :
    (getRBool ri).get k = (getRSet ri).elem k := by
  have h := bridge_data_ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at h
  exact (h.1.2 ri hri).1.1.1.2 k hk

private lemma bList_lt10 {ri u : Nat} (hri : ri < 210) (hu : u < 6) :
    ((getRBool ri).bList).get u < 10 := by
  have h := bridge_data_ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ((h.1.2 ri hri).1.1.2 u hu).1

private lemma bList_not_mem {ri u : Nat} (hri : ri < 210) (hu : u < 6) :
    (getRBool ri).get (((getRBool ri).bList).get u) = false := by
  have h := bridge_data_ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    decide_eq_true_eq] at h
  exact ((h.1.2 ri hri).1.1.2 u hu).2

private lemma bList_strictMono {ri u₁ u₂ : Nat} (hri : ri < 210)
    (hu₁ : u₁ < 6) (hu₂ : u₂ < 6) (hlt : u₁ < u₂) :
    ((getRBool ri).bList).get u₁ < ((getRBool ri).bList).get u₂ := by
  have h := bridge_data_ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have hstep : ∀ u < 5, ((getRBool ri).bList).get u < ((getRBool ri).bList).get (u + 1) :=
    (h.1.2 ri hri).1.2
  have h01 := hstep 0 (by omega); have h12 := hstep 1 (by omega)
  have h23 := hstep 2 (by omega); have h34 := hstep 3 (by omega); have h45 := hstep 4 (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at h01 h12 h23 h34 h45
  rcases (by omega : u₁ = 0 ∨ u₁ = 1 ∨ u₁ = 2 ∨ u₁ = 3 ∨ u₁ = 4) with
    rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : u₂ = 1 ∨ u₂ = 2 ∨ u₂ = 3 ∨ u₂ = 4 ∨ u₂ = 5) with
    rfl | rfl | rfl | rfl | rfl <;>
  omega

private lemma bList_surj {ri k : Nat} (hri : ri < 210) (hk : k < 10)
    (hfalse : (getRBool ri).get k = false) :
    ∃ u < 6, ((getRBool ri).bList).get u = k := by
  have h := bridge_data_ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases (h.1.2 ri hri).2 k hk with ht | hex
  · simp [hfalse] at ht
  · exact hex

private def rFinset (ri : Nat) : Finset (Fin 10) :=
  Finset.univ.filter (fun k : Fin 10 => (getRBool ri).get k.1 = true)

private lemma mem_rFinset {ri : Nat} {k : Fin 10} :
    k ∈ rFinset ri ↔ (getRBool ri).get k.1 = true := by
  simp [rFinset]

private lemma rFinset_card {ri : Nat} (hri : ri < 210) : (rFinset ri).card = 4 := by
  have hc := getRBool_count hri
  rw [B10.count_eq_sum, ← Fin.sum_univ_eq_sum_range] at hc
  rw [rFinset, Finset.card_filter]
  exact hc

private lemma rFinset_inj {ri₁ ri₂ : Nat} (h1 : ri₁ < 210) (h2 : ri₂ < 210)
    (heq : rFinset ri₁ = rFinset ri₂) : ri₁ = ri₂ := by
  have hrb : getRBool ri₁ = getRBool ri₂ := by
    apply B10.ext
    intro j hj
    have hm : (⟨j, hj⟩ : Fin 10) ∈ rFinset ri₁ ↔ (⟨j, hj⟩ : Fin 10) ∈ rFinset ri₂ := by rw [heq]
    simp only [mem_rFinset] at hm
    cases h_1 : (getRBool ri₁).get j <;> cases h_2 : (getRBool ri₂).get j <;> simp_all
  have hidx := congrArg (fun b => getRIdx b.toNat) hrb
  rw [getRIdx_getRBool h1, getRIdx_getRBool h2] at hidx
  exact hidx

private lemma rFinset_zero :
    rFinset 0 = Finset.univ.filter (fun k : Fin 10 => k.1 < 4) := by
  ext k
  rw [mem_rFinset, getRBool_iff_getRSet (by omega) k.2, getRSet_zero]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases k <;> decide

private lemma exists_ri_of_card4 {R : Finset (Fin 10)} (hR : R.card = 4) :
    ∃ ri < 210, rFinset ri = R := by
  let rb : B10 :=
    ⟨decide ((0 : Fin 10) ∈ R), decide ((1 : Fin 10) ∈ R), decide ((2 : Fin 10) ∈ R),
     decide ((3 : Fin 10) ∈ R), decide ((4 : Fin 10) ∈ R), decide ((5 : Fin 10) ∈ R),
     decide ((6 : Fin 10) ∈ R), decide ((7 : Fin 10) ∈ R), decide ((8 : Fin 10) ∈ R),
     decide ((9 : Fin 10) ∈ R)⟩
  have hrb_get : ∀ k : Fin 10, rb.get k.1 = decide (k ∈ R) := by
    intro k; fin_cases k <;> rfl
  have hcnt : rb.count = 4 := by
    rw [B10.count_eq_sum, ← Fin.sum_univ_eq_sum_range]
    have hsum : (∑ i : Fin 10, if rb.get i.1 then 1 else 0) =
        ∑ i : Fin 10, if i ∈ R then 1 else 0 := by
      apply Finset.sum_congr rfl; intro i _
      rw [hrb_get i]
      by_cases hi : i ∈ R <;> simp [hi]
    rw [hsum, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hR]
  obtain ⟨hri, hrb_eq⟩ := getRBool_getRIdx hcnt
  refine ⟨getRIdx rb.toNat, hri, ?_⟩
  ext k
  rw [mem_rFinset, hrb_eq, hrb_get k]
  simp

private def rFunOfRi (ri : Nat) (hri : ri < 210) : Fin 4 ↪ Fin 10 where
  toFun i := ⟨(getRSet ri)[i.1]!, getRSet_lt10 hri i.2⟩
  inj' a b hab := by
    have hv : (getRSet ri)[a.1]! = (getRSet ri)[b.1]! := congrArg Fin.val hab
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · have := getRSet_strictMono hri a.2 b.2 hlt; omega
    · exact Fin.ext heq
    · have := getRSet_strictMono hri b.2 a.2 hgt; omega

private lemma rFunOfRi_image (ri : Nat) (hri : ri < 210) :
    Finset.univ.image (rFunOfRi ri hri) = rFinset ri := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
    rw [mem_rFinset]
    change (getRBool ri).get (getRSet ri)[i.1]! = true
    rw [getRBool_iff_getRSet hri (getRSet_lt10 hri i.2)]
    have hlen := getRSet_len hri
    have hget : (getRSet ri)[i.1]! = (getRSet ri)[i.1]'(by omega) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    change (getRSet ri).elem (getRSet ri)[i.1]! = true
    rw [hget, List.elem_eq_mem, decide_eq_true_eq]
    exact List.getElem_mem _
  · rw [Finset.card_image_of_injective _ (rFunOfRi ri hri).injective, Finset.card_univ,
      Fintype.card_fin, rFinset_card hri]

private def bFunOfRi (ri : Nat) (hri : ri < 210) : Fin 6 ↪ Fin 10 where
  toFun u := ⟨((getRBool ri).bList).get u.1, bList_lt10 hri u.2⟩
  inj' a b hab := by
    have hv : ((getRBool ri).bList).get a.1 = ((getRBool ri).bList).get b.1 := congrArg Fin.val hab
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · have := bList_strictMono hri a.2 b.2 hlt; omega
    · exact Fin.ext heq
    · have := bList_strictMono hri b.2 a.2 hgt; omega

private lemma bFunOfRi_image (ri : Nat) (hri : ri < 210) :
    Finset.univ.image (bFunOfRi ri hri) = Finset.univ \ rFinset ri := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff, mem_rFinset]
  constructor
  · rintro ⟨u, rfl⟩
    intro htrue
    have hf := bList_not_mem hri u.2
    change (getRBool ri).get ((getRBool ri).bList.get u.1) = true at htrue
    rw [hf] at htrue; exact Bool.noConfusion htrue
  · intro hnot
    have hf : (getRBool ri).get k.1 = false := Bool.eq_false_iff.mpr hnot
    obtain ⟨u, hu, hu_eq⟩ := bList_surj hri k.2 hf
    exact ⟨⟨u, hu⟩, Fin.ext hu_eq⟩

private def g4Part (g : G4) (i : Fin 4) : G15 :=
  match i with
  | ⟨0, _⟩ => g.g0
  | ⟨1, _⟩ => g.g1
  | ⟨2, _⟩ => g.g2
  | ⟨3, _⟩ => g.g3

private lemma g4Part_sum_vc (g : G4) :
    (∑ i : Fin 4, (g4Part g i).vc) = g.vcSum := by
  simp only [Fin.sum_univ_four, g4Part, G4.vcSum]

private lemma g15_toNat_lt (x : G15) : x.toNat < 32768 := by
  simp only [G15.toNat]
  have h0 : (if x.b0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h1 : (if x.b1 then 2 else 0) ≤ 2 := by split_ifs <;> omega
  have h2 : (if x.b2 then 4 else 0) ≤ 4 := by split_ifs <;> omega
  have h3 : (if x.b3 then 8 else 0) ≤ 8 := by split_ifs <;> omega
  have h4 : (if x.b4 then 16 else 0) ≤ 16 := by split_ifs <;> omega
  have h5 : (if x.b5 then 32 else 0) ≤ 32 := by split_ifs <;> omega
  have h6 : (if x.b6 then 64 else 0) ≤ 64 := by split_ifs <;> omega
  have h7 : (if x.b7 then 128 else 0) ≤ 128 := by split_ifs <;> omega
  have h8 : (if x.b8 then 256 else 0) ≤ 256 := by split_ifs <;> omega
  have h9 : (if x.b9 then 512 else 0) ≤ 512 := by split_ifs <;> omega
  have h10 : (if x.b10 then 1024 else 0) ≤ 1024 := by split_ifs <;> omega
  have h11 : (if x.b11 then 2048 else 0) ≤ 2048 := by split_ifs <;> omega
  have h12 : (if x.b12 then 4096 else 0) ≤ 4096 := by split_ifs <;> omega
  have h13 : (if x.b13 then 8192 else 0) ≤ 8192 := by split_ifs <;> omega
  have h14 : (if x.b14 then 16384 else 0) ≤ 16384 := by split_ifs <;> omega
  omega

private lemma mod32768_div_pow_mod2 (a r : Nat) (hr : r < 15) :
    ((a % 32768) / 2 ^ r) % 2 = (a / 2 ^ r) % 2 := by
  have hp : (32768 : Nat) = 2 ^ r * 2 ^ (15 - r) := by
    rw [← pow_add, show r + (15 - r) = 15 by omega]; norm_num
  have h2 : 2 ^ (15 - r) = 2 * 2 ^ (14 - r) := by
    rw [show 15 - r = 1 + (14 - r) by omega, pow_add, pow_one]
  rw [hp, Nat.mod_mul_right_div_self, h2, Nat.mod_mul_right_mod]

private lemma M210_ofNat_get (m : Nat) {ri : Nat} (hri : ri < 210) :
    (M210.ofNat m).get ri = decide ((m / 2 ^ ri) % 2 = 1) := by
  have hr : ri % 15 < 15 := Nat.mod_lt _ (by omega)
  have hdiv_pow : ∀ (q : Nat), (m / 32768 ^ q / 2 ^ (ri % 15)) % 2 = (m / 2 ^ (15 * q + ri % 15)) % 2 := by
    intro q
    rw [Nat.div_div_eq_div_mul]
    have h32 : (32768 : Nat) ^ q = 2 ^ (15 * q) := by
      rw [show (32768 : Nat) = 2 ^ 15 by norm_num, ← pow_mul]
    rw [h32, ← pow_add]
  have hbit_eq : ∀ q : Nat, q < 13 →
      (G15.ofNat ((m / 32768 ^ q) % 32768)).get (ri % 15) =
        decide ((m / 2 ^ (15 * q + ri % 15)) % 2 = 1) := by
    intro q _
    rw [G15.ofNat_get _ hr]
    simp only [bitAt, pow2_eq_two_pow hr, mod32768_div_pow_mod2 _ _ hr, hdiv_pow q]
    by_cases h1 : (m / 2 ^ (15 * q + ri % 15)) % 2 = 1 <;> simp [h1]
  have hbit_13 : (G15.ofNat (m / 32768 ^ 13)).get (ri % 15) =
      decide ((m / 2 ^ (15 * 13 + ri % 15)) % 2 = 1) := by
    rw [G15.ofNat_get _ hr]
    simp only [bitAt, pow2_eq_two_pow hr, hdiv_pow 13]
    by_cases h1 : (m / 2 ^ (15 * 13 + ri % 15)) % 2 = 1 <;> simp [h1]
  have h32_1 : m / 32768 = m / 32768 ^ 1 := by simp
  have h32_2 : m / 32768 / 32768 = m / 32768 ^ 2 := by rw [Nat.div_div_eq_div_mul]; norm_num
  have h32_3 : m / 32768 / 32768 / 32768 = m / 32768 ^ 3 := by rw [h32_2, Nat.div_div_eq_div_mul]; norm_num
  have h32_4 : m / 32768 / 32768 / 32768 / 32768 = m / 32768 ^ 4 := by rw [h32_3, Nat.div_div_eq_div_mul]; norm_num
  have h32_5 : m / 32768 / 32768 / 32768 / 32768 / 32768 = m / 32768 ^ 5 := by rw [h32_4, Nat.div_div_eq_div_mul]; norm_num
  have h32_6 : m / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 = m / 32768 ^ 6 := by rw [h32_5, Nat.div_div_eq_div_mul]; norm_num
  have h32_7 : m / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 = m / 32768 ^ 7 := by rw [h32_6, Nat.div_div_eq_div_mul]; norm_num
  have h32_8 : m / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 = m / 32768 ^ 8 := by rw [h32_7, Nat.div_div_eq_div_mul]; norm_num
  have h32_9 : m / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 = m / 32768 ^ 9 := by rw [h32_8, Nat.div_div_eq_div_mul]; norm_num
  have h32_10 : m / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 = m / 32768 ^ 10 := by rw [h32_9, Nat.div_div_eq_div_mul]; norm_num
  have h32_11 : m / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 = m / 32768 ^ 11 := by rw [h32_10, Nat.div_div_eq_div_mul]; norm_num
  have h32_12 : m / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 = m / 32768 ^ 12 := by rw [h32_11, Nat.div_div_eq_div_mul]; norm_num
  have h32_13 : m / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 / 32768 = m / 32768 ^ 13 := by rw [h32_12, Nat.div_div_eq_div_mul]; norm_num
  simp only [M210.get, M210.ofNat]
  rcases (by omega : ri / 15 = 0 ∨ ri / 15 = 1 ∨ ri / 15 = 2 ∨ ri / 15 = 3 ∨ ri / 15 = 4 ∨
    ri / 15 = 5 ∨ ri / 15 = 6 ∨ ri / 15 = 7 ∨ ri / 15 = 8 ∨ ri / 15 = 9 ∨ ri / 15 = 10 ∨
    ri / 15 = 11 ∨ ri / 15 = 12 ∨ ri / 15 = 13) with
    hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq <;>
  · simp only [hq]
    try rw [show m % 32768 = (m / 32768 ^ 0) % 32768 by simp, hbit_eq 0 (by omega)]
    try rw [h32_1, hbit_eq 1 (by omega)]
    try rw [h32_2, hbit_eq 2 (by omega)]
    try rw [h32_3, hbit_eq 3 (by omega)]
    try rw [h32_4, hbit_eq 4 (by omega)]
    try rw [h32_5, hbit_eq 5 (by omega)]
    try rw [h32_6, hbit_eq 6 (by omega)]
    try rw [h32_7, hbit_eq 7 (by omega)]
    try rw [h32_8, hbit_eq 8 (by omega)]
    try rw [h32_9, hbit_eq 9 (by omega)]
    try rw [h32_10, hbit_eq 10 (by omega)]
    try rw [h32_11, hbit_eq 11 (by omega)]
    try rw [h32_12, hbit_eq 12 (by omega)]
    try rw [h32_13, hbit_13]
    exact congrArg (fun k => decide ((m / 2 ^ k) % 2 = 1)) (by omega)

private lemma sum_two_pow_lt (r : Nat) : (∑ x ∈ Finset.range r, 2 ^ x) < 2 ^ r := by
  induction r with
  | zero => simp
  | succ r' ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

private lemma sum_two_pow_bit {S : Finset Nat} {r : Nat} :
    ((∑ x ∈ S, 2 ^ x) / 2 ^ r) % 2 = 1 ↔ r ∈ S := by
  let Slt := S.filter (· < r)
  let Seq := S.filter (· = r)
  let Sgt := S.filter (r < ·)
  have hpart1 : Slt ∪ Seq = S.filter (· ≤ r) := by
    ext x; simp only [Slt, Seq, Finset.mem_union, Finset.mem_filter]
    by_cases hx : x ∈ S
    · simp [hx]; omega
    · simp [hx]
  have hdisj1 : Disjoint Slt Seq := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Slt, Seq, Finset.mem_filter] at hx1 hx2; omega
  have hpart2 : S.filter (· ≤ r) ∪ Sgt = S := by
    ext x; simp only [Sgt, Finset.mem_union, Finset.mem_filter]
    by_cases hx : x ∈ S
    · simp [hx]; omega
    · simp [hx]
  have hdisj2 : Disjoint (S.filter (· ≤ r)) Sgt := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Sgt, Finset.mem_filter] at hx1 hx2; omega
  have hsum_split : (∑ x ∈ S, 2 ^ x) =
      (∑ x ∈ Slt, 2 ^ x) + (∑ x ∈ Seq, 2 ^ x) + (∑ x ∈ Sgt, 2 ^ x) := by
    rw [← hpart2, Finset.sum_union hdisj2, ← hpart1, Finset.sum_union hdisj1]
  have hlt_bnd : (∑ x ∈ Slt, 2 ^ x) < 2 ^ r := by
    have hsub : Slt ⊆ Finset.range r := fun x hx =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    exact (Finset.sum_le_sum_of_subset hsub).trans_lt (sum_two_pow_lt r)
  have hgt_div : 2 ^ (r + 1) ∣ ∑ x ∈ Sgt, 2 ^ x := by
    apply Finset.dvd_sum
    intro x hx
    have hrx : r + 1 ≤ x := (Finset.mem_filter.mp hx).2
    exact Nat.pow_dvd_pow 2 hrx
  rcases hgt_div with ⟨q, hq⟩
  have hq' : (∑ x ∈ Sgt, 2 ^ x) = 2 ^ r * (2 * q) := by
    rw [hq, pow_succ]; ring
  have heq_sum : (∑ x ∈ Seq, 2 ^ x) = if r ∈ S then 2 ^ r else 0 := by
    by_cases hr : r ∈ S
    · have : Seq = {r} := by
        ext x; simp only [Seq, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hr, h⟩⟩
      rw [this, Finset.sum_singleton, if_pos hr]
    · have : Seq = ∅ := by
        ext x; simp only [Seq, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hx, rfl⟩; exact hr hx
      rw [this, Finset.sum_empty, if_neg hr]
  rw [hsum_split, heq_sum, hq']
  have hpow_pos : 0 < 2 ^ r := Nat.pow_pos (by norm_num)
  by_cases hr : r ∈ S
  · rw [if_pos hr]
    have hrew : (∑ x ∈ Slt, 2 ^ x) + 2 ^ r + 2 ^ r * (2 * q) =
        (∑ x ∈ Slt, 2 ^ x) + 2 ^ r * (1 + 2 * q) := by ring
    rw [hrew, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hlt_bnd, zero_add]
    simp only [hr, iff_true]
    omega
  · rw [if_neg hr, add_zero, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hlt_bnd, zero_add]
    simp only [hr, iff_false]
    omega

private lemma foldl_add_pow2 (l : List Nat) (init : Nat) :
    l.foldl (fun acc ri => acc + 2 ^ ri) init = init + (l.map (2 ^ ·)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a r ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma listMaskNat_bit {l : List Nat} (hnodup : l.Nodup) {ri : Nat} :
    (listMaskNat l / 2 ^ ri) % 2 = 1 ↔ ri ∈ l := by
  rw [listMaskNat, foldl_add_pow2, zero_add]
  have hsum : (l.map (2 ^ ·)).sum = ∑ x ∈ l.toFinset, 2 ^ x := by
    rw [← List.sum_toFinset _ hnodup]
  rw [hsum, sum_two_pow_bit, List.mem_toFinset]

private lemma getClassM210_spec {cid : Nat} (hcid : cid < 812) {ri : Nat} (hri : ri < 210) :
    (getClassM210 cid).get ri = true ↔ ri ∈ getClassList cid := by
  have hmeta := classes_meta_ok cid hcid
  simp only [Bool.and_eq_true, beq_iff_eq] at hmeta
  rcases hmeta with ⟨⟨⟨⟨_, _⟩, herase⟩, _⟩, hmask⟩
  have hnodup : (getClassList cid).Nodup := by
    have hb := bridge_data_ok
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at hb
    rw [List.nodup_iff_count_le_one]
    intro x
    by_cases hx : x ∈ getClassList cid
    · have hc := hb.2 cid hcid x hx
      omega
    · rw [List.count_eq_zero.mpr hx]; omega
  rw [getClassM210, M210_ofNat_get _ hri, decide_eq_true_eq, hmask, listMaskNat_bit hnodup]

private lemma vec64_ofList_go_unchanged {α : Type} [Inhabited α] (l : List α) (i : Nat)
    (acc : Vec64 α) (hi : i + l.length ≤ 64) {m : Nat} (hm : m < i) :
    (Vec64.ofList.go i l acc).get m = acc.get m := by
  induction l generalizing i acc with
  | nil => rfl
  | cons a r ih =>
    simp only [Vec64.ofList.go, List.length_cons] at hi ⊢
    rw [ih (i + 1) (acc.set i a) (by omega) (by omega), Vec64.get_set_ne _ (by omega) (by omega) (by omega)]

private lemma vec64_ofList_get {α : Type} [Inhabited α] (xs : List α) (hxs : xs.length ≤ 64)
    {k : Nat} (hk : k < xs.length) :
    (Vec64.ofList xs).get k = xs[k] := by
  have key : ∀ (l : List α) (i : Nat) (acc : Vec64 α), i + l.length ≤ 64 →
      ∀ j (hj : j < l.length), (Vec64.ofList.go i l acc).get (i + j) = l[j] := by
    intro l
    induction l with
    | nil => intro i acc _ j hj; simp at hj
    | cons a r ih =>
      intro i acc hi j hj
      simp only [Vec64.ofList.go, List.length_cons] at hi ⊢
      cases j with
      | zero =>
        rw [add_zero, vec64_ofList_go_unchanged r (i + 1) (acc.set i a) (by omega) (by omega),
          Vec64.get_set_same _ (by omega)]
        rfl
      | succ j' =>
        rw [show i + (j' + 1) = (i + 1) + j' by omega]
        exact ih (i + 1) (acc.set i a) (by omega) j' (by simpa using hj)
  simpa [Vec64.ofList] using key xs 0 ⟨default,default,default,default,default,default,default,default⟩ (by simpa using hxs) k hk

private def vec64OfFn (f : Nat → Bool) : Vec64 Bool :=
  let mk8 (b : Nat) : Vec8 Bool :=
    ⟨f b, f (b + 1), f (b + 2), f (b + 3), f (b + 4), f (b + 5), f (b + 6), f (b + 7)⟩
  ⟨mk8 0, mk8 8, mk8 16, mk8 24, mk8 32, mk8 40, mk8 48, mk8 56⟩

private lemma vec64OfFn_get (f : Nat → Bool) {i : Nat} (hi : i < 64) :
    (vec64OfFn f).get i = f i := by
  have hr : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨
      i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
  simp only [Vec64.get, vec64OfFn]
  rcases (by omega : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
    i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7) with
    h | h | h | h | h | h | h | h <;>
  rcases hr with hr0 | hr0 | hr0 | hr0 | hr0 | hr0 | hr0 | hr0 <;>
  simp only [h, hr0, Vec8.get] <;>
  exact congrArg f (by omega)

private lemma maskFoldGo_get_true {keep : Vec64 (Vec64 G4)} {S : Vec64 Bool} {j a : Nat} {cur : G4}
    {i : Fin 4} {e : Nat} (he : e < 15)
    (hcur : (g4Part cur i).get e = true)
    (hmem : ∀ a0 < a, S.get a0 = true → a0 ≠ j → (g4Part ((keep.get a0).get j) i).get e = true) :
    (g4Part (maskFoldGo keep S j a cur) i).get e = true := by
  induction a generalizing cur with
  | zero => exact hcur
  | succ a' ih =>
    simp only [maskFoldGo]
    split_ifs with hcond
    · apply ih
      · simp only [Bool.and_eq_true, bne_iff_ne] at hcond
        have ha' := hmem a' (by omega) hcond.1 hcond.2
        have hpart_and : g4Part (G4.and cur ((keep.get a').get j)) i =
            G15.and (g4Part cur i) (g4Part ((keep.get a').get j) i) := by
          fin_cases i <;> rfl
        rw [hpart_and, G15.and_get _ _ he, hcur, ha', Bool.and_true]
      · intro a0 ha0 hS hne; exact hmem a0 (by omega) hS hne
    · apply ih hcur
      intro a0 ha0 hS hne; exact hmem a0 (by omega) hS hne

private lemma g4_sub_part {x y : G4} (h : G4.sub x y) (i : Fin 4) :
    (g4Part x i).sub (g4Part y i) = true := by
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private lemma mkG15_get (rbA : B10) (b1 : Vec8 Nat) (c : Nat) {e : Nat} (he : e < 15) :
    (mkG15 rbA b1 c).get e =
      (rbA.get c || rbA.get (b1.get pairs6[e]!.1) || rbA.get (b1.get pairs6[e]!.2)) := by
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨
    e = 8 ∨ e = 9 ∨ e = 10 ∨ e = 11 ∨ e = 12 ∨ e = 13 ∨ e = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rfl

private lemma g4Part_mkG4 (rbA rbJ : B10) {rj : List Nat} (hrj : rj.length = 4) (i : Fin 4) :
    g4Part (mkG4 rbA rbJ rj) i = mkG15 rbA rbJ.bList rj[i.1]! := by
  rcases rj with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩
  · simp at hrj
  · simp at hrj
  · simp at hrj
  · simp at hrj
  · fin_cases i <;> rfl
  · simp at hrj

/-! ## 2. Color-Permutation Equivariance & Heavy Normalization -/

private lemma isRainbowPath_mapColors {n t l : ℕ} (c : BalancedColoring n 10 t)
    (π : Fin 10 ≃ Fin 10) (p : Fin (l + 1) → Fin n) :
    IsRainbowPath (BalancedColoring.mapColors c π) l p ↔ IsRainbowPath c l p := by
  constructor <;> intro ⟨hinj, hcol⟩ <;> refine ⟨hinj, fun i j hij => ?_⟩
  · exact hcol i j (by dsimp [BalancedColoring.mapColors]; rw [hij])
  · exact hcol i j (π.injective hij)

private lemma pathCols_mapColors {n t l : ℕ} (c : BalancedColoring n 10 t)
    (π : Fin 10 ≃ Fin 10) (p : Fin (l + 1) → Fin n) :
    pathCols (BalancedColoring.mapColors c π) l p = (pathCols c l p).image π := by
  ext col
  simp only [pathCols, Finset.mem_image, Finset.mem_univ, true_and, BalancedColoring.mapColors]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨c', ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩

private lemma pathsUVR_mapColors {n t : ℕ} (c : BalancedColoring n 10 t)
    (π : Fin 10 ≃ Fin 10) (u v : Fin n) (R : Finset (Fin 10)) :
    pathsUVR (BalancedColoring.mapColors c π) 4 u v (R.image π) = pathsUVR c 4 u v R := by
  ext p
  simp only [pathsUVR, Finset.mem_filter, Finset.mem_univ, true_and, isRainbowPath_mapColors,
    pathCols_mapColors]
  rw [Finset.image_inj π.injective]

private def heavyFin {n t : ℕ} (c : BalancedColoring n 10 t) (tVal : ℕ) (u v : Fin n) :
    Finset (Finset (Fin 10)) :=
  (Finset.powersetCard 4 (Finset.univ : Finset (Fin 10))).filter
    (fun R => 144 * tVal ^ 2 < (pathsUVR c 4 u v R).card)

private lemma heavyFin_mapColors {n t : ℕ} (c : BalancedColoring n 10 t)
    (π : Fin 10 ≃ Fin 10) (u v : Fin n) :
    heavyFin (BalancedColoring.mapColors c π) t u v = (heavyFin c t u v).image (Finset.image π) := by
  ext R'
  simp only [heavyFin, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
  constructor
  · rintro ⟨⟨_, hR'4⟩, hgt⟩
    let R := R'.image π.symm
    have hR_img : R.image π = R' := by
      ext x; simp [R]
    refine ⟨R, ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, hR_img⟩
    · rw [Finset.card_image_of_injective _ π.symm.injective, hR'4]
    · rw [← hR_img, pathsUVR_mapColors] at hgt; exact hgt
  · rintro ⟨R, ⟨⟨_, hR4⟩, hgt⟩, rfl⟩
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ π.injective, hR4]
    · rw [pathsUVR_mapColors]; exact hgt

private lemma heavyFin_card_mapColors {n t : ℕ} (c : BalancedColoring n 10 t)
    (π : Fin 10 ≃ Fin 10) (u v : Fin n) :
    (heavyFin (BalancedColoring.mapColors c π) t u v).card = (heavyFin c t u v).card := by
  rw [heavyFin_mapColors, Finset.card_image_of_injective]
  intro A B hAB
  ext x
  have hmem : ∀ S : Finset (Fin 10), x ∈ S ↔ π x ∈ S.image π := fun S =>
    ⟨fun h => Finset.mem_image_of_mem _ h,
     fun h => by rcases Finset.mem_image.mp h with ⟨y, hy, hyx⟩; exact π.injective hyx ▸ hy⟩
  rw [hmem A, hmem B, hAB]

private lemma heavyFin_no_universal_mapColors {n t : ℕ} (c : BalancedColoring n 10 t)
    (π : Fin 10 ≃ Fin 10) (u v : Fin n)
    (hno : ∀ c₀ : Fin 10, ¬ ∀ R ∈ heavyFin c t u v, c₀ ∈ R) :
    ∀ c₀ : Fin 10, ¬ ∀ R ∈ heavyFin (BalancedColoring.mapColors c π) t u v, c₀ ∈ R := by
  intro c₀ huni
  apply hno (π.symm c₀)
  intro R hR
  have hR' : R.image π ∈ heavyFin (BalancedColoring.mapColors c π) t u v := by
    rw [heavyFin_mapColors]; exact Finset.mem_image_of_mem _ hR
  have hc0 := huni _ hR'
  rcases Finset.mem_image.mp hc0 with ⟨y, hy, hyc⟩
  rw [← hyc, Equiv.symm_apply_apply]; exact hy

private lemma equiv_normalize_R0 (R₀ : Finset (Fin 10)) (hR0 : R₀.card = 4) :
    ∃ π : Fin 10 ≃ Fin 10,
      R₀.image π = Finset.univ.filter (fun k : Fin 10 => k.1 < 4) := by
  let B := Finset.univ \ R₀
  have hB : B.card = 6 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hR0]
  let isoR : Fin 4 ≃o R₀ := R₀.orderIsoOfFin hR0
  let isoB : Fin 6 ≃o B := B.orderIsoOfFin hB
  let g : Fin 10 → Fin 10 := fun i =>
    if hi : i.1 < 4 then (isoR ⟨i.1, hi⟩).1
    else (isoB ⟨i.1 - 4, by omega⟩).1
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.1 < 4 <;> by_cases hb : b.1 < 4
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have heq := isoR.injective (Subtype.ext hab)
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · have haR : g a ∈ R₀ := by simp only [g, ha, ↓reduceDIte]; exact (isoR ⟨a.1, ha⟩).2
      have hbB : g b ∈ B := by simp only [g, hb, ↓reduceDIte]; exact (isoB ⟨b.1 - 4, by omega⟩).2
      rw [hab] at haR
      exact absurd haR (Finset.mem_sdiff.mp hbB).2
    · have haB : g a ∈ B := by simp only [g, ha, ↓reduceDIte]; exact (isoB ⟨a.1 - 4, by omega⟩).2
      have hbR : g b ∈ R₀ := by simp only [g, hb, ↓reduceDIte]; exact (isoR ⟨b.1, hb⟩).2
      rw [hab] at haB
      exact absurd hbR (Finset.mem_sdiff.mp haB).2
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have heq := isoB.injective (Subtype.ext hab)
      have hval := congrArg Fin.val heq
      dsimp at hval
      exact Fin.ext (by omega)
  let e : Fin 10 ≃ Fin 10 :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
  refine ⟨e.symm, ?_⟩
  ext k
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_contra hge
    have hx_eq : x = e (e.symm x) := (e.apply_symm_apply x).symm
    have heB : e (e.symm x) ∈ B := by
      change g (e.symm x) ∈ B
      simp only [g, show ¬ (e.symm x).1 < 4 from hge, ↓reduceDIte]
      exact (isoB _).2
    rw [← hx_eq] at heB
    exact (Finset.mem_sdiff.mp heB).2 hx
  · intro hk4
    refine ⟨e k, ?_, e.symm_apply_apply k⟩
    change g k ∈ R₀
    simp only [g, hk4, ↓reduceDIte]
    exact (isoR _).2

private def heavyToM210 (Heavy : Finset (Finset (Fin 10))) : M210 :=
  M210.ofFn (fun ri => decide (ri < 210 ∧ rFinset ri ∈ Heavy))

private lemma heavyToM210_get (Heavy : Finset (Finset (Fin 10))) {ri : Nat} (hri : ri < 210) :
    (heavyToM210 Heavy).get ri = true ↔ rFinset ri ∈ Heavy := by
  rw [heavyToM210, M210.ofFn_get _ hri, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hri, h⟩⟩

private lemma heavyToM210_pop {Heavy : Finset (Finset (Fin 10))}
    (hH : ∀ R ∈ Heavy, R.card = 4) :
    (heavyToM210 Heavy).pop = Heavy.card := by
  rw [M210.pop_eq_sum, ← Fin.sum_univ_eq_sum_range]
  have h1 : (∑ ri : Fin 210, if (heavyToM210 Heavy).get ri.1 then 1 else 0) =
      (Finset.univ.filter (fun ri : Fin 210 => rFinset ri.1 ∈ Heavy)).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl; intro ri _
    by_cases hm : rFinset ri.1 ∈ Heavy
    · have hgt : (heavyToM210 Heavy).get ri.1 = true := (heavyToM210_get Heavy ri.2).mpr hm
      simp [hgt, hm]
    · have hgf : (heavyToM210 Heavy).get ri.1 = false :=
        Bool.eq_false_iff.mpr (fun ht => hm ((heavyToM210_get Heavy ri.2).mp ht))
      simp [hgf, hm]
  rw [h1]
  have himg : (Finset.univ.filter (fun ri : Fin 210 => rFinset ri.1 ∈ Heavy)).image
      (fun ri : Fin 210 => rFinset ri.1) = Heavy := by
    ext R
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ri, hmem, rfl⟩; exact hmem
    · intro hR
      obtain ⟨ri, hri, hreq⟩ := exists_ri_of_card4 (hH R hR)
      exact ⟨⟨ri, hri⟩, hreq ▸ hR, hreq⟩
  conv_rhs => rw [← himg]
  rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (rFinset_inj a.2 b.2 hab))]

private noncomputable def permColorEquiv (p4 p6 : Nat) (hp4 : isPerm4 p4 = true) (hp6 : isPerm6 p6 = true) :
    Fin 10 ≃ Fin 10 where
  toFun k :=
    if h : k.1 < 4 then ⟨(decPerm4 p4).get k.1, by have := isPerm4_lt hp4 h; omega⟩
    else ⟨4 + (decPerm6 p6).get (k.1 - 4), by have := isPerm6_lt hp6 (by omega : k.1 - 4 < 6); omega⟩
  invFun j :=
    let inv4 := invPerm4 p4 hp4
    let inv6 := invPerm6 p6 hp6
    if h : j.1 < 4 then
      ⟨(decPerm4 inv4).get j.1, by
        dsimp only [inv4]; exact Nat.lt_trans (isPerm4_lt (invPerm4_isPerm4 p4 hp4) h) (by omega)⟩
    else
      ⟨4 + (decPerm6 inv6).get (j.1 - 4), by
        dsimp only [inv6]
        have := isPerm6_lt (invPerm6_isPerm6 p6 hp6) (by omega : j.1 - 4 < 6)
        omega⟩
  left_inv k := by
    by_cases hk4 : k.1 < 4
    · have hlt : (decPerm4 p4).get k.1 < 4 := isPerm4_lt hp4 hk4
      simp only [hk4, hlt, ↓reduceDIte]
      exact Fin.ext (invPerm4_left hp4 hk4)
    · have hk6 : k.1 - 4 < 6 := by omega
      have hge : ¬ 4 + (decPerm6 p6).get (k.1 - 4) < 4 := by omega
      simp only [hk4, hge, ↓reduceDIte]
      have hsub : 4 + (decPerm6 p6).get (k.1 - 4) - 4 = (decPerm6 p6).get (k.1 - 4) := by omega
      refine Fin.ext ?_
      dsimp only
      rw [hsub, invPerm6_left hp6 hk6]
      omega
  right_inv j := by
    by_cases hj4 : j.1 < 4
    · have hlt : (decPerm4 (invPerm4 p4 hp4)).get j.1 < 4 :=
        isPerm4_lt (invPerm4_isPerm4 p4 hp4) hj4
      simp only [hj4, hlt, ↓reduceDIte]
      exact Fin.ext (invPerm4_right hp4 hj4)
    · have hj6 : j.1 - 4 < 6 := by omega
      have hge : ¬ 4 + (decPerm6 (invPerm6 p6 hp6)).get (j.1 - 4) < 4 := by omega
      simp only [hj4, hge, ↓reduceDIte]
      have hsub : 4 + (decPerm6 (invPerm6 p6 hp6)).get (j.1 - 4) - 4 =
          (decPerm6 (invPerm6 p6 hp6)).get (j.1 - 4) := by omega
      refine Fin.ext ?_
      dsimp only
      rw [hsub, invPerm6_right hp6 hj6]
      omega

private lemma permM210_heavyToM210 (p4 p6 : Nat) (hp4 : isPerm4 p4 = true)
    (hp6 : isPerm6 p6 = true) (Heavy : Finset (Finset (Fin 10))) :
    ∀ ri' < 210,
      (permM210 hp4 hp6 (heavyToM210 Heavy)).get ri' = true ↔
        rFinset ri' ∈ Heavy.image (Finset.image (permColorEquiv p4 p6 hp4 hp6)) := by
  intro ri' hri'
  let π := permColorEquiv p4 p6 hp4 hp6
  let inv4 := invPerm4 p4 hp4; have hinv4 := invPerm4_isPerm4 p4 hp4
  let inv6 := invPerm6 p6 hp6; have hinv6 := invPerm6_isPerm6 p6 hp6
  let rb := permB10 (decPerm4 inv4) (decPerm6 inv6) (getRBool ri')
  obtain ⟨hri, hrb⟩ := getRBool_getRIdx (by rw [permB10_count hinv4 hinv6, getRBool_count hri'])
  rw [permM210, M210.ofFn_get _ hri']
  change (heavyToM210 Heavy).get (getRIdx rb.toNat) = true ↔ _
  rw [heavyToM210_get Heavy hri]
  have hreq : rFinset (getRIdx rb.toNat) = (rFinset ri').image π.symm := by
    ext k
    rw [mem_rFinset, hrb]
    simp only [Finset.mem_image, mem_rFinset]
    constructor
    · intro hbk
      refine ⟨π k, ?_, π.symm_apply_apply k⟩
      have hget : rb.get k.1 = (getRBool ri').get (π k).1 := by
        rw [show rb = permB10 (decPerm4 inv4) (decPerm6 inv6) (getRBool ri') from rfl,
          permB10_get hinv4 hinv6 _ k.2]
        by_cases hk4 : k.1 < 4
        · have h1 : (decPerm4 (invPerm4 inv4 hinv4)).get k.1 = (decPerm4 p4).get k.1 := by
            apply isPerm4_inj hinv4 (isPerm4_lt (invPerm4_isPerm4 inv4 hinv4) hk4) (isPerm4_lt hp4 hk4)
            rw [invPerm4_right hinv4 hk4, invPerm4_left hp4 hk4]
          dsimp only [inv4] at h1
          simp only [π, permColorEquiv, Equiv.coe_fn_mk, hk4, ↓reduceDIte, ↓reduceIte]
          rw [h1]
        · have hk6 : k.1 - 4 < 6 := by omega
          have h1 : (decPerm6 (invPerm6 inv6 hinv6)).get (k.1 - 4) = (decPerm6 p6).get (k.1 - 4) := by
            apply isPerm6_inj hinv6 (isPerm6_lt (invPerm6_isPerm6 inv6 hinv6) hk6) (isPerm6_lt hp6 hk6)
            rw [invPerm6_right hinv6 hk6, invPerm6_left hp6 hk6]
          dsimp only [inv6] at h1
          simp only [π, permColorEquiv, Equiv.coe_fn_mk, hk4, ↓reduceDIte, ↓reduceIte]
          rw [h1]
      rw [← hget]; exact hbk
    · rintro ⟨j, hj, rfl⟩
      rw [permB10_get hinv4 hinv6 _ (π.symm j).2]
      have hpi : π (π.symm j) = j := π.apply_symm_apply j
      by_cases hk4 : (π.symm j).1 < 4
      · have h1 : (decPerm4 (invPerm4 inv4 hinv4)).get (π.symm j).1 = (decPerm4 p4).get (π.symm j).1 := by
          apply isPerm4_inj hinv4 (isPerm4_lt (invPerm4_isPerm4 inv4 hinv4) hk4) (isPerm4_lt hp4 hk4)
          rw [invPerm4_right hinv4 hk4, invPerm4_left hp4 hk4]
        dsimp only [inv4] at h1
        rw [if_pos hk4, h1]
        have hj_eq : (decPerm4 p4).get (π.symm j).1 = j.1 := by
          have := congrArg Fin.val hpi
          have hval : π (π.symm j) =
              if h : (π.symm j).1 < 4 then ⟨(decPerm4 p4).get (π.symm j).1, by have := isPerm4_lt hp4 h; omega⟩
              else ⟨4 + (decPerm6 p6).get ((π.symm j).1 - 4), by have := isPerm6_lt hp6 (by omega : (π.symm j).1 - 4 < 6); omega⟩ := rfl
          rw [hval, dif_pos hk4] at this
          exact this
        rw [hj_eq]; exact hj
      · have hk6 : (π.symm j).1 - 4 < 6 := by omega
        have h2 : (decPerm6 (invPerm6 inv6 hinv6)).get ((π.symm j).1 - 4) = (decPerm6 p6).get ((π.symm j).1 - 4) := by
          apply isPerm6_inj hinv6 (isPerm6_lt (invPerm6_isPerm6 inv6 hinv6) hk6) (isPerm6_lt hp6 hk6)
          rw [invPerm6_right hinv6 hk6, invPerm6_left hp6 hk6]
        dsimp only [inv6] at h2
        rw [if_neg hk4, h2]
        have hj_eq : 4 + (decPerm6 p6).get ((π.symm j).1 - 4) = j.1 := by
          have := congrArg Fin.val hpi
          have hval : π (π.symm j) =
              if h : (π.symm j).1 < 4 then ⟨(decPerm4 p4).get (π.symm j).1, by have := isPerm4_lt hp4 h; omega⟩
              else ⟨4 + (decPerm6 p6).get ((π.symm j).1 - 4), by have := isPerm6_lt hp6 (by omega : (π.symm j).1 - 4 < 6); omega⟩ := rfl
          rw [hval, dif_neg hk4] at this
          exact this
        rw [hj_eq]; exact hj
  rw [hreq]
  constructor
  · intro hm
    refine Finset.mem_image.mpr ⟨(rFinset ri').image π.symm, hm, ?_⟩
    ext x; simp [π]
  · rw [Finset.mem_image]
    rintro ⟨R, hR, hReq⟩
    have : R = (rFinset ri').image π.symm := by
      rw [← hReq]; ext x; simp [π]
    rw [← this]; exact hR

private def mkG15Fn (f : Nat → Bool) : G15 :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14⟩

private lemma mkG15Fn_get (f : Nat → Bool) {e : Nat} (he : e < 15) :
    (mkG15Fn f).get e = f e := by
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨
    e = 8 ∨ e = 9 ∨ e = 10 ∨ e = 11 ∨ e = 12 ∨ e = 13 ∨ e = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rfl

private def gmOf (H : M210) (i : Fin 4) : Nat :=
  (mkG15Fn (fun e => (List.range 210).all (fun ri =>
    !H.get ri || ((buildAllowTable.get i.1).get e).get ri))).toNat

private lemma gmOf_lt (H : M210) (i : Fin 4) : gmOf H i < 32768 :=
  g15_toNat_lt _

private lemma gmOf_bit (H : M210) (i : Fin 4) {e : Nat} (he : e < 15) :
    bitAt (gmOf H i) e = true ↔
      ∀ ri < 210, H.get ri = true → ((buildAllowTable.get i.1).get e).get ri = true := by
  rw [gmOf, G15.bitAt_toNat _ he, mkG15Fn_get _ he]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h ri hri hH
    rcases h ri hri with hf | ht
    · rw [hH] at hf; exact Bool.noConfusion hf
    · exact ht
  · intro h ri hri
    cases hH : H.get ri
    · left; rfl
    · right; exact h ri hri hH

private lemma heavy_sub_gmaskAllow_gmOf (Heavy : Finset (Finset (Fin 10))) (i : Fin 4) :
    (heavyToM210 Heavy).sub (gmaskAllow buildAllowTable i.1 (gmOf (heavyToM210 Heavy) i)) = true := by
  rw [M210.sub_iff]
  intro ri hri hH
  rw [gmaskAllow_iff buildAllowTable i.1 _ hri]
  intro e he hbit
  exact (gmOf_bit (heavyToM210 Heavy) i he).mp hbit ri hri hH

private lemma heavy_vc_sum_ge_18_gmOf {n t : ℕ} (c : BalancedColoring n 10 t)
    (hn : n = 10 * t + 1) (ht : 11 ≤ t) (hno : ¬ HasRainbow c graphC7)
    {u v : Fin n} (huv : u ≠ v)
    (hr0 : rFinset 0 ∈ heavyFin c t u v) :
    18 ≤ ∑ i : Fin 4, covSize (gmOf (heavyToM210 (heavyFin c t u v)) i) := by
  let H := heavyFin c t u v
  let rFun : Fin 4 ↪ Fin 10 := ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let bFun : Fin 6 ↪ Fin 10 := ⟨fun w => ⟨4 + w.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hrFun : Finset.univ.image rFun = rFinset 0 := by
    rw [rFinset_zero]
    ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, rFun]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun hk => ⟨⟨k.1, hk⟩, rfl⟩⟩
  have hb_val : ∀ w : Fin 6, (bFun w).1 = 4 + w.1 := fun _ => rfl
  have hr_val : ∀ j : Fin 4, (rFun j).1 = j.1 := fun _ => rfl
  have hbFun : Finset.univ.image bFun = Finset.univ \ rFinset 0 := by
    rw [rFinset_zero]
    ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨w, rfl⟩; rw [hb_val]; omega
    · intro hk; exact ⟨⟨k.1 - 4, by omega⟩, Fin.ext (by rw [hb_val]; dsimp only; omega)⟩
  have hr0_d := (Finset.mem_filter.mp hr0).2
  have hHeavy : ∀ R' ∈ H, R'.card = 4 ∧ 144 * t ^ 2 < (pathsUVR c 4 u v R').card := fun R' hR' =>
    ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR').1).2, (Finset.mem_filter.mp hR').2⟩
  refine heavy_vc_sum_ge_18_of_masks c hn ht hno huv (rFinset 0) hr0_d (rFinset_card (by omega))
    H hHeavy rFun hrFun bFun hbFun (gmOf (heavyToM210 H)) (gmOf_lt (heavyToM210 H)) ?_
  intro i e hhit
  rw [gmOf_bit (heavyToM210 H) i e.2]
  intro ri hri hHri
  rw [heavyToM210_get H hri] at hHri
  rw [buildAllowTable_get_spec i.2 e.2 hri]
  rcases hhit (rFinset ri) hHri with h1 | h2 | h3
  · rw [mem_rFinset, hr_val] at h1
    simp [h1]
  · rw [mem_rFinset, hb_val] at h2
    dsimp only at h2
    simp only [List.getElem!_eq_getElem?_getD] at h2
    simp [h2]
  · rw [mem_rFinset, hb_val] at h3
    dsimp only at h3
    simp only [List.getElem!_eq_getElem?_getD] at h3
    simp [h3]

private def sortPerm4 (f : Fin 4 → Nat) :
    { σ : Equiv.Perm (Fin 4) // f (σ 1) ≤ f (σ 0) ∧ f (σ 2) ≤ f (σ 1) ∧ f (σ 3) ≤ f (σ 2) } :=
  let step (a b : Fin 4) (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) :=
    if f (σ a) < f (σ b) then σ * Equiv.swap a b else σ
  let s1 := step 0 1 1
  let s2 := step 2 3 s1
  let s3 := step 0 2 s2
  let s4 := step 1 3 s3
  let s5 := step 1 2 s4
  ⟨s5, by
    have hs1 : f (s1 1) ≤ f (s1 0) := by
      dsimp only [s1, step]; split_ifs
      · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.Perm.one_apply] at *; omega
      · simp only [Equiv.Perm.one_apply] at *; omega
    have hs2 : f (s2 1) ≤ f (s2 0) ∧ f (s2 3) ≤ f (s2 2) := by
      dsimp only [s2, step]; split_ifs
      · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
          Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)] at *
        exact ⟨hs1, by omega⟩
      · exact ⟨hs1, by omega⟩
    have hs3 : f (s3 1) ≤ f (s3 0) ∧ f (s3 2) ≤ f (s3 0) ∧ f (s3 3) ≤ f (s3 0) ∧
        (f (s3 3) ≤ f (s3 2) ∨ f (s3 1) ≤ f (s3 2)) := by
      dsimp only [s3, step]; split_ifs
      · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2),
          Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 2)] at *
        refine ⟨by omega, by omega, by omega, Or.inr hs2.1⟩
      · refine ⟨hs2.1, by omega, by omega, Or.inl hs2.2⟩
    have hs4 : f (s4 1) ≤ f (s4 0) ∧ f (s4 2) ≤ f (s4 0) ∧
        f (s4 3) ≤ f (s4 1) ∧ f (s4 3) ≤ f (s4 2) := by
      dsimp only [s4, step]; split_ifs
      · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3),
          Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3)] at *
        omega
      · omega
    dsimp only [s5, step]; split_ifs
    · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2),
        Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2)] at *
      omega
    · omega⟩

private def extendPerm4Equiv (σ : Equiv.Perm (Fin 4)) : Fin 10 ≃ Fin 10 where
  toFun k := if h : k.1 < 4 then ⟨(σ.symm ⟨k.1, h⟩).1, by omega⟩ else k
  invFun j := if h : j.1 < 4 then ⟨(σ ⟨j.1, h⟩).1, by omega⟩ else j
  left_inv k := by
    by_cases hk : k.1 < 4
    · simp only [hk, ↓reduceDIte, (σ.symm ⟨k.1, hk⟩).2, Fin.eta, Equiv.apply_symm_apply]
    · simp only [hk, ↓reduceDIte]
  right_inv j := by
    by_cases hj : j.1 < 4
    · simp only [hj, ↓reduceDIte, (σ ⟨j.1, hj⟩).2, Fin.eta, Equiv.symm_apply_apply]
    · simp only [hj, ↓reduceDIte]

private lemma gmOf_extendPerm4 {n t : ℕ} (c : BalancedColoring n 10 t)
    (σ : Equiv.Perm (Fin 4)) (u v : Fin n) (i : Fin 4) :
    gmOf (heavyToM210 (heavyFin (BalancedColoring.mapColors c (extendPerm4Equiv σ)) t u v)) i =
      gmOf (heavyToM210 (heavyFin c t u v)) (σ i) := by
  let π := extendPerm4Equiv σ
  have hbit : ∀ e < 15,
      bitAt (gmOf (heavyToM210 (heavyFin (BalancedColoring.mapColors c π) t u v)) i) e =
      bitAt (gmOf (heavyToM210 (heavyFin c t u v)) (σ i)) e := by
    intro e he
    cases hb1 : bitAt (gmOf (heavyToM210 (heavyFin (BalancedColoring.mapColors c π) t u v)) i) e <;>
    cases hb2 : bitAt (gmOf (heavyToM210 (heavyFin c t u v)) (σ i)) e
    · rfl
    · exfalso
      have h2 := (gmOf_bit _ (σ i) he).mp hb2
      have h1 : bitAt (gmOf (heavyToM210 (heavyFin (BalancedColoring.mapColors c π) t u v)) i) e = true := by
        rw [gmOf_bit _ i he]
        intro ri' hri' hH'
        rw [heavyToM210_get _ hri', heavyFin_mapColors] at hH'
        rcases Finset.mem_image.mp hH' with ⟨R, hR, hRimg⟩
        obtain ⟨ri, hri, hri_eq⟩ := exists_ri_of_card4 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).2
        have hH : (heavyToM210 (heavyFin c t u v)).get ri = true :=
          (heavyToM210_get _ hri).mpr (hri_eq ▸ hR)
        have hallow := h2 ri hri hH
        rw [buildAllowTable_get_spec (σ i).2 he hri] at hallow
        rw [buildAllowTable_get_spec i.2 he hri']
        have hmem_iff : ∀ k : Fin 10, (getRBool ri').get k.1 = true ↔ (getRBool ri).get (π.symm k).1 = true := by
          intro k
          rw [← mem_rFinset, ← mem_rFinset, ← hRimg, hri_eq]
          exact ⟨fun hk => by rcases Finset.mem_image.mp hk with ⟨y, hy, rfl⟩; simpa using hy,
                 fun hk => Finset.mem_image.mpr ⟨π.symm k, hk, π.apply_symm_apply k⟩⟩
        have hc_i : π.symm ⟨i.1, by omega⟩ = ⟨(σ i).1, by omega⟩ := by
          simp [π, extendPerm4Equiv]
        have hu1 : π.symm ⟨4 + pairs6[e]!.1, by have := edgeIdx6_pairs6 he; omega⟩ =
            ⟨4 + pairs6[e]!.1, by have := edgeIdx6_pairs6 he; omega⟩ := by
          simp [π, extendPerm4Equiv]
        have hu2 : π.symm ⟨4 + pairs6[e]!.2, by have := edgeIdx6_pairs6 he; omega⟩ =
            ⟨4 + pairs6[e]!.2, by have := edgeIdx6_pairs6 he; omega⟩ := by
          simp [π, extendPerm4Equiv]
        have h0 := hmem_iff ⟨i.1, by omega⟩; rw [hc_i] at h0
        have h1' := hmem_iff ⟨4 + pairs6[e]!.1, by have := edgeIdx6_pairs6 he; omega⟩; rw [hu1] at h1'
        have h2' := hmem_iff ⟨4 + pairs6[e]!.2, by have := edgeIdx6_pairs6 he; omega⟩; rw [hu2] at h2'
        simp only [Bool.or_eq_true] at hallow ⊢
        rcases hallow with (ha | ha) | ha
        · left; left; exact h0.mpr ha
        · left; right; exact h1'.mpr ha
        · right; exact h2'.mpr ha
      rw [hb1] at h1; exact Bool.noConfusion h1
    · exfalso
      have h1 := (gmOf_bit _ i he).mp hb1
      have h2 : bitAt (gmOf (heavyToM210 (heavyFin c t u v)) (σ i)) e = true := by
        rw [gmOf_bit _ (σ i) he]
        intro ri hri hH
        rw [heavyToM210_get _ hri] at hH
        have hR4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hH).1).2
        have hR' : (rFinset ri).image π ∈ heavyFin (BalancedColoring.mapColors c π) t u v := by
          rw [heavyFin_mapColors]; exact Finset.mem_image_of_mem _ hH
        obtain ⟨ri', hri', hri'_eq⟩ := exists_ri_of_card4
          (by rw [Finset.card_image_of_injective _ π.injective, hR4])
        have hH' : (heavyToM210 (heavyFin (BalancedColoring.mapColors c π) t u v)).get ri' = true :=
          (heavyToM210_get _ hri').mpr (hri'_eq ▸ hR')
        have hallow := h1 ri' hri' hH'
        rw [buildAllowTable_get_spec i.2 he hri'] at hallow
        rw [buildAllowTable_get_spec (σ i).2 he hri]
        have hmem_iff : ∀ k : Fin 10, (getRBool ri').get k.1 = true ↔ (getRBool ri).get (π.symm k).1 = true := by
          intro k
          rw [← mem_rFinset, ← mem_rFinset, hri'_eq]
          exact ⟨fun hk => by rcases Finset.mem_image.mp hk with ⟨y, hy, rfl⟩; simpa using hy,
                 fun hk => Finset.mem_image.mpr ⟨π.symm k, hk, π.apply_symm_apply k⟩⟩
        have hc_i : π.symm ⟨i.1, by omega⟩ = ⟨(σ i).1, by omega⟩ := by
          simp [π, extendPerm4Equiv]
        have hu1 : π.symm ⟨4 + pairs6[e]!.1, by have := edgeIdx6_pairs6 he; omega⟩ =
            ⟨4 + pairs6[e]!.1, by have := edgeIdx6_pairs6 he; omega⟩ := by
          simp [π, extendPerm4Equiv]
        have hu2 : π.symm ⟨4 + pairs6[e]!.2, by have := edgeIdx6_pairs6 he; omega⟩ =
            ⟨4 + pairs6[e]!.2, by have := edgeIdx6_pairs6 he; omega⟩ := by
          simp [π, extendPerm4Equiv]
        have h0 := hmem_iff ⟨i.1, by omega⟩; rw [hc_i] at h0
        have h1' := hmem_iff ⟨4 + pairs6[e]!.1, by have := edgeIdx6_pairs6 he; omega⟩; rw [hu1] at h1'
        have h2' := hmem_iff ⟨4 + pairs6[e]!.2, by have := edgeIdx6_pairs6 he; omega⟩; rw [hu2] at h2'
        simp only [Bool.or_eq_true] at hallow ⊢
        rcases hallow with (ha | ha) | ha
        · left; left; exact h0.mp ha
        · left; right; exact h1'.mp ha
        · right; exact h2'.mp ha
      rw [hb2] at h2; exact Bool.noConfusion h2
    · rfl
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
  refine nat_ext 15 _ _ (by rw [show (2 ^ 15 : Nat) = 32768 by norm_num]; exact gmOf_lt _ _)
    (by rw [show (2 ^ 15 : Nat) = 32768 by norm_num]; exact gmOf_lt _ _) (fun e he => ?_)
  have hbe := hbit e he
  simp only [bitAt, pow2_eq_two_pow he] at hbe
  rcases Nat.mod_two_eq_zero_or_one (gmOf (heavyToM210 (heavyFin (BalancedColoring.mapColors c π) t u v)) i / 2 ^ e) with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one (gmOf (heavyToM210 (heavyFin c t u v)) (σ i) / 2 ^ e) with hb | hb <;>
  simp_all [π]

/-! ## 3. Main Theorem `hasRainbow_C7_m10` -/

theorem hasRainbow_C7_m10 {n t : ℕ} (c : BalancedColoring n 10 t)
    (hn : n = 10 * t + 1) (ht : 1266 ≤ t) :
    HasRainbow c graphC7 := by
  change HasRainbow c (graphCycle (4 + 3))
  by_contra hno
  -- Step 1: Lower bound on total rainbow 4-paths -> find (u, v) with sum >= 504*(t-1)*(t-2)*(t-3)
  have hlb_all := rainbow_path_count_lb c hn 4 (by omega) (by omega) (by omega)
  let UV := Finset.univ.filter (fun uv : Fin n × Fin n => uv.1 ≠ uv.2)
  let Rs := Finset.powersetCard 4 (Finset.univ : Finset (Fin 10))
  have hsub : Finset.univ.filter (IsRainbowPath c 4) ⊆
      UV.biUnion (fun uv => Rs.biUnion (fun R => pathsUVR c 4 uv.1 uv.2 R)) := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    refine Finset.mem_biUnion.mpr ⟨(p 0, p (Fin.last 4)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_biUnion.mpr ⟨pathCols c 4 p, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        card_pathCols_of_isRainbowPath c hpr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr, rfl, rfl, rfl⟩⟩⟩
    intro heq
    have := congrArg Fin.val (hpr.1 heq)
    simp at this
  have hUV_card : UV.card = n * (10 * t) := by
    have hpart : UV = Finset.univ.biUnion (fun u : Fin n => (Finset.univ.erase u).image (fun v => (u, v))) := by
      ext ⟨u, v⟩; simp only [UV, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨u, v, h.symm, rfl, rfl⟩
      · rintro ⟨u', v', h, rfl, rfl⟩; exact h.symm
    rw [hpart, Finset.card_biUnion]
    · have ht1 : ∀ u : Fin n, ((Finset.univ.erase u).image (fun v => (u, v))).card = 10 * t := fun u => by
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin, hn]; omega
      simp [ht1]
    · intro u1 _ u2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hex_uv : ∃ uv ∈ UV, 504 * (t - 1) * (t - 2) * (t - 3) ≤
      ∑ R ∈ Rs, (pathsUVR c 4 uv.1 uv.2 R).card := by
    by_contra hall
    push Not at hall
    have hlt_tot : (Finset.univ.filter (IsRainbowPath c 4)).card <
        UV.card * (504 * (t - 1) * (t - 2) * (t - 3)) := by
      have hUV_ne : UV.Nonempty := by
        have hn0 : 0 < n := by omega
        have ht0 : 0 < t := by omega
        rw [← Finset.card_pos, hUV_card]; positivity
      calc (Finset.univ.filter (IsRainbowPath c 4)).card
          ≤ (UV.biUnion (fun uv => Rs.biUnion (fun R => pathsUVR c 4 uv.1 uv.2 R))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ uv ∈ UV, (Rs.biUnion (fun R => pathsUVR c 4 uv.1 uv.2 R)).card := Finset.card_biUnion_le
        _ ≤ ∑ uv ∈ UV, ∑ R ∈ Rs, (pathsUVR c 4 uv.1 uv.2 R).card :=
            Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
        _ < ∑ _uv ∈ UV, (504 * (t - 1) * (t - 2) * (t - 3)) :=
            Finset.sum_lt_sum_of_nonempty hUV_ne (fun uv huv => hall uv huv)
        _ = UV.card * (504 * (t - 1) * (t - 2) * (t - 3)) := by rw [Finset.sum_const, smul_eq_mul]
    rw [hUV_card] at hlt_tot
    have hval : ∏ j ∈ Finset.range 4, ((10 - j) * (t - j)) = 5040 * t * (t - 1) * (t - 2) * (t - 3) := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.sub_zero]
      ring
    rw [hval] at hlb_all
    have heq_side : n * (10 * t) * (504 * (t - 1) * (t - 2) * (t - 3)) =
        n * (5040 * t * (t - 1) * (t - 2) * (t - 3)) := by ring
    omega
  rcases hex_uv with ⟨⟨u, v⟩, huv_mem, huv_sum⟩
  have huv : u ≠ v := (Finset.mem_filter.mp huv_mem).2
  -- Step 2: Case B (|Heavy| >= 21) and Case A (tau >= 2, no universal color)
  let Heavy0 := heavyFin c t u v
  have hHeavy0_ge21 : 21 ≤ Heavy0.card := by
    by_contra hlt21
    exact caseB_size20_contra c ht u v huv_sum (by dsimp [Heavy0, heavyFin] at hlt21; omega)
  have hHeavy0_no_uni : ∀ c₀ : Fin 10, ¬ ∀ R ∈ Heavy0, c₀ ∈ R := fun c₀ huni => by
    dsimp [Heavy0, heavyFin] at huni
    exact caseA_tau1_contra c (by omega) u v huv_sum c₀ huni
  -- Step 3: Permute colors so rFinset 0 = {0,1,2,3} is in Heavy1
  obtain ⟨R₀, hR0_mem⟩ : Heavy0.Nonempty := Finset.card_pos.mp (by omega)
  have hR0_card : R₀.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR0_mem).1).2
  obtain ⟨π₁, hπ₁_img⟩ := equiv_normalize_R0 R₀ hR0_card
  let c₁ := BalancedColoring.mapColors c π₁
  have hno₁ : ¬ HasRainbow c₁ (graphCycle (4 + 3)) := fun h => hno (hasRainbow_mapColors c π₁ h)
  have hr0_1 : rFinset 0 ∈ heavyFin c₁ t u v := by
    rw [rFinset_zero, ← hπ₁_img, heavyFin_mapColors]
    exact Finset.mem_image_of_mem _ hR0_mem
  have hge21_1 : 21 ≤ (heavyFin c₁ t u v).card := by
    rw [heavyFin_card_mapColors]; exact hHeavy0_ge21
  have hno_uni_1 : ∀ c₀ : Fin 10, ¬ ∀ R ∈ heavyFin c₁ t u v, c₀ ∈ R :=
    heavyFin_no_universal_mapColors c π₁ u v hHeavy0_no_uni
  -- Step 4: Sort covSize (gmOf H₁ i) descending on {0,1,2,3} via extendPerm4Equiv σ
  let H₁M := heavyToM210 (heavyFin c₁ t u v)
  let σRes := sortPerm4 (fun i => covSize (gmOf H₁M i))
  let σ := σRes.1
  let hσ := σRes.2
  let π₂ := extendPerm4Equiv σ
  let c₂ := BalancedColoring.mapColors c₁ π₂
  have hno₂ : ¬ HasRainbow c₂ (graphCycle (4 + 3)) := fun h => hno₁ (hasRainbow_mapColors c₁ π₂ h)
  have hr0_2 : rFinset 0 ∈ heavyFin c₂ t u v := by
    rw [heavyFin_mapColors]
    refine Finset.mem_image.mpr ⟨rFinset 0, hr0_1, ?_⟩
    rw [rFinset_zero]
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp [π₂, extendPerm4Equiv, hx]
    · intro hk
      refine ⟨π₂.symm k, ?_, π₂.apply_symm_apply k⟩
      simp [π₂, extendPerm4Equiv, hk]
  have hge21_2 : 21 ≤ (heavyFin c₂ t u v).card := by
    rw [heavyFin_card_mapColors]; exact hge21_1
  have hno_uni_2 : ∀ c₀ : Fin 10, ¬ ∀ R ∈ heavyFin c₂ t u v, c₀ ∈ R :=
    heavyFin_no_universal_mapColors c₁ π₂ u v hno_uni_1
  let H₂M := heavyToM210 (heavyFin c₂ t u v)
  have hH₂_pop : 21 ≤ H₂M.pop := by
    dsimp only [H₂M]
    rw [heavyToM210_pop (fun R hR => by
      dsimp only [heavyFin] at hR
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).2)]
    exact hge21_2
  have hgm_eq : ∀ i : Fin 4, gmOf H₂M i = gmOf H₁M (σ i) := fun i =>
    gmOf_extendPerm4 c₁ σ u v i
  have hsum_2 : 18 ≤ covSize (gmOf H₂M 0) + covSize (gmOf H₂M 1) +
      covSize (gmOf H₂M 2) + covSize (gmOf H₂M 3) := by
    have hs := heavy_vc_sum_ge_18_gmOf c₂ hn (by omega) hno₂ huv hr0_2
    simp only [Fin.sum_univ_four] at hs
    omega
  -- Step 5: Apply stage2b_complete to H₂M
  obtain ⟨cid, hcid, p4, p6, hp4, hp6, himg⟩ := stage2b_complete H₂M hH₂_pop
    (gmOf H₂M 0) (gmOf H₂M 1) (gmOf H₂M 2) (gmOf H₂M 3)
    (gmOf_lt H₂M 0) (gmOf_lt H₂M 1) (gmOf_lt H₂M 2) (gmOf_lt H₂M 3)
    (by rw [hgm_eq 1, hgm_eq 0]; exact hσ.1)
    (by rw [hgm_eq 2, hgm_eq 1]; exact hσ.2.1)
    (by rw [hgm_eq 3, hgm_eq 2]; exact hσ.2.2)
    hsum_2
    (heavy_sub_gmaskAllow_gmOf _ 0)
    (heavy_sub_gmaskAllow_gmOf _ 1)
    (heavy_sub_gmaskAllow_gmOf _ 2)
    (heavy_sub_gmaskAllow_gmOf _ 3)
  -- Step 6: Permute c₂ by (p4, p6) to c₃, embedding Heavy₃ into getClassM210 cid (hence getClassList cid)
  let π₃ := permColorEquiv p4 p6 hp4 hp6
  let c₃ := BalancedColoring.mapColors c₂ π₃
  have hno₃ : ¬ HasRainbow c₃ (graphCycle (4 + 3)) := fun h => hno₂ (hasRainbow_mapColors c₂ π₃ h)
  let H₃ := heavyFin c₃ t u v
  have hHeavy₃_sub : ∀ R ∈ H₃, R.card = 4 ∧ ∃ ri < 210, rFinset ri = R ∧ ri ∈ getClassList cid := by
    intro R hR
    have hR4 : R.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).2
    obtain ⟨ri, hri, hreq⟩ := exists_ri_of_card4 hR4
    refine ⟨hR4, ri, hri, hreq, ?_⟩
    rw [← getClassM210_spec hcid hri]
    have hperm_sub := permM210_sub_of_isPermImgSub hp4 hp6 himg
    refine (M210.sub_iff _ _).mp hperm_sub ri hri ?_
    rw [permM210_heavyToM210 p4 p6 hp4 hp6 _ ri hri, ← heavyFin_mapColors, hreq]
    exact hR
  have hge21_3 : 21 ≤ H₃.card := by
    rw [heavyFin_card_mapColors]; exact hge21_2
  have hno_uni_3 : ∀ c₀ : Fin 10, ¬ ∀ R ∈ H₃, c₀ ∈ R :=
    heavyFin_no_universal_mapColors c₂ π₃ u v hno_uni_2
  -- Note: rFinset 0 = {0,1,2,3} is STILL in H₃ because π₃ fixes {0,1,2,3} setwise!
  have hr0_3 : rFinset 0 ∈ H₃ := by
    dsimp only [H₃]
    rw [heavyFin_mapColors]
    refine Finset.mem_image.mpr ⟨rFinset 0, hr0_2, ?_⟩
    rw [rFinset_zero]
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [π₃, permColorEquiv, Equiv.coe_fn_mk, hx, ↓reduceDIte]
      exact isPerm4_lt hp4 hx
    · intro hk
      refine ⟨π₃.symm k, ?_, π₃.apply_symm_apply k⟩
      simp only [π₃, permColorEquiv, Equiv.coe_fn_symm_mk, hk, ↓reduceDIte]
      exact isPerm4_lt (invPerm4_isPerm4 p4 hp4) hk
  -- Step 7: Build 21-element F inside class cid and prove ValidF -> contradiction via allClasses_refuted
  let f0 := getClassList cid
  let d := buildClassData f0
  let nF := d.1
  let miss := d.2.1
  let st0 := d.2.2.1
  let keep := d.2.2.2
  have hmeta := classes_meta_ok cid hcid
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmeta
  rcases hmeta with ⟨⟨⟨⟨hhead, hnF_le⟩, herase⟩, hall_lt⟩, hmask⟩
  have hnF_eq : nF = (getClassList cid).length := rfl
  have hf0_len : f0.length = nF := hnF_eq.symm
  have hnF_pos : 0 < nF := by
    rw [hnF_eq]
    cases hf : getClassList cid with
    | nil => simp [hf] at hhead
    | cons _ _ => simp
  have hf0_zero : f0[0]'(Nat.lt_of_lt_of_eq hnF_pos hf0_len.symm) = 0 := by
    have h0 : ∀ l : List Nat, (hl : 0 < l.length) → l.head? = some 0 → l[0] = 0 := by
      rintro (_ | ⟨a, _⟩) hl hh
      · simp at hl
      · simp at hh; exact hh
    exact h0 f0 (Nat.lt_of_lt_of_eq hnF_pos hf0_len.symm) hhead
  have hf0_lt : ∀ i (hi : i < nF), f0[i]'(Nat.lt_of_lt_of_eq hi hf0_len.symm) < 210 := fun i hi => by
    have hall := hall_lt
    simp only [List.all_eq_true, decide_eq_true_eq] at hall
    exact hall _ (List.getElem_mem _)
  -- Indices in Fin nF whose rFinset belongs to H₃
  let Hidxs : Finset (Fin nF) := Finset.univ.filter (fun i => rFinset (f0[i.1]'(Nat.lt_of_lt_of_eq i.2 hf0_len.symm)) ∈ H₃)
  have hHidxs_card : 21 ≤ Hidxs.card := by
    have himg : H₃ ⊆ Hidxs.image (fun i => rFinset (f0[i.1]'(Nat.lt_of_lt_of_eq i.2 hf0_len.symm))) := by
      intro R hR
      obtain ⟨_, ri, hri, hreq, hmem⟩ := hHeavy₃_sub R hR
      obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hmem
      refine Finset.mem_image.mpr ⟨⟨idx, Nat.lt_of_lt_of_eq hidx hnF_eq.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change rFinset f0[idx] ∈ H₃; rw [hidx_eq, hreq]; exact hR
      · dsimp; rw [hidx_eq, hreq]
    exact le_trans hge21_3 ((Finset.card_le_card himg).trans Finset.card_image_le)
  have h0_mem : (⟨0, hnF_pos⟩ : Fin nF) ∈ Hidxs := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change rFinset (f0[0]'(Nat.lt_of_lt_of_eq hnF_pos hf0_len.symm)) ∈ H₃
    rw [hf0_zero]; exact hr0_3
  have hex_miss : ∀ col : Fin 10, ∃ i ∈ Hidxs, (getRBool (f0[i.1]'(Nat.lt_of_lt_of_eq i.2 hf0_len.symm))).get col.1 = false := by
    intro col
    have hnot := hno_uni_3 col
    push Not at hnot
    rcases hnot with ⟨R, hR, hcol_not⟩
    obtain ⟨_, ri, hri, hreq, hmem⟩ := hHeavy₃_sub R hR
    obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hmem
    refine ⟨⟨idx, Nat.lt_of_lt_of_eq hidx hnF_eq.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change rFinset f0[idx] ∈ H₃; rw [hidx_eq, hreq]; exact hR
    · change (getRBool f0[idx]).get col.1 = false
      rw [hidx_eq]
      exact Bool.eq_false_iff.mpr (fun ht => hcol_not (hreq ▸ mem_rFinset.mpr ht))
  choose witCol hwitCol_mem hwitCol_false using hex_miss
  let W : Finset (Fin nF) := insert ⟨0, hnF_pos⟩ (Finset.univ.image witCol)
  have hW_sub : W ⊆ Hidxs := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | him
    · exact h0_mem
    · rcases Finset.mem_image.mp him with ⟨col, _, rfl⟩
      exact hwitCol_mem col
  have hW_card : W.card ≤ 11 := by
    calc W.card ≤ (Finset.univ.image witCol).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin 10)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = 11 := by simp
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq
    (show 21 - W.card ≤ (Hidxs \ W).card by
      have := Finset.card_sdiff_add_card_inter Hidxs W
      have hinter : Hidxs ∩ W = W := Finset.inter_eq_right.mpr hW_sub
      rw [hinter] at this
      omega)
  let Fset : Finset (Fin nF) := W ∪ T
  have hWT_disj : Disjoint W T := by
    rw [Finset.disjoint_left]; intro x hxW hxT
    exact (Finset.mem_sdiff.mp (hT_sub hxT)).2 hxW
  have hFset_sub : Fset ⊆ Hidxs := Finset.union_subset hW_sub (hT_sub.trans Finset.sdiff_subset)
  have hFset_card : Fset.card = 21 := by
    rw [Finset.card_union_of_disjoint hWT_disj, hT_card]; omega
  let F : Vec64 Bool := vec64OfFn (fun i => decide (∃ hi : i < nF, ⟨i, hi⟩ ∈ Fset))
  have hF_get_lt : ∀ {i : Nat} (hi : i < nF), F.get i = true ↔ ⟨i, hi⟩ ∈ Fset := fun hi => by
    dsimp only [F]
    rw [vec64OfFn_get _ (by omega), decide_eq_true_eq]
    exact ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨hi, hm⟩⟩
  have hF_dom : ∀ i, nF ≤ i → i < 64 → F.get i = false := fun i hi1 hi2 => by
    dsimp only [F]
    rw [vec64OfFn_get _ hi2]
    simp [show ¬ i < nF by omega]
  have hValidF : ValidF nF miss keep st0 F := by
    refine ⟨hF_dom, ?_, ?_, ?_, ?_⟩
    · -- zero
      rw [hF_get_lt hnF_pos]
      exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · -- card
      rw [B64.count_eq_sum, ← Fin.sum_univ_eq_sum_range]
      have hcard_eq : (∑ i : Fin 64, if F.get i.1 then 1 else 0) =
          ∑ i : Fin nF, if i ∈ Fset then 1 else 0 := by
        let incl : Fin nF → Fin 64 := fun i => ⟨i.1, by omega⟩
        have hincl : Function.Injective incl := fun a b h => Fin.ext (by simpa [incl] using congrArg Fin.val h)
        have hsub_sum : (∑ i : Fin 64, if F.get i.1 then 1 else 0) =
            ∑ j ∈ Finset.univ.image incl, if F.get j.1 then 1 else 0 := by
          symm
          apply Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _)
          · intro j hj
            have hj_not : ¬ j.1 < nF := by
              intro hlt
              rw [Finset.mem_sdiff, Finset.mem_image] at hj
              exact hj.2 ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
            have hf := hF_dom j.1 (by omega) j.2
            simp [hf]
          · intro _ _; rfl
        rw [hsub_sum, Finset.sum_image (fun a _ b _ h => hincl h)]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [incl]
        by_cases hm : i ∈ Fset
        · have ht : F.get i.1 = true := (hF_get_lt i.2).mpr hm
          simp [ht, hm]
        · have hf : F.get i.1 = false := Bool.eq_false_iff.mpr (fun ht => hm ((hF_get_lt i.2).mp ht))
          simp [hf, hm]
      rw [hcard_eq, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hFset_card]
    · -- missHit
      intro mm hmm
      simp only [miss, d, buildClassData, List.mem_map, List.mem_range] at hmm
      rcases hmm with ⟨col, hcol10, rfl⟩
      let ic := witCol ⟨col, hcol10⟩
      refine ⟨ic.1, ic.2, ?_, ?_⟩
      · have hlen : ((f0.map getRBool).map (fun rb => !(rb.get col))).length = nF := by simp [f0, hnF_eq]
        rw [vec64_ofList_get _ (by rw [hlen, hnF_eq]; exact hnF_le) (by rw [hlen]; exact ic.2),
          List.getElem_map, List.getElem_map]
        have hfalse : (getRBool (f0[ic.1]'(Nat.lt_of_lt_of_eq ic.2 hf0_len.symm))).get col = false :=
          hwitCol_false ⟨col, hcol10⟩
        rw [hfalse]
        rfl
      · rw [hF_get_lt ic.2]
        exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · -- vcGe
      intro j hj hFj g hg_sub
      have hj_Fset : ⟨j, hj⟩ ∈ Fset := (hF_get_lt hj).mp hFj
      have hj_Hidxs : ⟨j, hj⟩ ∈ Hidxs := hFset_sub hj_Fset
      let rj := f0[j]'(Nat.lt_of_lt_of_eq hj hf0_len.symm)
      have hrj_lt : rj < 210 := hf0_lt j hj
      have hRj_heavy : rFinset rj ∈ H₃ := (Finset.mem_filter.mp hj_Hidxs).2
      have hRj_d := (Finset.mem_filter.mp hRj_heavy).2
      have hHeavy₃_d : ∀ R' ∈ H₃, R'.card = 4 ∧ 144 * t ^ 2 < (pathsUVR c₃ 4 u v R').card := fun R' hR' =>
        ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR').1).2, (Finset.mem_filter.mp hR').2⟩
      have hlen_zip : (List.zip ((f0.map getRBool).map B10.bList) (f0.map getRSet)).length = nF := by
        simp [f0, hnF_eq]
      have hst0_eq : (st0.get j).toG4 =
          mkG4 ⟨true, true, true, true, false, false, false, false, false, false⟩ (getRBool rj) (getRSet rj) := by
        simp only [st0, d, buildClassData]
        rw [vec64_ofList_get _ (by simp [f0]; exact hnF_le) (by simp [f0]; rw [← hnF_eq]; exact hj)]
        simp only [List.getElem_map, List.getElem_zip, StEntry.ofG4_toG4]
        rw [mkG4B1_eq]
      have hkeep_eq : ∀ a (ha : a < nF), (keep.get a).get j =
          mkG4 (getRBool (f0[a]'(Nat.lt_of_lt_of_eq ha hf0_len.symm))) (getRBool rj) (getRSet rj) := fun a ha => by
        simp only [keep, d, buildClassData]
        rw [vec64_ofList_get _ (by simp [f0]; exact hnF_le) (by simp [f0]; rw [← hnF_eq]; exact ha),
          List.getElem_map, vec64_ofList_get _ (by simp [f0]; exact hnF_le) (by simp [f0]; rw [← hnF_eq]; exact hj)]
        simp only [List.getElem_zip, List.getElem_map]
        exact mkG4B1_eq _ _ _
      have hr0b_eq : (⟨true, true, true, true, false, false, false, false, false, false⟩ : B10) =
          getRBool 0 := by
        apply B10.ext; intro k hk
        rw [getRBool_iff_getRSet (by omega) hk, getRSet_zero]
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hrf_val : ∀ x : Fin 4, (rFunOfRi rj hrj_lt x).1 = (getRSet rj)[x.1]! := fun _ => rfl
      have hbf_val : ∀ w : Fin 6, (bFunOfRi rj hrj_lt w).1 = ((getRBool rj).bList).get w.1 := fun _ => rfl
      have hvc_18 := heavy_vc_sum_ge_18_of_masks c₃ hn (by omega) hno₃ huv (rFinset rj) hRj_d
        (rFinset_card hrj_lt) H₃ hHeavy₃_d (rFunOfRi rj hrj_lt) (rFunOfRi_image rj hrj_lt)
        (bFunOfRi rj hrj_lt) (bFunOfRi_image rj hrj_lt)
        (fun i => (g4Part g i).toNat) (fun i => g15_toNat_lt _) (fun i e hhit => by
          rw [G15.bitAt_toNat _ e.2]
          apply (G15.sub_iff_get _ _).mp (g4_sub_part hg_sub i) e.1 e.2
          rw [maskAt]
          refine maskFoldGo_get_true e.2 ?_ ?_
          · -- st0.get j
            rw [hst0_eq, hr0b_eq, g4Part_mkG4 _ _ (getRSet_len hrj_lt) i, mkG15_get _ _ _ e.2]
            simp only [Bool.or_eq_true]
            rcases hhit (rFinset 0) hr0_3 with h1 | h2 | h3
            · rw [mem_rFinset, hrf_val] at h1; left; left; exact h1
            · rw [mem_rFinset, hbf_val] at h2; dsimp only at h2; left; right; exact h2
            · rw [mem_rFinset, hbf_val] at h3; dsimp only at h3; right; exact h3
          · -- keep.get a
            intro a0 ha0 hFa0 _
            have ha0_Fset : ⟨a0, ha0⟩ ∈ Fset := (hF_get_lt ha0).mp hFa0
            have ha0_heavy : rFinset (f0[a0]'(Nat.lt_of_lt_of_eq ha0 hf0_len.symm)) ∈ H₃ := (Finset.mem_filter.mp (hFset_sub ha0_Fset)).2
            rw [hkeep_eq a0 ha0, g4Part_mkG4 _ _ (getRSet_len hrj_lt) i, mkG15_get _ _ _ e.2]
            simp only [Bool.or_eq_true]
            rcases hhit _ ha0_heavy with h1 | h2 | h3
            · rw [mem_rFinset, hrf_val] at h1; left; left; exact h1
            · rw [mem_rFinset, hbf_val] at h2; dsimp only at h2; left; right; exact h2
            · rw [mem_rFinset, hbf_val] at h3; dsimp only at h3; right; exact h3)
      have hsum_eq : (∑ i : Fin 4, covSize (g4Part g i).toNat) = g.vcSum := by
        rw [← g4Part_sum_vc g]
        apply Finset.sum_congr rfl; intro i _
        rw [← covBDD_eq_covSize (g4Part g i)]
        rfl
      omega
  exact allClasses_refuted cid hcid hValidF

end Erdos811.C7m10
