import Erdos811.BM0K4QTree
import Erdos811.BM0K4V1
import Erdos811.BM0K4Bi0b
import Erdos811.BM0K4Bi1b
import Erdos811.BM0K4Rain0
import Erdos811.BM0K4Rain1
import Erdos811.BM0K4Rain2
import Erdos811.BM0K4Rain3
import Erdos811.BM0K4Check0
import Erdos811.BM0K4Check1
import Erdos811.BM0K4Check2
import Erdos811.BM0K4Check3
import Erdos811.SlackEndToEnd

/-!
# Crown Jewel #3 — `Bowtie_M0_K4free_infeas` (`m = 6`, `t ≥ 174`, `n ≥ 1045`)

Pure-kernel Lean 4.33.1 formalization reusing `K23m6CertEvalData` + `K5MinusP4*`.
0 `sorry`, 0 `native_decide`, 0 `maxHeartbeats`, standard axioms only.
-/

namespace Erdos811.BowtieM0K4FreeTierA

open scoped BigOperators
open Erdos811 Erdos811.BowtieStability Erdos811.BowtieWave3 Erdos811.K4Ge9 Finset

private lemma check_v1_ranges : checkRangesCover 0 (v1FlagsArr 6).size [(0, 126)] = true := by decide +kernel
private lemma check_v1_total : checkShardsTotal [cnt_v1_s0] [qsum_v1_s0] sizes_v1_m6 qnum_v1 = true :=
  checkShardsTotal_of_toList [cnt_v1_s0] [qsum_v1_s0] sizes_v1_m6 qnum_v1 (by decide +kernel)
private lemma check_bi_ranges : checkRangesCover 0 (v3FlagsArr 6).size [(0, 64), (64, 216)] = true := by decide +kernel
private lemma check_bi_total : checkShardsTotal [cnt_bi_s0, cnt_bi_s1] [qsum_bi_s0, qsum_bi_s1] sizes_bi_m6 qnum_bi = true :=
  checkShardsTotal_of_toList [cnt_bi_s0, cnt_bi_s1] [qsum_bi_s0, qsum_bi_s1] sizes_bi_m6 qnum_bi (by decide +kernel)
private lemma check_rain_ranges : checkRangesCover 0 (v3FlagsArr 6).size [(0, 28), (28, 64), (64, 108), (108, 216)] = true := by decide +kernel
private lemma check_rain_total : checkShardsTotal [cnt_rain_s0, cnt_rain_s1, cnt_rain_s2, cnt_rain_s3] [qsum_rain_s0, qsum_rain_s1, qsum_rain_s2, qsum_rain_s3] sizes_rain_m6 qnum_rain = true :=
  checkShardsTotal_of_toList [cnt_rain_s0, cnt_rain_s1, cnt_rain_s2, cnt_rain_s3] [qsum_rain_s0, qsum_rain_s1, qsum_rain_s2, qsum_rain_s3] sizes_rain_m6 qnum_rain (by decide +kernel)

private lemma orb_r : checkOrbitArr orbitsTree6_r = true := by rw [checkOrbitArr_eq_tree]; decide +kernel
private lemma orb_rL : checkOrbitArr orbitsTree6_rL = true := by rw [checkOrbitArr_eq_tree]; decide +kernel
private lemma orb_rR : checkOrbitArr orbitsTree6_rR = true := by rw [checkOrbitArr_eq_tree]; decide +kernel
private lemma orb_all : orbitsTree6.all checkOrbitArr = true :=
  orbitsTree6_all_of_quarters orb_q0 orb_q1 orb_q2 orb_q3 orb_r orb_rL orb_rR

private lemma recolor_lt6 {m e : ℕ} (h : e < m) (σ : Equiv.Perm (Fin m)) : permFun σ e < m := by
  simp only [permFun, h, ↓reduceDIte]; exact Fin.isLt _
private lemma recolor_fin6 {m e : ℕ} (h : e < m) (σ : Equiv.Perm (Fin m)) (h' : permFun σ e < m) :
    (⟨permFun σ e, h'⟩ : Fin m) = σ ⟨e, h⟩ := by apply Fin.ext; simp only [permFun, h, ↓reduceDIte]
private lemma map_permFun_valid6 {m : ℕ} {p : Pat5} (hp : p.Valid m) (σ : Equiv.Perm (Fin m)) :
    (p.map (permFun σ)).Valid m := by
  rcases hp with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨recolor_lt6 h0 σ, recolor_lt6 h1 σ, recolor_lt6 h2 σ, recolor_lt6 h3 σ, recolor_lt6 h4 σ,
         recolor_lt6 h5 σ, recolor_lt6 h6 σ, recolor_lt6 h7 σ, recolor_lt6 h8 σ, recolor_lt6 h9 σ⟩
private lemma v1S5Raw_perm (m : ℕ) (vCut : Fin m → Fin m → Fin m → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v1S5Raw m vCut (permPat5 τ p) = v1S5Raw m vCut p := by
  unfold v1S5Raw; simp_rw [permPat5_mul]; exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v1S5One m vCut (permPat5 π p))
private lemma v1D4Raw_perm (m : ℕ) (vCut : Fin m → Fin m → Fin m → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v1D4Raw m vCut (permPat5 τ p) = v1D4Raw m vCut p := by
  unfold v1D4Raw; simp_rw [permPat5_mul]; exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v1D4One m vCut (permPat5 π p))
private lemma v1D3Raw_perm (m : ℕ) (vCut : Fin m → Fin m → Fin m → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v1D3Raw m vCut (permPat5 τ p) = v1D3Raw m vCut p := by
  unfold v1D3Raw; simp_rw [permPat5_mul]; exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v1D3One m vCut (permPat5 π p))
private lemma v3S5Raw_perm (m : ℕ) (triMatch : Fin m → Fin m → Fin m → Equiv.Perm (Fin m) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)] (vCut : Fin m → Fin m → Fin m → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v3S5Raw m triMatch vCut (permPat5 τ p) = v3S5Raw m triMatch vCut p := by
  unfold v3S5Raw; simp_rw [permPat5_mul]; exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v3S5One m triMatch vCut (permPat5 π p))
private lemma v3D4Raw_perm (m : ℕ) (triMatch : Fin m → Fin m → Fin m → Equiv.Perm (Fin m) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)] (vCut : Fin m → Fin m → Fin m → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v3D4Raw m triMatch vCut (permPat5 τ p) = v3D4Raw m triMatch vCut p := by
  unfold v3D4Raw; simp_rw [permPat5_mul]; exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v3D4One m triMatch vCut (permPat5 π p))
private lemma v1S5Raw_recolor {m : ℕ} (vCut : Fin m → Fin m → Fin m → ℤ) (σ : Equiv.Perm (Fin m)) (p : Pat5) (hp : p.Valid m) :
    v1S5Raw m vCut (p.map (permFun σ)) = v1S5Raw m vCut p := by
  unfold v1S5Raw; refine Finset.sum_congr rfl fun π _ => ?_; rw [permPat5_map]
  have hq := permPat5_valid π hp; have hqr := map_permFun_valid6 hq σ; unfold v1S5One
  rw [dif_pos ⟨hqr.1, hqr.2.1, hqr.2.2.2.2.1, hqr.2.2.1, hqr.2.2.2.1, hqr.2.2.2.2.2.2.2.2.2⟩,
      dif_pos ⟨hq.1, hq.2.1, hq.2.2.2.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.2.2.2.2.2⟩]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun φ => ?_
  simp only [Pat5.map, recolor_fin6 hq.1 σ hqr.1, recolor_fin6 hq.2.1 σ hqr.2.1,
    recolor_fin6 hq.2.2.2.2.1 σ hqr.2.2.2.2.1, recolor_fin6 hq.2.2.1 σ hqr.2.2.1,
    recolor_fin6 hq.2.2.2.1 σ hqr.2.2.2.1, recolor_fin6 hq.2.2.2.2.2.2.2.2.2 σ hqr.2.2.2.2.2.2.2.2.2]
  rfl
private lemma v1D4Raw_recolor {m : ℕ} (vCut : Fin m → Fin m → Fin m → ℤ) (σ : Equiv.Perm (Fin m)) (p : Pat5) (hp : p.Valid m) :
    v1D4Raw m vCut (p.map (permFun σ)) = v1D4Raw m vCut p := by
  unfold v1D4Raw; refine Finset.sum_congr rfl fun π _ => ?_; rw [permPat5_map]
  have hq := permPat5_valid π hp; have hqr := map_permFun_valid6 hq σ; unfold v1D4One
  rw [dif_pos ⟨hqr.1, hqr.2.1, hqr.2.2.2.2.1, hqr.2.2.1, hqr.2.2.2.2.2.1⟩,
      dif_pos ⟨hq.1, hq.2.1, hq.2.2.2.2.1, hq.2.2.1, hq.2.2.2.2.2.1⟩]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun φ => ?_
  simp only [Pat5.map, recolor_fin6 hq.1 σ hqr.1, recolor_fin6 hq.2.1 σ hqr.2.1,
    recolor_fin6 hq.2.2.2.2.1 σ hqr.2.2.2.2.1, recolor_fin6 hq.2.2.1 σ hqr.2.2.1,
    recolor_fin6 hq.2.2.2.2.2.1 σ hqr.2.2.2.2.2.1]
  rfl
private lemma v1D3Raw_recolor {m : ℕ} (vCut : Fin m → Fin m → Fin m → ℤ) (σ : Equiv.Perm (Fin m)) (p : Pat5) (hp : p.Valid m) :
    v1D3Raw m vCut (p.map (permFun σ)) = v1D3Raw m vCut p := by
  unfold v1D3Raw; refine Finset.sum_congr rfl fun π _ => ?_; rw [permPat5_map]
  have hq := permPat5_valid π hp; have hqr := map_permFun_valid6 hq σ; unfold v1D3One
  rw [dif_pos ⟨hqr.1, hqr.2.1, hqr.2.2.2.2.1⟩, dif_pos ⟨hq.1, hq.2.1, hq.2.2.2.2.1⟩]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun φ => ?_
  simp only [Pat5.map, recolor_fin6 hq.1 σ hqr.1, recolor_fin6 hq.2.1 σ hqr.2.1,
    recolor_fin6 hq.2.2.2.2.1 σ hqr.2.2.2.2.1]
  rfl
private lemma v3S5Raw_recolor {m : ℕ} (triMatch : Fin m → Fin m → Fin m → Equiv.Perm (Fin m) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)] (σ : Equiv.Perm (Fin m))
    (htri : ∀ a b d φ, triMatch (σ a) (σ b) (σ d) φ ↔ triMatch a b d (φ * σ))
    (vCut : Fin m → Fin m → Fin m → ℤ) (p : Pat5) (hp : p.Valid m) :
    v3S5Raw m triMatch vCut (p.map (permFun σ)) = v3S5Raw m triMatch vCut p := by
  unfold v3S5Raw; refine Finset.sum_congr rfl fun π _ => ?_; rw [permPat5_map]
  have hq := permPat5_valid π hp; have hqr := map_permFun_valid6 hq σ; unfold v3S5One
  rw [dif_pos ⟨hqr.1, hqr.2.1, hqr.2.2.2.2.1, hqr.2.2.1, hqr.2.2.2.2.2.1, hqr.2.2.2.2.2.2.2.1,
        hqr.2.2.2.1, hqr.2.2.2.2.2.2.1, hqr.2.2.2.2.2.2.2.2.1⟩,
      dif_pos ⟨hq.1, hq.2.1, hq.2.2.2.2.1, hq.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1,
        hq.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1⟩]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun φ => ?_
  simp only [Pat5.map, recolor_fin6 hq.1 σ hqr.1, recolor_fin6 hq.2.1 σ hqr.2.1,
    recolor_fin6 hq.2.2.2.2.1 σ hqr.2.2.2.2.1, recolor_fin6 hq.2.2.1 σ hqr.2.2.1,
    recolor_fin6 hq.2.2.2.2.2.1 σ hqr.2.2.2.2.2.1, recolor_fin6 hq.2.2.2.2.2.2.2.1 σ hqr.2.2.2.2.2.2.2.1,
    recolor_fin6 hq.2.2.2.1 σ hqr.2.2.2.1, recolor_fin6 hq.2.2.2.2.2.2.1 σ hqr.2.2.2.2.2.2.1,
    recolor_fin6 hq.2.2.2.2.2.2.2.2.1 σ hqr.2.2.2.2.2.2.2.2.1, htri]
  rfl
private lemma v3D4Raw_recolor {m : ℕ} (triMatch : Fin m → Fin m → Fin m → Equiv.Perm (Fin m) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)] (σ : Equiv.Perm (Fin m))
    (htri : ∀ a b d φ, triMatch (σ a) (σ b) (σ d) φ ↔ triMatch a b d (φ * σ))
    (vCut : Fin m → Fin m → Fin m → ℤ) (p : Pat5) (hp : p.Valid m) :
    v3D4Raw m triMatch vCut (p.map (permFun σ)) = v3D4Raw m triMatch vCut p := by
  unfold v3D4Raw; refine Finset.sum_congr rfl fun π _ => ?_; rw [permPat5_map]
  have hq := permPat5_valid π hp; have hqr := map_permFun_valid6 hq σ; unfold v3D4One
  rw [dif_pos ⟨hqr.1, hqr.2.1, hqr.2.2.2.2.1, hqr.2.2.1, hqr.2.2.2.2.2.1, hqr.2.2.2.2.2.2.2.1⟩,
      dif_pos ⟨hq.1, hq.2.1, hq.2.2.2.2.1, hq.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1⟩]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun φ => ?_
  simp only [Pat5.map, recolor_fin6 hq.1 σ hqr.1, recolor_fin6 hq.2.1 σ hqr.2.1,
    recolor_fin6 hq.2.2.2.2.1 σ hqr.2.2.2.2.1, recolor_fin6 hq.2.2.1 σ hqr.2.2.1,
    recolor_fin6 hq.2.2.2.2.2.1 σ hqr.2.2.2.2.2.1, recolor_fin6 hq.2.2.2.2.2.2.2.1 σ hqr.2.2.2.2.2.2.2.1, htri]
  rfl

private lemma patHasMonoTriFast_exists {p : Pat5} (h : patHasMonoTriFast p = true) :
    ∃ a b d : Fin 5, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ p.edge a b = p.edge a d ∧ p.edge a b = p.edge b d := by
  unfold patHasMonoTriFast at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((((((((⟨h1,h2⟩|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩)|⟨h1,h2⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, h1, h2⟩
  · exact ⟨0, 1, 3, by decide, by decide, by decide, h1, h2⟩
  · exact ⟨0, 1, 4, by decide, by decide, by decide, h1, h2⟩
  · exact ⟨0, 2, 3, by decide, by decide, by decide, h1, h2⟩
  · exact ⟨0, 2, 4, by decide, by decide, by decide, h1, h2⟩
  · exact ⟨0, 3, 4, by decide, by decide, by decide, h1, h2⟩
  · exact ⟨1, 2, 3, by decide, by decide, by decide, h1, h2⟩
  · exact ⟨1, 2, 4, by decide, by decide, by decide, h1, h2⟩
  · exact ⟨1, 3, 4, by decide, by decide, by decide, h1, h2⟩
  · exact ⟨2, 3, 4, by decide, by decide, by decide, h1, h2⟩

private lemma hasMonoTri_of_patHasMonoTriFast {n t : ℕ} {c : BalancedColoring n 6 t}
    {u : Fin 5 → Fin n} (hu : Function.Injective u)
    {π : Equiv.Perm (Fin 5)} {σ : Equiv.Perm (Fin 6)}
    (h : patHasMonoTriFast ((permPat5 π (extractPat5 c u)).map (permFun σ)) = true) :
    HasMonoTri c := by
  rcases patHasMonoTriFast_exists h with ⟨a, b, d, hab, had, hbd, he1, he2⟩
  have h1 : (permPat5 π (extractPat5 c u)).edge a b = (permPat5 π (extractPat5 c u)).edge a d := by
    apply permFun_injective σ; rw [Pat5.edge_map _ _ hab, Pat5.edge_map _ _ had] at he1; exact he1
  have h2 : (permPat5 π (extractPat5 c u)).edge a b = (permPat5 π (extractPat5 c u)).edge b d := by
    apply permFun_injective σ; rw [Pat5.edge_map _ _ hab, Pat5.edge_map _ _ hbd] at he2; exact he2
  rw [permPat5_edge π _ hab, permPat5_edge π _ had,
      extractPat5_edge c u (π.injective.ne hab), extractPat5_edge c u (π.injective.ne had)] at h1
  rw [permPat5_edge π _ hab, permPat5_edge π _ hbd,
      extractPat5_edge c u (π.injective.ne hab), extractPat5_edge c u (π.injective.ne hbd)] at h2
  exact ⟨u (π a), u (π b), u (π d),
    hu.ne (π.injective.ne hab), hu.ne (π.injective.ne had), hu.ne (π.injective.ne hbd),
    Fin.ext h1, Fin.ext h2⟩

private lemma thresh_arith {n : ℕ} (hn : 1045 ≤ n) :
    let n4 : ℤ := (n : ℤ) - 4
    let c32 : ℤ := (((n - 3) * (n - 4)) / 2 : ℕ)
    n4 * c32 * (-Delta_int) + c32 * M1_int + n4 * M2_int < 0 := by
  intro n4 c32
  have h2c : 2 * c32 = ((n : ℤ) - 3) * ((n : ℤ) - 4) := by
    dsimp only [c32]
    have heven : 2 ∣ (n - 3) * (n - 4) := by
      rcases Nat.even_or_odd (n - 4) with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨(n - 3) * k, ?_⟩; rw [hk]; ring
      · have hk3 : n - 3 = 2 * (k + 1) := by omega
        refine ⟨(k + 1) * (n - 4), ?_⟩; rw [hk3]; ring
    have hmul : 2 * (((n - 3) * (n - 4)) / 2) = (n - 3) * (n - 4) := Nat.mul_div_cancel' heven
    have hZ : (2 : ℤ) * (((n - 3) * (n - 4)) / 2 : ℕ) = ((n - 3 : ℕ) : ℤ) * ((n - 4 : ℕ) : ℤ) := by exact_mod_cast hmul
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hZ; exact hZ
  set k : ℤ := (n : ℤ) - 1045
  have hk : 0 ≤ k := by omega
  have hn_eq : (n : ℤ) = 1045 + k := by ring
  let Q : ℤ := ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((n : ℤ) - 4) * Delta_int -
    ((n : ℤ) - 2) * ((n : ℤ) - 3) * M1_int - 2 * ((n : ℤ) - 2) * M2_int
  have hQ_eq : Q =
      63290186304 * k ^ 3 + 132157959413616 * k ^ 2 + 69193715870497584 * k + 211864676272988256 := by
    dsimp only [Q, Delta_int, M1_int, M2_int]; rw [hn_eq]; ring
  have hQ_pos : 0 < Q := by rw [hQ_eq]; positivity
  have hdiff : -(2 * ((n : ℤ) - 2) * (n4 * c32 * (-Delta_int) + c32 * M1_int + n4 * M2_int)) =
      ((n : ℤ) - 4) * Q := by
    have h2 : 2 * (n4 * c32 * (-Delta_int) + c32 * M1_int + n4 * M2_int) =
        n4 * (2 * c32) * (-Delta_int) + (2 * c32) * M1_int + 2 * n4 * M2_int := by ring
    rw [show 2 * ((n : ℤ) - 2) * (n4 * c32 * (-Delta_int) + c32 * M1_int + n4 * M2_int) =
        ((n : ℤ) - 2) * (2 * (n4 * c32 * (-Delta_int) + c32 * M1_int + n4 * M2_int)) by ring, h2, h2c]
    dsimp only [n4, Q]; ring
  have h4 : (0 : ℤ) < (n : ℤ) - 4 := by omega
  have hpos : 0 < ((n : ℤ) - 4) * Q := mul_pos h4 hQ_pos
  have h2m : (0 : ℤ) < 2 * ((n : ℤ) - 2) := by omega
  nlinarith

/-! ### Finite-Graph Assembly & Main Theorems -/

private noncomputable def rawV1 (n4 c32 : ℤ) (p : Pat5) : ℤ :=
  ∑ k ∈ Finset.range ws_v1.size, ws_v1[k]! *
    (n4 * c32 * v1S5Raw 6 (v1CutFn 6 vs_v1 k) p + 4 * c32 * v1D4Raw 6 (v1CutFn 6 vs_v1 k) p + n4 * v1D3Raw 6 (v1CutFn 6 vs_v1 k) p)
private noncomputable def rawB (n4 : ℤ) (p : Pat5) : ℤ :=
  ∑ k ∈ Finset.range ws_bi.size, ws_bi[k]! *
    (n4 * v3S5Raw 6 (triMatchBi 6 (by decide)) (v3CutFn 6 vs_bi k) p + v3D4Raw 6 (triMatchBi 6 (by decide)) (v3CutFn 6 vs_bi k) p)
private noncomputable def rawR (n4 : ℤ) (p : Pat5) : ℤ :=
  ∑ k ∈ Finset.range ws_rain.size, ws_rain[k]! *
    (n4 * v3S5Raw 6 (triMatchRain 6 (by decide)) (v3CutFn 6 vs_rain k) p + v3D4Raw 6 (triMatchRain 6 (by decide)) (v3CutFn 6 vs_rain k) p)
private def balTerm (n4 : ℤ) (p : Pat5) : ℤ :=
  n4 * balA120 6 (yWOfRow yRow_cert) p - balB120 6 (yWOfRow yRow_cert) p
private noncomputable def lhsU (n4 c32 : ℤ) (p : Pat5) : ℤ :=
  2 * c32 * balTerm n4 p + rawV1 n4 c32 p + 120 * c32 * rawB n4 p + 480 * c32 * rawR n4 p

private lemma upp_each {n t : ℕ} (c : BalancedColoring n 6 t) (hnoB : ¬ HasRainbow c graphBowtie) (hM0 : ¬ HasMonoTri c) (hnoK4 : ¬ HasRainbow c graphK4)
    (n4 c32 : ℤ) (hn4_nn : 0 ≤ n4) (hc32_nn : 0 ≤ c32) (u : Fin 5 → Fin n) (hu : u ∈ U5 n) :
    lhsU n4 c32 (extractPat5 c u) ≤ 2 * (n4 * c32 * (-Delta_int) + c32 * M1_int + n4 * M2_int) := by
  have hu_inj : Function.Injective u := (Finset.mem_filter.mp hu).2
  let p := extractPat5 c u
  have hp : p.Valid 6 := extractPat5_valid c u
  rcases exists_canon5 p hp with ⟨π, σ, hq_val, hq_rgs, hq_min⟩
  let q := (permPat5 π p).map (permFun σ)
  have hq_noB : patHasBowtieFast q = false := by
    cases hb : patHasBowtieFast q with
    | false => rfl
    | true => exact (hnoB (hasRainbow_of_extractPat5 hu_inj (Pat5.hasRainbow_perm π (Pat5.hasRainbow_recolor (permFun_injective σ) (patHasBowtieFast_sound hb))))).elim
  have hq_noK4 : patHasK4Fast q = false := by
    cases hb : patHasK4Fast q with
    | false => rfl
    | true => exact (hnoK4 (hasRainbow_of_extractPat5 hu_inj (Pat5.hasRainbow_perm π (Pat5.hasRainbow_recolor (permFun_injective σ) (patHasK4Fast_sound hb))))).elim
  have hq_noM : patHasMonoTriFast q = false := by
    cases hb : patHasMonoTriFast q with
    | false => rfl
    | true => exact (hM0 (hasMonoTri_of_patHasMonoTriFast hu_inj hb)).elim
  have horb := Pat5Tree.all_sound orb_all q (mem_of_checkRGSWitness orbits6_complete q hq_val hq_rgs hq_min)
  unfold checkOrbitArr at horb
  simp only [hq_noB, hq_noM, hq_noK4, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at horb
  rcases horb with ⟨hc0, he1, he2⟩
  have hbal_eq : balTerm n4 p = balTerm n4 q := by
    dsimp only [balTerm, q]; rw [balA120_recolor, balA120_perm, balB120_recolor, balB120_perm]
  have hrawV1_eq : rawV1 n4 c32 p = rawV1 n4 c32 q := by
    dsimp only [rawV1, q]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [v1S5Raw_recolor _ σ _ (permPat5_valid π hp), v1S5Raw_perm,
        v1D4Raw_recolor _ σ _ (permPat5_valid π hp), v1D4Raw_perm,
        v1D3Raw_recolor _ σ _ (permPat5_valid π hp), v1D3Raw_perm]
  have hrawB_eq : rawB n4 p = rawB n4 q := by
    dsimp only [rawB, q]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [v3S5Raw_recolor _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3S5Raw_perm,
        v3D4Raw_recolor _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3D4Raw_perm]
  have hrawR_eq : rawR n4 p = rawR n4 q := by
    dsimp only [rawR, q]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [v3S5Raw_recolor _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3S5Raw_perm,
        v3D4Raw_recolor _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3D4Raw_perm]
  have hlhs_pq : lhsU n4 c32 p = lhsU n4 c32 q := by
    dsimp only [lhsU]; rw [hbal_eq, hrawV1_eq, hrawB_eq, hrawR_eq]
  rw [hlhs_pq]
  have hcard_GV1 : Fintype.card (GV1 6) = 1440 := by rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm]; decide
  have hcard_GB : Fintype.card (GBi 6) = 96 := by rw [card_GBi (by decide)]; decide
  have hcard_GR : Fintype.card (GRain 6) = 72 := by rw [card_GRain (by decide)]; decide
  have hv1q := v1_shards_eval_sound 6 (by decide) ws_v1 vs_v1 codes_v1_m6 codes_v1_m6_sorted
    1440 sizes_v1_m6 qnum_v1 qint_v1 sz_v1_m6_eq qint_v1_scale
    [(0, 126)] check_v1_ranges [cnt_v1_s0] [qsum_v1_s0] check_v1_total ⟨rfl, rfl⟩
    (fun idx hidx => by match idx with | 0 => exact shard_v1_s0_ok | _ + 1 => exact (Nat.not_lt_of_ge (Nat.le_add_left 1 _) hidx).elim)
    q hq_val
  have hbq := bi_shards_eval_sound 6 (by decide) ws_bi vs_bi codes_bi_m6 codes_bi_m6_sorted
    1440 sizes_bi_m6 qnum_bi qint_bi sz_bi_m6_eq qint_bi_scale
    [(0, 64), (64, 216)] check_bi_ranges [cnt_bi_s0, cnt_bi_s1] [qsum_bi_s0, qsum_bi_s1] check_bi_total ⟨rfl, rfl⟩
    (fun idx hidx => by match idx with | 0 => exact shard_bi_s0_ok | 1 => exact shard_bi_s1_ok | _ + 2 => exact (Nat.not_lt_of_ge (Nat.le_add_left 2 _) hidx).elim)
    #[] #[] codes_rain_m6 qint_rain q hq_val
  have hrq := rain_shards_eval_sound 6 (by decide) ws_rain vs_rain codes_rain_m6 codes_rain_m6_sorted
    1440 sizes_rain_m6 qnum_rain qint_rain sz_rain_m6_eq qint_rain_scale
    [(0, 28), (28, 64), (64, 108), (108, 216)] check_rain_ranges
    [cnt_rain_s0, cnt_rain_s1, cnt_rain_s2, cnt_rain_s3] [qsum_rain_s0, qsum_rain_s1, qsum_rain_s2, qsum_rain_s3] check_rain_total ⟨rfl, rfl⟩
    (fun idx hidx => by match idx with | 0 => exact shard_rain_s0_ok | 1 => exact shard_rain_s1_ok | 2 => exact shard_rain_s2_ok | 3 => exact shard_rain_s3_ok | _ + 4 => exact (Nat.not_lt_of_ge (Nat.le_add_left 4 _) hidx).elim)
    #[] #[] codes_bi_m6 qint_bi q hq_val
  dsimp only at hv1q hbq hrq
  rw [hcard_GV1] at hv1q; rw [hcard_GB] at hbq; rw [hcard_GR] at hrq
  norm_num only at hv1q hbq hrq
  set ev1 := evalV1Pat5 6 (by decide) codes_v1_m6 qint_v1 q
  set ev3 := evalV3Pat5 6 (by decide) #[] #[] codes_bi_m6 qint_bi codes_rain_m6 qint_rain q
  set sV1_15 := ∑ k ∈ Finset.range ws_v1.size, ws_v1[k]! * v1S5Raw 6 (v1CutFn 6 vs_v1 k) q
  set sV1_60 := ∑ k ∈ Finset.range ws_v1.size, ws_v1[k]! * v1D4Raw 6 (v1CutFn 6 vs_v1 k) q
  set sV1_30 := ∑ k ∈ Finset.range ws_v1.size, ws_v1[k]! * v1D3Raw 6 (v1CutFn 6 vs_v1 k) q
  have hv1q_1 := hv1q.1; have hv1q_21 := hv1q.2.1; have hv1q_22 := hv1q.2.2
  have hv1_1 : sV1_15 = 4 * ev1.1 := by omega
  have hv1_2 : sV1_60 = ev1.2.1 := by omega
  have hv1_3 : sV1_30 = 2 * ev1.2.2 := by omega
  have h1v1 : rawV1 n4 c32 q = 2 * (n4 * c32 * (2 * ev1.1) + c32 * (2 * ev1.2.1) + n4 * ev1.2.2) := by
    dsimp only [rawV1]
    have hexp : ∑ k ∈ Finset.range ws_v1.size, ws_v1[k]! *
          (n4 * c32 * v1S5Raw 6 (v1CutFn 6 vs_v1 k) q + 4 * c32 * v1D4Raw 6 (v1CutFn 6 vs_v1 k) q + n4 * v1D3Raw 6 (v1CutFn 6 vs_v1 k) q) =
        n4 * c32 * sV1_15 + 4 * c32 * sV1_60 + n4 * sV1_30 := by
      dsimp only [sV1_15, sV1_60, sV1_30]; simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;> exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, hv1_1, hv1_2, hv1_3]; ring
  set sB_5 := ∑ k ∈ Finset.range ws_bi.size, ws_bi[k]! * v3S5Raw 6 (triMatchBi 6 (by decide)) (v3CutFn 6 vs_bi k) q
  set sB_4 := ∑ k ∈ Finset.range ws_bi.size, ws_bi[k]! * v3D4Raw 6 (triMatchBi 6 (by decide)) (v3CutFn 6 vs_bi k) q
  have hbq_1 := hbq.1; have hbq_2 := hbq.2
  have hsB_4_2 : ∑ k ∈ Finset.range ws_bi.size, ws_bi[k]! * (2 * v3D4Raw 6 (triMatchBi 6 (by decide)) (v3CutFn 6 vs_bi k) q) = 2 * sB_4 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsB_4_2] at hbq_2
  have hb_1 : 15 * sB_5 = ev3.2.1.1 := by omega
  have hb_2 : 30 * sB_4 = ev3.2.1.2 := by omega
  have h120b : 120 * c32 * rawB n4 q = 2 * (n4 * c32 * (4 * ev3.2.1.1) + c32 * (2 * ev3.2.1.2)) := by
    dsimp only [rawB]
    have hexp : 120 * c32 * ∑ k ∈ Finset.range ws_bi.size, ws_bi[k]! *
          (n4 * v3S5Raw 6 (triMatchBi 6 (by decide)) (v3CutFn 6 vs_bi k) q + v3D4Raw 6 (triMatchBi 6 (by decide)) (v3CutFn 6 vs_bi k) q) =
        4 * c32 * (2 * n4 * (15 * sB_5) + (30 * sB_4)) := by
      dsimp only [sB_5, sB_4]; simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, hb_1, hb_2]; ring
  set sR_5 := ∑ k ∈ Finset.range ws_rain.size, ws_rain[k]! * v3S5Raw 6 (triMatchRain 6 (by decide)) (v3CutFn 6 vs_rain k) q
  set sR_4 := ∑ k ∈ Finset.range ws_rain.size, ws_rain[k]! * v3D4Raw 6 (triMatchRain 6 (by decide)) (v3CutFn 6 vs_rain k) q
  have hrq_1 := hrq.1; have hrq_2 := hrq.2
  have hsR_4_2 : ∑ k ∈ Finset.range ws_rain.size, ws_rain[k]! * (2 * v3D4Raw 6 (triMatchRain 6 (by decide)) (v3CutFn 6 vs_rain k) q) = 2 * sR_4 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsR_4_2] at hrq_2
  have hr_1 : 20 * sR_5 = ev3.2.2.1 := by omega
  have hr_2 : 40 * sR_4 = ev3.2.2.2 := by omega
  have h480r : 480 * c32 * rawR n4 q = 2 * (n4 * c32 * (12 * ev3.2.2.1) + c32 * (6 * ev3.2.2.2)) := by
    dsimp only [rawR]
    have hexp : 480 * c32 * ∑ k ∈ Finset.range ws_rain.size, ws_rain[k]! *
          (n4 * v3S5Raw 6 (triMatchRain 6 (by decide)) (v3CutFn 6 vs_rain k) q + v3D4Raw 6 (triMatchRain 6 (by decide)) (v3CutFn 6 vs_rain k) q) =
        12 * c32 * (2 * n4 * (20 * sR_5) + (40 * sR_4)) := by
      dsimp only [sR_5, sR_4]; simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, hr_1, hr_2]; ring
  have hbal_fast : balTerm n4 q = n4 * (6 * (balAB20Fast 6 yRow_cert q).1) - 6 * (balAB20Fast 6 yRow_cert q).2 := by
    dsimp only [balTerm]; rw [balAB20Fast_eq 6 yRow_cert yRow_cert_s3 q, balA120_eq_six_mul_fast, balB120_eq_six_mul_fast]
  have h1 := mul_le_mul_of_nonneg_left hc0 (mul_nonneg hn4_nn hc32_nn)
  have h2 := mul_le_mul_of_nonneg_left he1 hc32_nn
  have h3 := mul_le_mul_of_nonneg_left he2 hn4_nn
  dsimp only [lhsU]; rw [hbal_fast, h1v1, h120b, h480r]
  linarith only [h1, h2, h3]

/-- **Crown Jewel #3a (`Bowtie_M0_K4free_infeas`, `t ≥ 174`, `n ≥ 1,045`)**:
Every balanced 6-coloring of `K_{6t+1}` (`t ≥ 174`) with `M = 0` and no rainbow `K_4`
contains a rainbow `Bowtie`. -/
theorem hasRainbow_Bowtie_of_M0_K4free {n t : ℕ} (c : BalancedColoring n 6 t)
    (hn : n = 6 * t + 1) (ht : 174 ≤ t)
    (hM0 : ¬ HasMonoTri c) (hnoK4 : ¬ HasRainbow c graphK4) :
    HasRainbow c graphBowtie := by
  by_contra hnoB
  have hn5 : 5 ≤ n := by omega
  let n4 : ℤ := (n : ℤ) - 4
  let c32 : ℤ := (((n - 3) * (n - 4)) / 2 : ℕ)
  have hn4_pos : 0 < n4 := by dsimp only [n4]; omega
  have hc32_pos : 0 < c32 := by
    dsimp only [c32]
    have ha : 4 ≤ n - 3 := by omega
    have hb : 4 ≤ n - 4 := by omega
    exact_mod_cast (Nat.div_pos (by nlinarith) (by omega) : 1 ≤ ((n - 3) * (n - 4)) / 2)
  have hsum_bal : ∑ u ∈ U5 n, 2 * c32 * balTerm n4 (extractPat5 c u) = 0 := by
    rw [← Finset.mul_sum]; dsimp only [balTerm]; rw [sum_balance_eq_zero c hn hn5 (yWOfRow yRow_cert), mul_zero]
  have hsum_v1 : 0 ≤ ∑ u ∈ U5 n, rawV1 n4 c32 (extractPat5 c u) := by
    dsimp only [rawV1]; rw [Finset.sum_comm]; refine Finset.sum_nonneg fun k hk => ?_
    rw [← Finset.mul_sum]; exact mul_nonneg (ws_v1_nonneg k (Finset.mem_range.mp hk)) (sum_v1_psd_nonneg c hn5 (v1CutFn 6 vs_v1 k) (v1CutFn_symm 6 vs_v1 k))
  have hsum_b : 0 ≤ ∑ u ∈ U5 n, 120 * c32 * rawB n4 (extractPat5 c u) := by
    rw [← Finset.mul_sum]; refine mul_nonneg (by omega) ?_; dsimp only [rawB]; rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_; rw [← Finset.mul_sum]
    exact mul_nonneg (ws_bi_nonneg k (Finset.mem_range.mp hk)) (sum_v3_psd_nonneg c hn5 (triMatchBi 6 (by decide)) (v3CutFn 6 vs_bi k))
  have hsum_r : 0 ≤ ∑ u ∈ U5 n, 480 * c32 * rawR n4 (extractPat5 c u) := by
    rw [← Finset.mul_sum]; refine mul_nonneg (by omega) ?_; dsimp only [rawR]; rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_; rw [← Finset.mul_sum]
    exact mul_nonneg (ws_rain_nonneg k (Finset.mem_range.mp hk)) (sum_v3_psd_nonneg c hn5 (triMatchRain 6 (by decide)) (v3CutFn 6 vs_rain k))
  have hlow : 0 ≤ ∑ u ∈ U5 n, lhsU n4 c32 (extractPat5 c u) := by
    dsimp only [lhsU]; simp only [Finset.sum_add_distrib]; linarith only [hsum_bal, hsum_v1, hsum_b, hsum_r]
  have hupp_sum : ∑ u ∈ U5 n, lhsU n4 c32 (extractPat5 c u) < 0 := by
    have hle := Finset.sum_le_sum fun u hu => upp_each c hnoB hM0 hnoK4 n4 c32 hn4_pos.le hc32_pos.le u hu
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hcard_pos : (0 : ℤ) < ((U5 n).card : ℤ) := by exact_mod_cast (Finset.card_pos.mpr (card_U5_pos hn5))
    have harith := thresh_arith (n := n) (by omega : 1045 ≤ n)
    dsimp only [n4, c32] at harith ⊢
    exact lt_of_le_of_lt hle (mul_neg_of_pos_of_neg hcard_pos (by linarith only [harith]))
  linarith only [hlow, hupp_sum]

/-- **Corollary**: Every Bowtie-free, `M = 0` balanced 6-coloring of `K_{6t+1}` (`t ≥ 174`) contains a rainbow `K_4`. -/
theorem hasRainbow_K4_of_BowtieFree_M0 {n t : ℕ} (c : BalancedColoring n 6 t)
    (hn : n = 6 * t + 1) (ht : 174 ≤ t)
    (hnoB : ¬ HasRainbow c graphBowtie) (hM0 : ¬ HasMonoTri c) :
    HasRainbow c graphK4 := by
  by_contra hnoK4
  exact hnoB (hasRainbow_Bowtie_of_M0_K4free c hn ht hM0 hnoK4)

/-- **DeepMind `FormalConjectures` `TopEdgeLabeling` Bridge** for `hasRainbow_Bowtie_of_M0_K4free`. -/
theorem fc_hasRainbow_Bowtie_of_M0_K4free {n t : ℕ} (ht : 174 ≤ t) (hn : n = 6 * t + 1)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 6))
    (hbal : Erdos811.EndToEnd.FCIsBalanced C)
    (hM0 : ¬ HasMonoTri (Erdos811.EndToEnd.balancedColoringOfFC (by decide : 0 < 6) hn C hbal))
    (hnoK4 : ¬ ∃ f : graphK4.Copy ⊤, Erdos811.EndToEnd.FCIsRainbow f.toHom C) :
    ∃ f : graphBowtie.Copy ⊤, Erdos811.EndToEnd.FCIsRainbow f.toHom C := by
  have hnoK4' : ¬ HasRainbow (Erdos811.EndToEnd.balancedColoringOfFC (by decide : 0 < 6) hn C hbal) graphK4 :=
    fun hr => hnoK4 ((Erdos811.EndToEnd.hasRainbow_iff_fc_copy (by decide : 0 < 6) hn C hbal graphK4).mp hr)
  exact (Erdos811.EndToEnd.hasRainbow_iff_fc_copy (by decide : 0 < 6) hn C hbal graphBowtie).mp
    (hasRainbow_Bowtie_of_M0_K4free _ hn ht hM0 hnoK4')

end Erdos811.BowtieM0K4FreeTierA
