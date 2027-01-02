import Erdos811.BK4MQTree
import Erdos811.BK4MV1
import Erdos811.BK4MMono0c
import Erdos811.BK4MBi0b
import Erdos811.BK4MBi1b
import Erdos811.BK4MRain0
import Erdos811.BK4MRain1
import Erdos811.BK4MRain2
import Erdos811.BK4MRain3
import Erdos811.BK4MCheck0
import Erdos811.BK4MCheck1
import Erdos811.BK4MCheck2
import Erdos811.BK4MCheck3
import Erdos811.SlackEndToEnd

/-!
# Crown Jewel #3 — `Bowtie_K4free_M_ge_1_600` (`m = 6`, `t ≥ 17224`, `n ≥ 103345`)

Pure-kernel Lean 4.33.1 formalization reusing `K23m6CertEvalData` + `K5MinusP4*`.
0 `sorry`, 0 `native_decide`, 0 `maxHeartbeats`, standard axioms only.
-/

namespace Erdos811.BowtieK4FreeM1600TierA

open scoped BigOperators
open Erdos811 Erdos811.BowtieStability Erdos811.BowtieWave3 Erdos811.K4Ge9 Finset

private lemma check_v1_ranges : checkRangesCover 0 (v1FlagsArr 6).size [(0, 126)] = true := by decide +kernel
private lemma check_v1_total : checkShardsTotal [cnt_v1_s0] [qsum_v1_s0] sizes_v1_m6 qnum_v1 = true :=
  checkShardsTotal_of_toList [cnt_v1_s0] [qsum_v1_s0] sizes_v1_m6 qnum_v1 (by decide +kernel)
private lemma check_mono_ranges : checkRangesCover 0 (v3FlagsArr 6).size [(0, 216)] = true := by decide +kernel
private lemma check_mono_total : checkShardsTotal [cnt_mono_s0] [qsum_mono_s0] sizes_mono_m6 qnum_mono = true :=
  checkShardsTotal_of_toList [cnt_mono_s0] [qsum_mono_s0] sizes_mono_m6 qnum_mono (by decide +kernel)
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

private lemma monoCount10_perm (π : Equiv.Perm (Fin 5)) (p : Pat5) :
    monoCount10 (permPat5 π p) = monoCount10 p := by
  have htri : ∀ a b d : Fin 5, a ≠ b → a ≠ d → b ≠ d →
      (if (permPat5 π p).edge a b = (permPat5 π p).edge a d ∧ (permPat5 π p).edge a b = (permPat5 π p).edge b d then (1 : ℕ) else 0) =
      (if p.edge (π a) (π b) = p.edge (π a) (π d) ∧ p.edge (π a) (π b) = p.edge (π b) (π d) then 1 else 0) := by
    intro a b d hab had hbd; rw [permPat5_edge π p hab, permPat5_edge π p had, permPat5_edge π p hbd]
  have hsum : ∀ q : Pat5, (6 : ℕ) * monoCount10 q =
      ∑ u ∈ (Finset.univ.filter (fun u : Fin 5 × Fin 5 × Fin 5 => u.1 ≠ u.2.1 ∧ u.1 ≠ u.2.2 ∧ u.2.1 ≠ u.2.2)),
        if q.edge u.1 u.2.1 = q.edge u.1 u.2.2 ∧ q.edge u.1 u.2.1 = q.edge u.2.1 u.2.2 then 1 else 0 := by
    intro q
    have hsymm : ∀ a b : Fin 5, q.edge a b = q.edge b a := fun a b => Pat5.edge_symm q a b
    have htri6 : ∀ a b d : Fin 5, a ≠ b → a ≠ d → b ≠ d →
        (if q.edge a b = q.edge a d ∧ q.edge a b = q.edge b d then 1 else 0) +
        (if q.edge a d = q.edge a b ∧ q.edge a d = q.edge d b then 1 else 0) +
        (if q.edge b a = q.edge b d ∧ q.edge b a = q.edge a d then 1 else 0) +
        (if q.edge b d = q.edge b a ∧ q.edge b d = q.edge d a then 1 else 0) +
        (if q.edge d a = q.edge d b ∧ q.edge d a = q.edge a b then 1 else 0) +
        (if q.edge d b = q.edge d a ∧ q.edge d b = q.edge b a then 1 else 0) =
        6 * (if q.edge a b = q.edge a d ∧ q.edge a b = q.edge b d then 1 else 0) := by
      intro a b d _ _ _
      simp only [hsymm b a, hsymm d a, hsymm d b]
      by_cases h1 : q.edge a b = q.edge a d <;> by_cases h2 : q.edge a b = q.edge b d <;> simp_all [Ne.symm]
    -- Direct enumeration over 60 ordered triples
    let L3 : List (Fin 5 × Fin 5 × Fin 5) := (
      [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0),
       (0,1,3),(0,3,1),(1,0,3),(1,3,0),(3,0,1),(3,1,0),
       (0,1,4),(0,4,1),(1,0,4),(1,4,0),(4,0,1),(4,1,0),
       (0,2,3),(0,3,2),(2,0,3),(2,3,0),(3,0,2),(3,2,0),
       (0,2,4),(0,4,2),(2,0,4),(2,4,0),(4,0,2),(4,2,0),
       (0,3,4),(0,4,3),(3,0,4),(3,4,0),(4,0,3),(4,3,0),
       (1,2,3),(1,3,2),(2,1,3),(2,3,1),(3,1,2),(3,2,1),
       (1,2,4),(1,4,2),(2,1,4),(2,4,1),(4,1,2),(4,2,1),
       (1,3,4),(1,4,3),(3,1,4),(3,4,1),(4,1,3),(4,3,1),
       (2,3,4),(2,4,3),(3,2,4),(3,4,2),(4,2,3),(4,3,2)])
    have hL3_nd : L3.Nodup := by decide
    have hL3_eq : (Finset.univ.filter (fun u : Fin 5 × Fin 5 × Fin 5 => u.1 ≠ u.2.1 ∧ u.1 ≠ u.2.2 ∧ u.2.1 ≠ u.2.2)) = L3.toFinset := by
      have hmem : ∀ a b d : Fin 5, (a ≠ b ∧ a ≠ d ∧ b ≠ d) ↔ (a, b, d) ∈ L3 := by decide
      ext ⟨a, b, d⟩; simp only [mem_filter, mem_univ, true_and, List.mem_toFinset]; exact hmem a b d
    rw [hL3_eq, List.sum_toFinset _ hL3_nd]
    have hexp_L3 : (L3.map fun u : Fin 5 × Fin 5 × Fin 5 =>
        if q.edge u.1 u.2.1 = q.edge u.1 u.2.2 ∧ q.edge u.1 u.2.1 = q.edge u.2.1 u.2.2 then 1 else 0).sum =
        6 * (if q.edge 0 1 = q.edge 0 2 ∧ q.edge 0 1 = q.edge 1 2 then 1 else 0) +
        6 * (if q.edge 0 1 = q.edge 0 3 ∧ q.edge 0 1 = q.edge 1 3 then 1 else 0) +
        6 * (if q.edge 0 1 = q.edge 0 4 ∧ q.edge 0 1 = q.edge 1 4 then 1 else 0) +
        6 * (if q.edge 0 2 = q.edge 0 3 ∧ q.edge 0 2 = q.edge 2 3 then 1 else 0) +
        6 * (if q.edge 0 2 = q.edge 0 4 ∧ q.edge 0 2 = q.edge 2 4 then 1 else 0) +
        6 * (if q.edge 0 3 = q.edge 0 4 ∧ q.edge 0 3 = q.edge 3 4 then 1 else 0) +
        6 * (if q.edge 1 2 = q.edge 1 3 ∧ q.edge 1 2 = q.edge 2 3 then 1 else 0) +
        6 * (if q.edge 1 2 = q.edge 1 4 ∧ q.edge 1 2 = q.edge 2 4 then 1 else 0) +
        6 * (if q.edge 1 3 = q.edge 1 4 ∧ q.edge 1 3 = q.edge 3 4 then 1 else 0) +
        6 * (if q.edge 2 3 = q.edge 2 4 ∧ q.edge 2 3 = q.edge 3 4 then 1 else 0) := by
      simp only [L3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have t0 := htri6 0 1 2 (by decide) (by decide) (by decide)
      have t1 := htri6 0 1 3 (by decide) (by decide) (by decide)
      have t2 := htri6 0 1 4 (by decide) (by decide) (by decide)
      have t3 := htri6 0 2 3 (by decide) (by decide) (by decide)
      have t4 := htri6 0 2 4 (by decide) (by decide) (by decide)
      have t5 := htri6 0 3 4 (by decide) (by decide) (by decide)
      have t6 := htri6 1 2 3 (by decide) (by decide) (by decide)
      have t7 := htri6 1 2 4 (by decide) (by decide) (by decide)
      have t8 := htri6 1 3 4 (by decide) (by decide) (by decide)
      have t9 := htri6 2 3 4 (by decide) (by decide) (by decide)
      simp only [← Nat.add_assoc]
      linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]
    rw [hexp_L3]
    unfold monoCount10
    have hconv : ∀ (a b c : ℕ), (if (a == b && a == c) = true then (1 : ℕ) else 0) = (if a = b ∧ a = c then 1 else 0) := by
      intro a b c; simp [Bool.and_eq_true, beq_iff_eq]
    simp only [hconv]
    have he : q.edge 0 1 = q.e0 ∧ q.edge 0 2 = q.e1 ∧ q.edge 0 3 = q.e2 ∧ q.edge 0 4 = q.e3 ∧
              q.edge 1 2 = q.e4 ∧ q.edge 1 3 = q.e5 ∧ q.edge 1 4 = q.e6 ∧
              q.edge 2 3 = q.e7 ∧ q.edge 2 4 = q.e8 ∧ q.edge 3 4 = q.e9 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [← he.1, ← he.2.1, ← he.2.2.1, ← he.2.2.2.1, ← he.2.2.2.2.1, ← he.2.2.2.2.2.1,
        ← he.2.2.2.2.2.2.1, ← he.2.2.2.2.2.2.2.1, ← he.2.2.2.2.2.2.2.2.1, ← he.2.2.2.2.2.2.2.2.2]
    omega

  have hbij : ∑ u ∈ (Finset.univ.filter (fun u : Fin 5 × Fin 5 × Fin 5 => u.1 ≠ u.2.1 ∧ u.1 ≠ u.2.2 ∧ u.2.1 ≠ u.2.2)),
      (if (permPat5 π p).edge u.1 u.2.1 = (permPat5 π p).edge u.1 u.2.2 ∧ (permPat5 π p).edge u.1 u.2.1 = (permPat5 π p).edge u.2.1 u.2.2 then 1 else 0) =
      ∑ u ∈ (Finset.univ.filter (fun u : Fin 5 × Fin 5 × Fin 5 => u.1 ≠ u.2.1 ∧ u.1 ≠ u.2.2 ∧ u.2.1 ≠ u.2.2)),
      (if p.edge u.1 u.2.1 = p.edge u.1 u.2.2 ∧ p.edge u.1 u.2.1 = p.edge u.2.1 u.2.2 then 1 else 0) := by
    refine Finset.sum_nbij (fun u => (π u.1, π u.2.1, π u.2.2)) ?_ ?_ ?_ ?_
    · intro ⟨a, b, d⟩ hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact ⟨π.injective.ne hu.1, π.injective.ne hu.2.1, π.injective.ne hu.2.2⟩
    · intro ⟨a1, b1, d1⟩ _ ⟨a2, b2, d2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (π.injective heq.1) (Prod.ext (π.injective heq.2.1) (π.injective heq.2.2))
    · intro ⟨a, b, d⟩ hu
      rw [Finset.mem_coe, mem_filter] at hu
      rcases hu with ⟨_, hab, had, hbd⟩
      exact ⟨(π⁻¹ a, π⁻¹ b, π⁻¹ d), Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
        π⁻¹.injective.ne hab, π⁻¹.injective.ne had, π⁻¹.injective.ne hbd⟩), by simp⟩
    · intro ⟨a, b, d⟩ hu; simp only [mem_filter, mem_univ, true_and] at hu
      exact htri a b d hu.1 hu.2.1 hu.2.2
  have h6 : 6 * monoCount10 (permPat5 π p) = 6 * monoCount10 p := by rw [hsum, hsum, hbij]
  omega

private lemma monoCount10_recolor {m : ℕ} (σ : Equiv.Perm (Fin m)) (p : Pat5) :
    monoCount10 (p.map (permFun σ)) = monoCount10 p := by
  have hinj := permFun_injective σ
  have hbeq : ∀ a b : ℕ, (permFun σ a == permFun σ b) = (a == b) := by
    intro a b; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, hinj.eq_iff]
  unfold monoCount10 Pat5.map
  simp only [hbeq]

private lemma thresh_arith {n : ℕ} (hn : 103345 ≤ n) :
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
  set k : ℤ := (n : ℤ) - 103345
  have hk : 0 ≤ k := by omega
  have hn_eq : (n : ℤ) = 103345 + k := by ring
  let Q : ℤ := ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((n : ℤ) - 4) * Delta_int -
    ((n : ℤ) - 2) * ((n : ℤ) - 3) * M1_int - 2 * ((n : ℤ) - 2) * M2_int
  have hQ_eq : Q =
      198821973472 * k ^ 3 + 41093790627701184 * k ^ 2 + 2123408292900259536032 * k + 2765338195048210352064 := by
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
private noncomputable def rawM (n4 : ℤ) (p : Pat5) : ℤ :=
  ∑ k ∈ Finset.range ws_mono.size, ws_mono[k]! *
    (n4 * v3S5Raw 6 (triMatchMono 6 (by decide)) (v3CutFn 6 vs_mono k) p + v3D4Raw 6 (triMatchMono 6 (by decide)) (v3CutFn 6 vs_mono k) p)
private noncomputable def rawB (n4 : ℤ) (p : Pat5) : ℤ :=
  ∑ k ∈ Finset.range ws_bi.size, ws_bi[k]! *
    (n4 * v3S5Raw 6 (triMatchBi 6 (by decide)) (v3CutFn 6 vs_bi k) p + v3D4Raw 6 (triMatchBi 6 (by decide)) (v3CutFn 6 vs_bi k) p)
private noncomputable def rawR (n4 : ℤ) (p : Pat5) : ℤ :=
  ∑ k ∈ Finset.range ws_rain.size, ws_rain[k]! *
    (n4 * v3S5Raw 6 (triMatchRain 6 (by decide)) (v3CutFn 6 vs_rain k) p + v3D4Raw 6 (triMatchRain 6 (by decide)) (v3CutFn 6 vs_rain k) p)
private def balTerm (n4 : ℤ) (p : Pat5) : ℤ :=
  n4 * balA120 6 (yWOfRow yRow_cert) p - balB120 6 (yWOfRow yRow_cert) p
private def objTerm (p : Pat5) : ℤ := 10 - 600 * (monoCount10 p : ℤ)
private noncomputable def lhsU (n4 c32 : ℤ) (p : Pat5) : ℤ :=
  2 * c32 * balTerm n4 p + rawV1 n4 c32 p + 24 * c32 * rawM n4 p + 120 * c32 * rawB n4 p + 480 * c32 * rawR n4 p +
  2 * n4 * c32 * objScale * objTerm p

private lemma upp_each {n t : ℕ} (c : BalancedColoring n 6 t) (hnoB : ¬ HasRainbow c graphBowtie) (hnoK4 : ¬ HasRainbow c graphK4)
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
  have horb := Pat5Tree.all_sound orb_all q (mem_of_checkRGSWitness orbits6_complete q hq_val hq_rgs hq_min)
  unfold checkOrbitArr at horb
  simp only [hq_noB, hq_noK4, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at horb
  rcases horb with ⟨hc0, he1, he2⟩
  have hbal_eq : balTerm n4 p = balTerm n4 q := by
    dsimp only [balTerm, q]; rw [balA120_recolor, balA120_perm, balB120_recolor, balB120_perm]
  have hrawV1_eq : rawV1 n4 c32 p = rawV1 n4 c32 q := by
    dsimp only [rawV1, q]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [v1S5Raw_recolor _ σ _ (permPat5_valid π hp), v1S5Raw_perm,
        v1D4Raw_recolor _ σ _ (permPat5_valid π hp), v1D4Raw_perm,
        v1D3Raw_recolor _ σ _ (permPat5_valid π hp), v1D3Raw_perm]
  have hrawM_eq : rawM n4 p = rawM n4 q := by
    dsimp only [rawM, q]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [v3S5Raw_recolor _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3S5Raw_perm,
        v3D4Raw_recolor _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3D4Raw_perm]
  have hrawB_eq : rawB n4 p = rawB n4 q := by
    dsimp only [rawB, q]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [v3S5Raw_recolor _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3S5Raw_perm,
        v3D4Raw_recolor _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3D4Raw_perm]
  have hrawR_eq : rawR n4 p = rawR n4 q := by
    dsimp only [rawR, q]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [v3S5Raw_recolor _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3S5Raw_perm,
        v3D4Raw_recolor _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3D4Raw_perm]
  have hobj_eq : objTerm p = objTerm q := by
    dsimp only [objTerm, q]
    rw [monoCount10_recolor σ _, monoCount10_perm]
  have hlhs_pq : lhsU n4 c32 p = lhsU n4 c32 q := by
    dsimp only [lhsU]; rw [hbal_eq, hrawV1_eq, hrawM_eq, hrawB_eq, hrawR_eq, hobj_eq]
  rw [hlhs_pq]
  have hcard_GV1 : Fintype.card (GV1 6) = 1440 := by rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm]; decide
  have hcard_GB : Fintype.card (GBi 6) = 96 := by rw [card_GBi (by decide)]; decide
  have hcard_GR : Fintype.card (GRain 6) = 72 := by rw [card_GRain (by decide)]; decide
  have hv1q := v1_shards_eval_sound 6 (by decide) ws_v1 vs_v1 codes_v1_m6 codes_v1_m6_sorted
    1440 sizes_v1_m6 qnum_v1 qint_v1 sz_v1_m6_eq qint_v1_scale
    [(0, 126)] check_v1_ranges [cnt_v1_s0] [qsum_v1_s0] check_v1_total ⟨rfl, rfl⟩
    (fun idx hidx => by match idx with | 0 => exact shard_v1_s0_ok | _ + 1 => exact (Nat.not_lt_of_ge (Nat.le_add_left 1 _) hidx).elim)
    q hq_val
  have hcard_GM : Fintype.card (GMono 6) = 1440 := by rw [card_GMono (by decide)]; decide
  have hmq := mono_shards_eval_sound 6 (by decide) ws_mono vs_mono codes_mono_m6 codes_mono_m6_sorted
    1440 sizes_mono_m6 qnum_mono qint_mono sz_mono_m6_eq qint_mono_scale
    [(0, 216)] check_mono_ranges [cnt_mono_s0] [qsum_mono_s0] check_mono_total ⟨rfl, rfl⟩
    (fun idx hidx => by match idx with | 0 => exact shard_mono_s0_ok | _ + 1 => exact (Nat.not_lt_of_ge (Nat.le_add_left 1 _) hidx).elim)
    codes_bi_m6 qint_bi codes_rain_m6 qint_rain q hq_val
  have hbq := bi_shards_eval_sound 6 (by decide) ws_bi vs_bi codes_bi_m6 codes_bi_m6_sorted
    1440 sizes_bi_m6 qnum_bi qint_bi sz_bi_m6_eq qint_bi_scale
    [(0, 64), (64, 216)] check_bi_ranges [cnt_bi_s0, cnt_bi_s1] [qsum_bi_s0, qsum_bi_s1] check_bi_total ⟨rfl, rfl⟩
    (fun idx hidx => by match idx with | 0 => exact shard_bi_s0_ok | 1 => exact shard_bi_s1_ok | _ + 2 => exact (Nat.not_lt_of_ge (Nat.le_add_left 2 _) hidx).elim)
    codes_mono_m6 qint_mono codes_rain_m6 qint_rain q hq_val
  have hrq := rain_shards_eval_sound 6 (by decide) ws_rain vs_rain codes_rain_m6 codes_rain_m6_sorted
    1440 sizes_rain_m6 qnum_rain qint_rain sz_rain_m6_eq qint_rain_scale
    [(0, 28), (28, 64), (64, 108), (108, 216)] check_rain_ranges
    [cnt_rain_s0, cnt_rain_s1, cnt_rain_s2, cnt_rain_s3] [qsum_rain_s0, qsum_rain_s1, qsum_rain_s2, qsum_rain_s3] check_rain_total ⟨rfl, rfl⟩
    (fun idx hidx => by match idx with | 0 => exact shard_rain_s0_ok | 1 => exact shard_rain_s1_ok | 2 => exact shard_rain_s2_ok | 3 => exact shard_rain_s3_ok | _ + 4 => exact (Nat.not_lt_of_ge (Nat.le_add_left 4 _) hidx).elim)
    codes_mono_m6 qint_mono codes_bi_m6 qint_bi q hq_val
  dsimp only at hv1q hmq hbq hrq
  rw [hcard_GV1] at hv1q; rw [hcard_GM] at hmq; rw [hcard_GB] at hbq; rw [hcard_GR] at hrq
  norm_num only at hv1q hmq hbq hrq
  set ev1 := evalV1Pat5 6 (by decide) codes_v1_m6 qint_v1 q
  set ev3 := evalV3Pat5 6 (by decide) codes_mono_m6 qint_mono codes_bi_m6 qint_bi codes_rain_m6 qint_rain q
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
  set sM_5 := ∑ k ∈ Finset.range ws_mono.size, ws_mono[k]! * v3S5Raw 6 (triMatchMono 6 (by decide)) (v3CutFn 6 vs_mono k) q
  set sM_4 := ∑ k ∈ Finset.range ws_mono.size, ws_mono[k]! * v3D4Raw 6 (triMatchMono 6 (by decide)) (v3CutFn 6 vs_mono k) q
  have hmq_1 := hmq.1; have hmq_2 := hmq.2
  have hsM_4_2 : ∑ k ∈ Finset.range ws_mono.size, ws_mono[k]! * (2 * v3D4Raw 6 (triMatchMono 6 (by decide)) (v3CutFn 6 vs_mono k) q) = 2 * sM_4 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsM_4_2] at hmq_2
  have hm_1 : sM_5 = ev3.1.1 := by omega
  have hm_2 : 2 * sM_4 = ev3.1.2 := by omega
  have h24m : 24 * c32 * rawM n4 q = 2 * (n4 * c32 * (12 * ev3.1.1) + c32 * (6 * ev3.1.2)) := by
    dsimp only [rawM]
    have hexp : 24 * c32 * ∑ k ∈ Finset.range ws_mono.size, ws_mono[k]! *
          (n4 * v3S5Raw 6 (triMatchMono 6 (by decide)) (v3CutFn 6 vs_mono k) q + v3D4Raw 6 (triMatchMono 6 (by decide)) (v3CutFn 6 vs_mono k) q) =
        12 * c32 * (2 * n4 * sM_5 + (2 * sM_4)) := by
      dsimp only [sM_5, sM_4]; simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, hm_1, hm_2]; ring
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
  dsimp only [lhsU, objTerm]; rw [hbal_fast, h1v1, h24m, h120b, h480r]
  linarith only [h1, h2, h3]

/-- **Crown Jewel #3c (`Bowtie_K4free_M_ge_1_600`, `t ≥ 17,224`, `n ≥ 103,345`)**:
Every balanced 6-coloring of `K_{6t+1}` (`t ≥ 17,224`) avoiding both rainbow `Bowtie`
and rainbow `K_4` satisfies `n(n-1)(n-2) < 600 * orderedMonoTri c` (i.e., `M(c)/C(n,3) > 1/600`). -/
theorem bowtie_k4free_monoTri_gt_1_600 {n t : ℕ} (c : BalancedColoring n 6 t)
    (hn : n = 6 * t + 1) (ht : 17224 ≤ t)
    (hnoB : ¬ HasRainbow c graphBowtie) (hnoK4 : ¬ HasRainbow c graphK4) :
    n * (n - 1) * (n - 2) < 600 * orderedMonoTri c := by
  by_contra hnot
  have hmono_le : 600 * orderedMonoTri c ≤ n * (n - 1) * (n - 2) := Nat.le_of_not_lt hnot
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
  have hsum_m : 0 ≤ ∑ u ∈ U5 n, 24 * c32 * rawM n4 (extractPat5 c u) := by
    rw [← Finset.mul_sum]; refine mul_nonneg (by omega) ?_; dsimp only [rawM]; rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_; rw [← Finset.mul_sum]
    exact mul_nonneg (ws_mono_nonneg k (Finset.mem_range.mp hk)) (sum_v3_psd_nonneg c hn5 (triMatchMono 6 (by decide)) (v3CutFn 6 vs_mono k))
  have hsum_b : 0 ≤ ∑ u ∈ U5 n, 120 * c32 * rawB n4 (extractPat5 c u) := by
    rw [← Finset.mul_sum]; refine mul_nonneg (by omega) ?_; dsimp only [rawB]; rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_; rw [← Finset.mul_sum]
    exact mul_nonneg (ws_bi_nonneg k (Finset.mem_range.mp hk)) (sum_v3_psd_nonneg c hn5 (triMatchBi 6 (by decide)) (v3CutFn 6 vs_bi k))
  have hsum_r : 0 ≤ ∑ u ∈ U5 n, 480 * c32 * rawR n4 (extractPat5 c u) := by
    rw [← Finset.mul_sum]; refine mul_nonneg (by omega) ?_; dsimp only [rawR]; rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_; rw [← Finset.mul_sum]
    exact mul_nonneg (ws_rain_nonneg k (Finset.mem_range.mp hk)) (sum_v3_psd_nonneg c hn5 (triMatchRain 6 (by decide)) (v3CutFn 6 vs_rain k))
  have hsum_obj : 0 ≤ ∑ u ∈ U5 n, 2 * n4 * c32 * objScale * objTerm (extractPat5 c u) := by
    rw [← Finset.mul_sum]; refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by omega) hn4_pos.le) hc32_pos.le) (by unfold objScale; decide)) ?_
    dsimp only [objTerm]; simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [card_U5_eq hn5, sum_U5_monoCount10 c hn5]
    have hdiff_nn : (0 : ℤ) ≤ (n : ℤ) * (n - 1) * (n - 2) - 600 * (orderedMonoTri c : ℤ) := by
      have hZ : (600 * orderedMonoTri c : ℤ) ≤ (n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) := by exact_mod_cast hmono_le
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hZ; norm_num at hZ; linarith only [hZ]
    have hfac : ((n : ℤ) * (n - 1) * (n - 2) * (n - 3) * (n - 4) * 10 -
          600 * (10 * ((n : ℤ) - 3) * ((n : ℤ) - 4) * (orderedMonoTri c : ℤ))) =
        10 * ((n : ℤ) - 3) * ((n : ℤ) - 4) * ((n : ℤ) * (n - 1) * (n - 2) - 600 * (orderedMonoTri c : ℤ)) := by ring
    rw [hfac]
    have hn4Z : (4 : ℤ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
    exact mul_nonneg (by nlinarith only [hn4Z]) hdiff_nn
  have hlow : 0 ≤ ∑ u ∈ U5 n, lhsU n4 c32 (extractPat5 c u) := by
    dsimp only [lhsU]; simp only [Finset.sum_add_distrib]; linarith only [hsum_bal, hsum_v1, hsum_m, hsum_b, hsum_r, hsum_obj]
  have hupp_sum : ∑ u ∈ U5 n, lhsU n4 c32 (extractPat5 c u) < 0 := by
    have hle := Finset.sum_le_sum fun u hu => upp_each c hnoB hnoK4 n4 c32 hn4_pos.le hc32_pos.le u hu
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hcard_pos : (0 : ℤ) < ((U5 n).card : ℤ) := by exact_mod_cast (Finset.card_pos.mpr (card_U5_pos hn5))
    have harith := thresh_arith (n := n) (by omega : 103345 ≤ n)
    dsimp only [n4, c32] at harith ⊢
    exact lt_of_le_of_lt hle (mul_neg_of_pos_of_neg hcard_pos (by linarith only [harith]))
  linarith only [hlow, hupp_sum]

/-- **DeepMind `FormalConjectures` `TopEdgeLabeling` Bridge** for `bowtie_k4free_monoTri_gt_1_600`. -/
theorem fc_bowtie_k4free_monoTri_gt_1_600 {n t : ℕ} (ht : 17224 ≤ t) (hn : n = 6 * t + 1)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 6))
    (hbal : Erdos811.EndToEnd.FCIsBalanced C)
    (hnoB : ¬ ∃ f : graphBowtie.Copy ⊤, Erdos811.EndToEnd.FCIsRainbow f.toHom C)
    (hnoK4 : ¬ ∃ f : graphK4.Copy ⊤, Erdos811.EndToEnd.FCIsRainbow f.toHom C) :
    n * (n - 1) * (n - 2) < 600 * orderedMonoTri (Erdos811.EndToEnd.balancedColoringOfFC (by decide : 0 < 6) hn C hbal) := by
  have hnoB' : ¬ HasRainbow (Erdos811.EndToEnd.balancedColoringOfFC (by decide : 0 < 6) hn C hbal) graphBowtie :=
    fun hr => hnoB ((Erdos811.EndToEnd.hasRainbow_iff_fc_copy (by decide : 0 < 6) hn C hbal graphBowtie).mp hr)
  have hnoK4' : ¬ HasRainbow (Erdos811.EndToEnd.balancedColoringOfFC (by decide : 0 < 6) hn C hbal) graphK4 :=
    fun hr => hnoK4 ((Erdos811.EndToEnd.hasRainbow_iff_fc_copy (by decide : 0 < 6) hn C hbal graphK4).mp hr)
  exact bowtie_k4free_monoTri_gt_1_600 _ hn ht hnoB' hnoK4'

end Erdos811.BowtieK4FreeM1600TierA
