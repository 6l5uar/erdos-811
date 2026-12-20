import Erdos811.Orbits6
import Erdos811.K23m6QShard0
import Erdos811.K23m6QShard1
import Erdos811.K23m6QShard2
import Erdos811.K23m6QShard3
import Erdos811.K23m6QShard4
import Erdos811.K23m6QShard5
import Erdos811.K23m6QShard6
import Erdos811.K23m6QShard7
import Erdos811.K23m6Check0
import Erdos811.K23m6Check1
import Erdos811.K23m6Check2
import Erdos811.K23m6Check3
import Erdos811.K23m6H3Dir

/-!
# Step 3: Rainbow `K_{2,3}` at `m = 6` for `n = 6t + 1 ≥ 6288` (`t ≥ 1048`)

Proves that every balanced 6-coloring of `K_{6t+1}` with `t ≥ 1048` (more generally
`n = 6t + 1 ≥ 6288`) contains a rainbow `K_{2,3}`, matching `verify_k23_m6_exact.py`
and `k23_m6_sharpened_cert.json`:
1. Tutte–Berge `ν(H) ≤ 2` classification on `Fin 6` (`K23m6TutteBerge.lean`),
2. Birkhoff affine parameterization (`K23m6Birkhoff.lean`),
3. Pure-ℤ sharded Putinar SOS3 certificates on all 4 canonical masks (`K23m6SOS3Sound.lean`),
4. `H3_dir` finite-graph double-counting inequality (`K23m6H3Dir.lean`),
5. 5-vertex Flag + balance + TB Farkas contradiction over all 1,205 canonical 6-colored
   `K_5` orbits (`Orbits6.lean`, `K23m6QShard0..7.lean`, `K23m6Check0..3.lean`).
-/

namespace Erdos811

open scoped BigOperators

/-! ### Invariance Helpers for Raw Flag Cuts -/

private lemma pat5_recolor_lt6 {m : ℕ} {e : ℕ} (h : e < m) (σ : Equiv.Perm (Fin m)) :
    permFun σ e < m := by
  simp only [permFun, h, ↓reduceDIte]
  exact Fin.isLt _

private lemma pat5_recolor_fin6 {m : ℕ} {e : ℕ} (h : e < m) (σ : Equiv.Perm (Fin m)) (h' : permFun σ e < m) :
    (⟨permFun σ e, h'⟩ : Fin m) = σ ⟨e, h⟩ := by
  apply Fin.ext
  simp only [permFun, h, ↓reduceDIte]

private lemma pat5_map_permFun_valid6 {m : ℕ} {p : Pat5} (hp : p.Valid m) (σ : Equiv.Perm (Fin m)) :
    (p.map (permFun σ)).Valid m := by
  rcases hp with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨pat5_recolor_lt6 h0 σ, pat5_recolor_lt6 h1 σ, pat5_recolor_lt6 h2 σ, pat5_recolor_lt6 h3 σ,
         pat5_recolor_lt6 h4 σ, pat5_recolor_lt6 h5 σ, pat5_recolor_lt6 h6 σ, pat5_recolor_lt6 h7 σ,
         pat5_recolor_lt6 h8 σ, pat5_recolor_lt6 h9 σ⟩

private lemma v1S5Raw_perm6 (m : ℕ) (vCut : Fin m → Fin m → Fin m → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v1S5Raw m vCut (permPat5 τ p) = v1S5Raw m vCut p := by
  unfold v1S5Raw
  simp_rw [permPat5_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v1S5One m vCut (permPat5 π p))

private lemma v1D4Raw_perm6 (m : ℕ) (vCut : Fin m → Fin m → Fin m → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v1D4Raw m vCut (permPat5 τ p) = v1D4Raw m vCut p := by
  unfold v1D4Raw
  simp_rw [permPat5_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v1D4One m vCut (permPat5 π p))

private lemma v1D3Raw_perm6 (m : ℕ) (vCut : Fin m → Fin m → Fin m → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v1D3Raw m vCut (permPat5 τ p) = v1D3Raw m vCut p := by
  unfold v1D3Raw
  simp_rw [permPat5_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v1D3One m vCut (permPat5 π p))

private lemma v3S5Raw_perm6 (m : ℕ) (triMatch : Fin m → Fin m → Fin m → Equiv.Perm (Fin m) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)]
    (vCut : Fin m → Fin m → Fin m → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v3S5Raw m triMatch vCut (permPat5 τ p) = v3S5Raw m triMatch vCut p := by
  unfold v3S5Raw
  simp_rw [permPat5_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v3S5One m triMatch vCut (permPat5 π p))

private lemma v3D4Raw_perm6 (m : ℕ) (triMatch : Fin m → Fin m → Fin m → Equiv.Perm (Fin m) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)]
    (vCut : Fin m → Fin m → Fin m → ℤ) (τ : Equiv.Perm (Fin 5)) (p : Pat5) :
    v3D4Raw m triMatch vCut (permPat5 τ p) = v3D4Raw m triMatch vCut p := by
  unfold v3D4Raw
  simp_rw [permPat5_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => v3D4One m triMatch vCut (permPat5 π p))

private lemma v1S5Raw_recolor6 {m : ℕ} (vCut : Fin m → Fin m → Fin m → ℤ)
    (σ : Equiv.Perm (Fin m)) (p : Pat5) (hp : p.Valid m) :
    v1S5Raw m vCut (p.map (permFun σ)) = v1S5Raw m vCut p := by
  unfold v1S5Raw
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [permPat5_map]
  have hq := permPat5_valid π hp
  have hqr := pat5_map_permFun_valid6 hq σ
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
      pat5_recolor_fin6 hq.1 σ hqr.1, pat5_recolor_fin6 hq.2.1 σ hqr.2.1,
      pat5_recolor_fin6 hq.2.2.2.2.1 σ hqr.2.2.2.2.1, pat5_recolor_fin6 hq.2.2.1 σ hqr.2.2.1,
      pat5_recolor_fin6 hq.2.2.2.1 σ hqr.2.2.2.1, pat5_recolor_fin6 hq.2.2.2.2.2.2.2.2.2 σ hqr.2.2.2.2.2.2.2.2.2]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ hcomp

private lemma v1D4Raw_recolor6 {m : ℕ} (vCut : Fin m → Fin m → Fin m → ℤ)
    (σ : Equiv.Perm (Fin m)) (p : Pat5) (hp : p.Valid m) :
    v1D4Raw m vCut (p.map (permFun σ)) = v1D4Raw m vCut p := by
  unfold v1D4Raw
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [permPat5_map]
  have hq := permPat5_valid π hp
  have hqr := pat5_map_permFun_valid6 hq σ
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
      pat5_recolor_fin6 hq.1 σ hqr.1, pat5_recolor_fin6 hq.2.1 σ hqr.2.1,
      pat5_recolor_fin6 hq.2.2.2.2.1 σ hqr.2.2.2.2.1, pat5_recolor_fin6 hq.2.2.1 σ hqr.2.2.1,
      pat5_recolor_fin6 hq.2.2.2.2.2.1 σ hqr.2.2.2.2.2.1]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ hcomp

private lemma v1D3Raw_recolor6 {m : ℕ} (vCut : Fin m → Fin m → Fin m → ℤ)
    (σ : Equiv.Perm (Fin m)) (p : Pat5) (hp : p.Valid m) :
    v1D3Raw m vCut (p.map (permFun σ)) = v1D3Raw m vCut p := by
  unfold v1D3Raw
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [permPat5_map]
  have hq := permPat5_valid π hp
  have hqr := pat5_map_permFun_valid6 hq σ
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
      pat5_recolor_fin6 hq.1 σ hqr.1, pat5_recolor_fin6 hq.2.1 σ hqr.2.1,
      pat5_recolor_fin6 hq.2.2.2.2.1 σ hqr.2.2.2.2.1]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ hcomp

private lemma v3S5Raw_recolor6 {m : ℕ} (triMatch : Fin m → Fin m → Fin m → Equiv.Perm (Fin m) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)]
    (σ : Equiv.Perm (Fin m)) (htri : ∀ a b d φ, triMatch (σ a) (σ b) (σ d) φ ↔ triMatch a b d (φ * σ))
    (vCut : Fin m → Fin m → Fin m → ℤ) (p : Pat5) (hp : p.Valid m) :
    v3S5Raw m triMatch vCut (p.map (permFun σ)) = v3S5Raw m triMatch vCut p := by
  unfold v3S5Raw
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [permPat5_map]
  have hq := permPat5_valid π hp
  have hqr := pat5_map_permFun_valid6 hq σ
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
      pat5_recolor_fin6 hq.1 σ hqr.1, pat5_recolor_fin6 hq.2.1 σ hqr.2.1,
      pat5_recolor_fin6 hq.2.2.2.2.1 σ hqr.2.2.2.2.1, pat5_recolor_fin6 hq.2.2.1 σ hqr.2.2.1,
      pat5_recolor_fin6 hq.2.2.2.2.2.1 σ hqr.2.2.2.2.2.1, pat5_recolor_fin6 hq.2.2.2.2.2.2.2.1 σ hqr.2.2.2.2.2.2.2.1,
      pat5_recolor_fin6 hq.2.2.2.1 σ hqr.2.2.2.1, pat5_recolor_fin6 hq.2.2.2.2.2.2.1 σ hqr.2.2.2.2.2.2.1,
      pat5_recolor_fin6 hq.2.2.2.2.2.2.2.2.1 σ hqr.2.2.2.2.2.2.2.2.1, htri]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ hcomp

private lemma v3D4Raw_recolor6 {m : ℕ} (triMatch : Fin m → Fin m → Fin m → Equiv.Perm (Fin m) → Prop)
    [∀ a b d φ, Decidable (triMatch a b d φ)]
    (σ : Equiv.Perm (Fin m)) (htri : ∀ a b d φ, triMatch (σ a) (σ b) (σ d) φ ↔ triMatch a b d (φ * σ))
    (vCut : Fin m → Fin m → Fin m → ℤ) (p : Pat5) (hp : p.Valid m) :
    v3D4Raw m triMatch vCut (p.map (permFun σ)) = v3D4Raw m triMatch vCut p := by
  unfold v3D4Raw
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [permPat5_map]
  have hq := permPat5_valid π hp
  have hqr := pat5_map_permFun_valid6 hq σ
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
      pat5_recolor_fin6 hq.1 σ hqr.1, pat5_recolor_fin6 hq.2.1 σ hqr.2.1,
      pat5_recolor_fin6 hq.2.2.2.2.1 σ hqr.2.2.2.2.1, pat5_recolor_fin6 hq.2.2.1 σ hqr.2.2.1,
      pat5_recolor_fin6 hq.2.2.2.2.2.1 σ hqr.2.2.2.2.2.1, pat5_recolor_fin6 hq.2.2.2.2.2.2.2.1 σ hqr.2.2.2.2.2.2.2.1,
      htri]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ hcomp

/-! ### Exact `n ≥ 6288` Polynomial Threshold Inequality -/

private lemma k23m6_thresh_arith {n : ℕ} (hn : 6288 ≤ n) :
    let n4 : ℤ := (n : ℤ) - 4
    let c32 : ℤ := (((n - 3) * (n - 4)) / 2 : ℕ)
    ((n : ℤ) * (n - 1) * (n - 2) * (n - 3) * (n - 4)) *
        (2 * (n4 * c32 * (-Delta_int_m6) + c32 * M1_int_m6 + n4 * M2_int_m6)) <
      -(2 * n4 * c32 * Ctb_int_m6 * (n : ℤ) * (n - 1) *
        (((n - 1 : ℤ) ^ 3) - (n - 2 : ℤ) * (n - 3) * (n - 4))) := by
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
  set k : ℤ := (n : ℤ) - 6288
  have hk : 0 ≤ k := by omega
  have hn_eq : (n : ℤ) = 6288 + k := by ring
  let Q : ℤ :=
    ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((n : ℤ) - 4) * Delta_int_m6 -
    ((n : ℤ) - 2) * ((n : ℤ) - 3) * M1_int_m6 -
    2 * ((n : ℤ) - 2) * M2_int_m6 -
    Ctb_int_m6 * (((n - 1 : ℤ) ^ 3) - (n - 2 : ℤ) * (n - 3) * (n - 4))
  have hQ_eq : Q =
      7559723379548443200 * k ^ 3 +
      95038984770696452241600 * k ^ 2 +
      298710866736605776005014400 * k +
      57676766077642900676544000 := by
    dsimp only [Q, Delta_int_m6, M1_int_m6, M2_int_m6, Ctb_int_m6]
    rw [hn_eq]
    ring
  have hQ_pos : 0 < Q := by rw [hQ_eq]; positivity
  have hdiff :
      -(2 * n4 * c32 * Ctb_int_m6 * (n : ℤ) * (n - 1) *
          (((n - 1 : ℤ) ^ 3) - (n - 2 : ℤ) * (n - 3) * (n - 4))) -
      ((n : ℤ) * (n - 1) * (n - 2) * (n - 3) * (n - 4)) *
          (2 * (n4 * c32 * (-Delta_int_m6) + c32 * M1_int_m6 + n4 * M2_int_m6)) =
      (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 3) * ((n : ℤ) - 4) ^ 2 * Q := by
    have h1 : 2 * n4 * c32 = n4 * (2 * c32) := by ring
    have h2 : 2 * (n4 * c32 * (-Delta_int_m6) + c32 * M1_int_m6 + n4 * M2_int_m6) =
        n4 * (2 * c32) * (-Delta_int_m6) + (2 * c32) * M1_int_m6 + 2 * n4 * M2_int_m6 := by ring
    rw [h1, h2, h2c]
    dsimp only [n4, Q]
    ring
  have hpos_fac : 0 < (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 3) * ((n : ℤ) - 4) ^ 2 * Q := by
    have h0 : (0 : ℤ) < n := by omega
    have h1 : (0 : ℤ) < (n : ℤ) - 1 := by omega
    have h3 : (0 : ℤ) < (n : ℤ) - 3 := by omega
    have h4 : (0 : ℤ) < (n : ℤ) - 4 := by omega
    positivity
  linarith only [hdiff, hpos_fac]

/-! ### Shard Coverage & Total-Sum Verification for `m = 6` -/

private lemma check_v1_m6_ranges :
    checkRangesCover 0 (v1FlagsArr 6).size [(0, 126)] = true := by
  decide +kernel

private lemma check_v1_m6_total :
    checkShardsTotal [cnt_v1_m6_s0] [qsum_v1_m6_s0] sizes_v1_m6 qnum_v1_m6 = true :=
  checkShardsTotal_of_toList [cnt_v1_m6_s0] [qsum_v1_m6_s0] sizes_v1_m6 qnum_v1_m6 (by decide +kernel)

private lemma check_mono_m6_ranges :
    checkRangesCover 0 (v3FlagsArr 6).size [(0, 216)] = true := by
  decide +kernel

private lemma check_mono_m6_total :
    checkShardsTotal [cnt_mono_m6_s0] [qsum_mono_m6_s0] sizes_mono_m6 qnum_mono_m6 = true :=
  checkShardsTotal_of_toList [cnt_mono_m6_s0] [qsum_mono_m6_s0] sizes_mono_m6 qnum_mono_m6 (by decide +kernel)

private lemma check_bi_m6_ranges :
    checkRangesCover 0 (v3FlagsArr 6).size [(0, 64), (64, 216)] = true := by
  decide +kernel

private lemma check_bi_m6_total :
    checkShardsTotal [cnt_bi_m6_s0, cnt_bi_m6_s1]
      [qsum_bi_m6_s0, qsum_bi_m6_s1] sizes_bi_m6 qnum_bi_m6 = true :=
  checkShardsTotal_of_toList [cnt_bi_m6_s0, cnt_bi_m6_s1]
    [qsum_bi_m6_s0, qsum_bi_m6_s1] sizes_bi_m6 qnum_bi_m6 (by decide +kernel)

private lemma check_rain_m6_ranges :
    checkRangesCover 0 (v3FlagsArr 6).size [(0, 28), (28, 64), (64, 108), (108, 216)] = true := by
  decide +kernel

private lemma check_rain_m6_total :
    checkShardsTotal [cnt_rain_m6_s0, cnt_rain_m6_s1, cnt_rain_m6_s2, cnt_rain_m6_s3]
      [qsum_rain_m6_s0, qsum_rain_m6_s1, qsum_rain_m6_s2, qsum_rain_m6_s3]
      sizes_rain_m6 qnum_rain_m6 = true :=
  checkShardsTotal_of_toList [cnt_rain_m6_s0, cnt_rain_m6_s1, cnt_rain_m6_s2, cnt_rain_m6_s3]
    [qsum_rain_m6_s0, qsum_rain_m6_s1, qsum_rain_m6_s2, qsum_rain_m6_s3]
    sizes_rain_m6 qnum_rain_m6 (by decide +kernel)

/-! ### Finite-Graph Flag + Balance + TB Assembly -/

private noncomputable def k23m6_rawV1 (wsV1 : Array ℤ) (vsV1 : Array (Array ℤ)) (n4 c32 : ℤ) (p : Pat5) : ℤ :=
  ∑ k ∈ Finset.range wsV1.size, wsV1[k]! *
    (n4 * c32 * v1S5Raw 6 (v1CutFn 6 vsV1 k) p + 4 * c32 * v1D4Raw 6 (v1CutFn 6 vsV1 k) p + n4 * v1D3Raw 6 (v1CutFn 6 vsV1 k) p)

private noncomputable def k23m6_rawM (wsM : Array ℤ) (vsM : Array (Array ℤ)) (n4 : ℤ) (p : Pat5) : ℤ :=
  ∑ k ∈ Finset.range wsM.size, wsM[k]! *
    (n4 * v3S5Raw 6 (triMatchMono 6 (by decide)) (v3CutFn 6 vsM k) p + v3D4Raw 6 (triMatchMono 6 (by decide)) (v3CutFn 6 vsM k) p)

private noncomputable def k23m6_rawB (wsB : Array ℤ) (vsB : Array (Array ℤ)) (n4 : ℤ) (p : Pat5) : ℤ :=
  ∑ k ∈ Finset.range wsB.size, wsB[k]! *
    (n4 * v3S5Raw 6 (triMatchBi 6 (by decide)) (v3CutFn 6 vsB k) p + v3D4Raw 6 (triMatchBi 6 (by decide)) (v3CutFn 6 vsB k) p)

private noncomputable def k23m6_rawR (wsR : Array ℤ) (vsR : Array (Array ℤ)) (n4 : ℤ) (p : Pat5) : ℤ :=
  ∑ k ∈ Finset.range wsR.size, wsR[k]! *
    (n4 * v3S5Raw 6 (triMatchRain 6 (by decide)) (v3CutFn 6 vsR k) p + v3D4Raw 6 (triMatchRain 6 (by decide)) (v3CutFn 6 vsR k) p)

private def k23m6_balTerm (yRow : YRowFn) (n4 : ℤ) (p : Pat5) : ℤ :=
  n4 * balA120 6 (yWOfRow yRow) p - balB120 6 (yWOfRow yRow) p

private def k23m6_tbTerm (p : Pat5) : ℤ :=
  571490 - 5000 * dir3CutSum10 p

private noncomputable def k23m6_lhsU (yRow : YRowFn)
    (wsV1 : Array ℤ) (vsV1 : Array (Array ℤ))
    (wsM : Array ℤ) (vsM : Array (Array ℤ))
    (wsB : Array ℤ) (vsB : Array (Array ℤ))
    (wsR : Array ℤ) (vsR : Array (Array ℤ))
    (n4 c32 : ℤ) (p : Pat5) : ℤ :=
  2 * c32 * k23m6_balTerm yRow n4 p + k23m6_rawV1 wsV1 vsV1 n4 c32 p +
  24 * c32 * k23m6_rawM wsM vsM n4 p + 120 * c32 * k23m6_rawB wsB vsB n4 p +
  480 * c32 * k23m6_rawR wsR vsR n4 p + 2 * n4 * c32 * u_coeff_m6 * k23m6_tbTerm p

private lemma k23m6_upp_each
    (hOrbits : ∀ p : Pat5, p.Valid 6 → p.IsRGS → p.IsS5Min →
      checkOrbitK23 yRow_K23_m6 codes_v1_m6 qint_v1_m6
        codes_mono_m6 qint_mono_m6 codes_bi_m6 qint_bi_m6 codes_rain_m6 qint_rain_m6 p = true)
    {n t : ℕ} (c : BalancedColoring n 6 t) (hno : ¬ HasRainbow c graphK23)
    (n4 c32 : ℤ) (hn4_nn : 0 ≤ n4) (hc32_nn : 0 ≤ c32)
    (u : Fin 5 → Fin n) (hu : u ∈ U5 n) :
    k23m6_lhsU yRow_K23_m6 ws_v1_m6 vs_v1_m6 ws_mono_m6 vs_mono_m6
      ws_bi_m6 vs_bi_m6 ws_rain_m6 vs_rain_m6 n4 c32 (extractPat5 c u) ≤
      2 * (n4 * c32 * (-Delta_int_m6) + c32 * M1_int_m6 + n4 * M2_int_m6) := by
  have hu_inj : Function.Injective u := (Finset.mem_filter.mp hu).2
  let p := extractPat5 c u
  have hp : p.Valid 6 := extractPat5_valid c u
  rcases exists_canon5 p hp with ⟨π, σ, hq_val, hq_rgs, hq_min⟩
  let q := (permPat5 π p).map (permFun σ)
  have hno_p : ¬ p.HasRainbow graphK23 := fun hr => hno (hasRainbow_of_extractPat5 hu_inj hr)
  have hno_q : ¬ q.HasRainbow graphK23 :=
    fun hr => hno_p (Pat5.hasRainbow_perm π (Pat5.hasRainbow_recolor (permFun_injective σ) hr))
  have hbool_false : patHasK23Bool q = false := by
    cases hb : patHasK23Bool q with
    | false => rfl
    | true => exact (hno_q (patHasK23_of_bool hb)).elim
  have horb := hOrbits q hq_val hq_rgs hq_min
  unfold checkOrbitK23 at horb
  simp only [hbool_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at horb
  rcases horb with ⟨hc0, he1, he2⟩
  have hbal_eq : k23m6_balTerm yRow_K23_m6 n4 p = k23m6_balTerm yRow_K23_m6 n4 q := by
    dsimp only [k23m6_balTerm, q]
    rw [balA120_recolor, balA120_perm, balB120_recolor, balB120_perm]
  have htb_eq : k23m6_tbTerm p = k23m6_tbTerm q := by
    dsimp only [k23m6_tbTerm, q]
    rw [dir3CutSum10_recolor (permPat5_valid π hp) σ, dir3CutSum10_perm p π]
  have hrawV1_eq : k23m6_rawV1 ws_v1_m6 vs_v1_m6 n4 c32 p = k23m6_rawV1 ws_v1_m6 vs_v1_m6 n4 c32 q := by
    dsimp only [k23m6_rawV1, q]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [v1S5Raw_recolor6 _ σ _ (permPat5_valid π hp), v1S5Raw_perm6,
        v1D4Raw_recolor6 _ σ _ (permPat5_valid π hp), v1D4Raw_perm6,
        v1D3Raw_recolor6 _ σ _ (permPat5_valid π hp), v1D3Raw_perm6]
  have hrawM_eq : k23m6_rawM ws_mono_m6 vs_mono_m6 n4 p = k23m6_rawM ws_mono_m6 vs_mono_m6 n4 q := by
    dsimp only [k23m6_rawM, q]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [v3S5Raw_recolor6 _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3S5Raw_perm6,
        v3D4Raw_recolor6 _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3D4Raw_perm6]
  have hrawB_eq : k23m6_rawB ws_bi_m6 vs_bi_m6 n4 p = k23m6_rawB ws_bi_m6 vs_bi_m6 n4 q := by
    dsimp only [k23m6_rawB, q]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [v3S5Raw_recolor6 _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3S5Raw_perm6,
        v3D4Raw_recolor6 _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3D4Raw_perm6]
  have hrawR_eq : k23m6_rawR ws_rain_m6 vs_rain_m6 n4 p = k23m6_rawR ws_rain_m6 vs_rain_m6 n4 q := by
    dsimp only [k23m6_rawR, q]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [v3S5Raw_recolor6 _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3S5Raw_perm6,
        v3D4Raw_recolor6 _ σ (fun _ _ _ _ => Iff.rfl) _ _ (permPat5_valid π hp), v3D4Raw_perm6]
  have hlhs_pq :
      k23m6_lhsU yRow_K23_m6 ws_v1_m6 vs_v1_m6 ws_mono_m6 vs_mono_m6 ws_bi_m6 vs_bi_m6 ws_rain_m6 vs_rain_m6 n4 c32 p =
      k23m6_lhsU yRow_K23_m6 ws_v1_m6 vs_v1_m6 ws_mono_m6 vs_mono_m6 ws_bi_m6 vs_bi_m6 ws_rain_m6 vs_rain_m6 n4 c32 q := by
    dsimp only [k23m6_lhsU]
    rw [hbal_eq, hrawV1_eq, hrawM_eq, hrawB_eq, hrawR_eq, htb_eq]
  rw [hlhs_pq]
  have hcard_GV1 : Fintype.card (GV1 6) = 1440 := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm]; decide
  have hcard_GM : Fintype.card (GMono 6) = 1440 := by rw [card_GMono (by decide)]; decide
  have hcard_GB : Fintype.card (GBi 6) = 96 := by rw [card_GBi (by decide)]; decide
  have hcard_GR : Fintype.card (GRain 6) = 72 := by rw [card_GRain (by decide)]; decide
  have hv1q := v1_shards_eval_sound 6 (by decide) ws_v1_m6 vs_v1_m6 codes_v1_m6 codes_v1_m6_sorted
    1440 sizes_v1_m6 qnum_v1_m6 qint_v1_m6 sz_v1_m6_eq qint_v1_m6_scale
    [(0, 126)] check_v1_m6_ranges [cnt_v1_m6_s0] [qsum_v1_m6_s0] check_v1_m6_total ⟨rfl, rfl⟩
    (fun idx hidx => by
      match idx with
      | 0 => exact shard_v1_m6_s0_ok
      | _ + 1 => exact (Nat.not_lt_of_ge (Nat.le_add_left 1 _) hidx).elim)
    q hq_val
  have hmq := mono_shards_eval_sound 6 (by decide) ws_mono_m6 vs_mono_m6 codes_mono_m6 codes_mono_m6_sorted
    1440 sizes_mono_m6 qnum_mono_m6 qint_mono_m6 sz_mono_m6_eq qint_mono_m6_scale
    [(0, 216)] check_mono_m6_ranges [cnt_mono_m6_s0] [qsum_mono_m6_s0] check_mono_m6_total ⟨rfl, rfl⟩
    (fun idx hidx => by
      match idx with
      | 0 => exact shard_mono_m6_s0_ok
      | _ + 1 => exact (Nat.not_lt_of_ge (Nat.le_add_left 1 _) hidx).elim)
    codes_bi_m6 qint_bi_m6 codes_rain_m6 qint_rain_m6 q hq_val
  have hbq := bi_shards_eval_sound 6 (by decide) ws_bi_m6 vs_bi_m6 codes_bi_m6 codes_bi_m6_sorted
    1440 sizes_bi_m6 qnum_bi_m6 qint_bi_m6 sz_bi_m6_eq qint_bi_m6_scale
    [(0, 64), (64, 216)] check_bi_m6_ranges
    [cnt_bi_m6_s0, cnt_bi_m6_s1] [qsum_bi_m6_s0, qsum_bi_m6_s1] check_bi_m6_total ⟨rfl, rfl⟩
    (fun idx hidx => by
      match idx with
      | 0 => exact shard_bi_m6_s0_ok
      | 1 => exact shard_bi_m6_s1_ok
      | _ + 2 => exact (Nat.not_lt_of_ge (Nat.le_add_left 2 _) hidx).elim)
    codes_mono_m6 qint_mono_m6 codes_rain_m6 qint_rain_m6 q hq_val
  have hrq := rain_shards_eval_sound 6 (by decide) ws_rain_m6 vs_rain_m6 codes_rain_m6 codes_rain_m6_sorted
    1440 sizes_rain_m6 qnum_rain_m6 qint_rain_m6 sz_rain_m6_eq qint_rain_m6_scale
    [(0, 28), (28, 64), (64, 108), (108, 216)] check_rain_m6_ranges
    [cnt_rain_m6_s0, cnt_rain_m6_s1, cnt_rain_m6_s2, cnt_rain_m6_s3]
    [qsum_rain_m6_s0, qsum_rain_m6_s1, qsum_rain_m6_s2, qsum_rain_m6_s3] check_rain_m6_total ⟨rfl, rfl⟩
    (fun idx hidx => by
      match idx with
      | 0 => exact shard_rain_m6_s0_ok
      | 1 => exact shard_rain_m6_s1_ok
      | 2 => exact shard_rain_m6_s2_ok
      | 3 => exact shard_rain_m6_s3_ok
      | _ + 4 => exact (Nat.not_lt_of_ge (Nat.le_add_left 4 _) hidx).elim)
    codes_mono_m6 qint_mono_m6 codes_bi_m6 qint_bi_m6 q hq_val
  dsimp only at hv1q hmq hbq hrq
  rw [hcard_GV1] at hv1q; rw [hcard_GM] at hmq; rw [hcard_GB] at hbq; rw [hcard_GR] at hrq
  norm_num only at hv1q hmq hbq hrq
  set ev1 := evalV1Pat5 6 (by decide) codes_v1_m6 qint_v1_m6 q
  set ev3 := evalV3Pat5 6 (by decide) codes_mono_m6 qint_mono_m6 codes_bi_m6 qint_bi_m6 codes_rain_m6 qint_rain_m6 q
  set sV1_15 := ∑ k ∈ Finset.range ws_v1_m6.size, ws_v1_m6[k]! * v1S5Raw 6 (v1CutFn 6 vs_v1_m6 k) q
  set sV1_60 := ∑ k ∈ Finset.range ws_v1_m6.size, ws_v1_m6[k]! * v1D4Raw 6 (v1CutFn 6 vs_v1_m6 k) q
  set sV1_30 := ∑ k ∈ Finset.range ws_v1_m6.size, ws_v1_m6[k]! * v1D3Raw 6 (v1CutFn 6 vs_v1_m6 k) q
  have hv1q_1 := hv1q.1; have hv1q_21 := hv1q.2.1; have hv1q_22 := hv1q.2.2
  have hv1_1 : sV1_15 = 4 * ev1.1 := by omega
  have hv1_2 : sV1_60 = ev1.2.1 := by omega
  have hv1_3 : sV1_30 = 2 * ev1.2.2 := by omega
  have h1v1 : k23m6_rawV1 ws_v1_m6 vs_v1_m6 n4 c32 q = 2 * (n4 * c32 * (2 * ev1.1) + c32 * (2 * ev1.2.1) + n4 * ev1.2.2) := by
    dsimp only [k23m6_rawV1]
    have hexp : ∑ k ∈ Finset.range ws_v1_m6.size, ws_v1_m6[k]! *
          (n4 * c32 * v1S5Raw 6 (v1CutFn 6 vs_v1_m6 k) q + 4 * c32 * v1D4Raw 6 (v1CutFn 6 vs_v1_m6 k) q + n4 * v1D3Raw 6 (v1CutFn 6 vs_v1_m6 k) q) =
        n4 * c32 * sV1_15 + 4 * c32 * sV1_60 + n4 * sV1_30 := by
      dsimp only [sV1_15, sV1_60, sV1_30]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, hv1_1, hv1_2, hv1_3]; ring
  set sM_5 := ∑ k ∈ Finset.range ws_mono_m6.size, ws_mono_m6[k]! * v3S5Raw 6 (triMatchMono 6 (by decide)) (v3CutFn 6 vs_mono_m6 k) q
  set sM_4 := ∑ k ∈ Finset.range ws_mono_m6.size, ws_mono_m6[k]! * v3D4Raw 6 (triMatchMono 6 (by decide)) (v3CutFn 6 vs_mono_m6 k) q
  have hmq_1 := hmq.1; have hmq_2 := hmq.2
  have hsM_4_2 : ∑ k ∈ Finset.range ws_mono_m6.size, ws_mono_m6[k]! * (2 * v3D4Raw 6 (triMatchMono 6 (by decide)) (v3CutFn 6 vs_mono_m6 k) q) = 2 * sM_4 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsM_4_2] at hmq_2
  have hm_1 : sM_5 = ev3.1.1 := by omega
  have hm_2 : 2 * sM_4 = ev3.1.2 := by omega
  have h24m : 24 * c32 * k23m6_rawM ws_mono_m6 vs_mono_m6 n4 q = 2 * (n4 * c32 * (12 * ev3.1.1) + c32 * (6 * ev3.1.2)) := by
    dsimp only [k23m6_rawM]
    have hexp : 24 * c32 * ∑ k ∈ Finset.range ws_mono_m6.size, ws_mono_m6[k]! *
          (n4 * v3S5Raw 6 (triMatchMono 6 (by decide)) (v3CutFn 6 vs_mono_m6 k) q + v3D4Raw 6 (triMatchMono 6 (by decide)) (v3CutFn 6 vs_mono_m6 k) q) =
        12 * c32 * (2 * n4 * sM_5 + (2 * sM_4)) := by
      dsimp only [sM_5, sM_4]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, hm_1, hm_2]; ring
  set sB_5 := ∑ k ∈ Finset.range ws_bi_m6.size, ws_bi_m6[k]! * v3S5Raw 6 (triMatchBi 6 (by decide)) (v3CutFn 6 vs_bi_m6 k) q
  set sB_4 := ∑ k ∈ Finset.range ws_bi_m6.size, ws_bi_m6[k]! * v3D4Raw 6 (triMatchBi 6 (by decide)) (v3CutFn 6 vs_bi_m6 k) q
  have hbq_1 := hbq.1; have hbq_2 := hbq.2
  have hsB_4_2 : ∑ k ∈ Finset.range ws_bi_m6.size, ws_bi_m6[k]! * (2 * v3D4Raw 6 (triMatchBi 6 (by decide)) (v3CutFn 6 vs_bi_m6 k) q) = 2 * sB_4 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsB_4_2] at hbq_2
  have hb_1 : 15 * sB_5 = ev3.2.1.1 := by omega
  have hb_2 : 30 * sB_4 = ev3.2.1.2 := by omega
  have h120b : 120 * c32 * k23m6_rawB ws_bi_m6 vs_bi_m6 n4 q = 2 * (n4 * c32 * (4 * ev3.2.1.1) + c32 * (2 * ev3.2.1.2)) := by
    dsimp only [k23m6_rawB]
    have hexp : 120 * c32 * ∑ k ∈ Finset.range ws_bi_m6.size, ws_bi_m6[k]! *
          (n4 * v3S5Raw 6 (triMatchBi 6 (by decide)) (v3CutFn 6 vs_bi_m6 k) q + v3D4Raw 6 (triMatchBi 6 (by decide)) (v3CutFn 6 vs_bi_m6 k) q) =
        4 * c32 * (2 * n4 * (15 * sB_5) + (30 * sB_4)) := by
      dsimp only [sB_5, sB_4]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, hb_1, hb_2]; ring
  set sR_5 := ∑ k ∈ Finset.range ws_rain_m6.size, ws_rain_m6[k]! * v3S5Raw 6 (triMatchRain 6 (by decide)) (v3CutFn 6 vs_rain_m6 k) q
  set sR_4 := ∑ k ∈ Finset.range ws_rain_m6.size, ws_rain_m6[k]! * v3D4Raw 6 (triMatchRain 6 (by decide)) (v3CutFn 6 vs_rain_m6 k) q
  have hrq_1 := hrq.1; have hrq_2 := hrq.2
  have hsR_4_2 : ∑ k ∈ Finset.range ws_rain_m6.size, ws_rain_m6[k]! * (2 * v3D4Raw 6 (triMatchRain 6 (by decide)) (v3CutFn 6 vs_rain_m6 k) q) = 2 * sR_4 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsR_4_2] at hrq_2
  have hr_1 : 20 * sR_5 = ev3.2.2.1 := by omega
  have hr_2 : 40 * sR_4 = ev3.2.2.2 := by omega
  have h480r : 480 * c32 * k23m6_rawR ws_rain_m6 vs_rain_m6 n4 q = 2 * (n4 * c32 * (12 * ev3.2.2.1) + c32 * (6 * ev3.2.2.2)) := by
    dsimp only [k23m6_rawR]
    have hexp : 480 * c32 * ∑ k ∈ Finset.range ws_rain_m6.size, ws_rain_m6[k]! *
          (n4 * v3S5Raw 6 (triMatchRain 6 (by decide)) (v3CutFn 6 vs_rain_m6 k) q + v3D4Raw 6 (triMatchRain 6 (by decide)) (v3CutFn 6 vs_rain_m6 k) q) =
        12 * c32 * (2 * n4 * (20 * sR_5) + (40 * sR_4)) := by
      dsimp only [sR_5, sR_4]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, hr_1, hr_2]; ring
  have hbal_fast : k23m6_balTerm yRow_K23_m6 n4 q = n4 * (6 * (balAB20Fast 6 yRow_K23_m6 q).1) - 6 * (balAB20Fast 6 yRow_K23_m6 q).2 := by
    dsimp only [k23m6_balTerm]
    rw [balAB20Fast_eq 6 yRow_K23_m6 yRow_K23_m6_s3 q, balA120_eq_six_mul_fast, balB120_eq_six_mul_fast]
  have hlhs_eq :
      k23m6_lhsU yRow_K23_m6 ws_v1_m6 vs_v1_m6 ws_mono_m6 vs_mono_m6 ws_bi_m6 vs_bi_m6 ws_rain_m6 vs_rain_m6 n4 c32 q =
      2 * (n4 * c32 * (6 * (balAB20Fast 6 yRow_K23_m6 q).1 + (2 * ev1.1 + 12 * ev3.1.1 + 4 * ev3.2.1.1 + 12 * ev3.2.2.1) +
          u_coeff_m6 * k23m6_tbTerm q) +
        c32 * (-6 * (balAB20Fast 6 yRow_K23_m6 q).2 + (2 * ev1.2.1 + 6 * ev3.1.2 + 2 * ev3.2.1.2 + 6 * ev3.2.2.2)) +
        n4 * ev1.2.2) := by
    dsimp only [k23m6_lhsU]
    rw [hbal_fast, h1v1, h24m, h120b, h480r]
    ring
  rw [hlhs_eq]
  have hmul :
      n4 * c32 * (6 * (balAB20Fast 6 yRow_K23_m6 q).1 + (2 * ev1.1 + 12 * ev3.1.1 + 4 * ev3.2.1.1 + 12 * ev3.2.2.1) +
          u_coeff_m6 * k23m6_tbTerm q) +
        c32 * (-6 * (balAB20Fast 6 yRow_K23_m6 q).2 + (2 * ev1.2.1 + 6 * ev3.1.2 + 2 * ev3.2.1.2 + 6 * ev3.2.2.2)) +
        n4 * ev1.2.2 ≤
      n4 * c32 * (-Delta_int_m6) + c32 * M1_int_m6 + n4 * M2_int_m6 := by
    have h1 := mul_le_mul_of_nonneg_left hc0 (mul_nonneg hn4_nn hc32_nn)
    have h2 := mul_le_mul_of_nonneg_left he1 hc32_nn
    have h3 := mul_le_mul_of_nonneg_left he2 hn4_nn
    dsimp only [k23m6_tbTerm]
    linarith only [h1, h2, h3]
  linarith

/-! ### Main Theorems: Rainbow `K_{2,3}` at `m = 6` -/

/-- Every balanced 6-coloring of `K_n` with `n = 6t + 1 ≥ 6288` contains a rainbow `K_{2,3}`. -/
theorem hasRainbow_K23_m6_n {n t : ℕ} (c : BalancedColoring n 6 t)
    (hn : n = 6 * t + 1) (hn6288 : 6288 ≤ n) :
    HasRainbow c graphK23 := by
  by_contra hno
  have hTree := orbitsTree6_all_of_quarters k23m6_check_q0 k23m6_check_q1 k23m6_check_q2 k23m6_check_q3
    k23m6_check_r k23m6_check_rL k23m6_check_rR
  have hOrbits : ∀ p : Pat5, p.Valid 6 → p.IsRGS → p.IsS5Min →
      checkOrbitK23 yRow_K23_m6 codes_v1_m6 qint_v1_m6
        codes_mono_m6 qint_mono_m6 codes_bi_m6 qint_bi_m6 codes_rain_m6 qint_rain_m6 p = true :=
    fun p hp hrgs hmin => Pat5Tree.all_sound hTree p (mem_of_checkRGSWitness orbits6_complete p hp hrgs hmin)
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
  have hsum_bal : ∑ u ∈ U5 n, 2 * c32 * k23m6_balTerm yRow_K23_m6 n4 (extractPat5 c u) = 0 := by
    rw [← Finset.mul_sum]
    dsimp only [k23m6_balTerm]
    rw [sum_balance_eq_zero c hn hn5 (yWOfRow yRow_K23_m6), mul_zero]
  have hsum_v1 : 0 ≤ ∑ u ∈ U5 n, k23m6_rawV1 ws_v1_m6 vs_v1_m6 n4 c32 (extractPat5 c u) := by
    dsimp only [k23m6_rawV1]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_
    rw [← Finset.mul_sum]
    exact mul_nonneg (ws_v1_m6_nonneg k (Finset.mem_range.mp hk))
      (sum_v1_psd_nonneg c hn5 (v1CutFn 6 vs_v1_m6 k) (v1CutFn_symm 6 vs_v1_m6 k))
  have hsum_m : 0 ≤ ∑ u ∈ U5 n, 24 * c32 * k23m6_rawM ws_mono_m6 vs_mono_m6 n4 (extractPat5 c u) := by
    rw [← Finset.mul_sum]
    refine mul_nonneg (by omega) ?_
    dsimp only [k23m6_rawM]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_
    rw [← Finset.mul_sum]
    exact mul_nonneg (ws_mono_m6_nonneg k (Finset.mem_range.mp hk))
      (sum_v3_psd_nonneg c hn5 (triMatchMono 6 (by decide)) (v3CutFn 6 vs_mono_m6 k))
  have hsum_b : 0 ≤ ∑ u ∈ U5 n, 120 * c32 * k23m6_rawB ws_bi_m6 vs_bi_m6 n4 (extractPat5 c u) := by
    rw [← Finset.mul_sum]
    refine mul_nonneg (by omega) ?_
    dsimp only [k23m6_rawB]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_
    rw [← Finset.mul_sum]
    exact mul_nonneg (ws_bi_m6_nonneg k (Finset.mem_range.mp hk))
      (sum_v3_psd_nonneg c hn5 (triMatchBi 6 (by decide)) (v3CutFn 6 vs_bi_m6 k))
  have hsum_r : 0 ≤ ∑ u ∈ U5 n, 480 * c32 * k23m6_rawR ws_rain_m6 vs_rain_m6 n4 (extractPat5 c u) := by
    rw [← Finset.mul_sum]
    refine mul_nonneg (by omega) ?_
    dsimp only [k23m6_rawR]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_
    rw [← Finset.mul_sum]
    exact mul_nonneg (ws_rain_m6_nonneg k (Finset.mem_range.mp hk))
      (sum_v3_psd_nonneg c hn5 (triMatchRain 6 (by decide)) (v3CutFn 6 vs_rain_m6 k))
  have hsum_tb :
      -(2 * n4 * c32 * Ctb_int_m6 * (n : ℤ) * (n - 1) *
          (((n - 1 : ℤ) ^ 3) - (n - 2 : ℤ) * (n - 3) * (n - 4))) ≤
      ∑ u ∈ U5 n, 2 * n4 * c32 * u_coeff_m6 * k23m6_tbTerm (extractPat5 c u) := by
    have htb0 := sum_U5_dir3_tb_nonneg c hn hn5 hno
    have hcoef_nn : 0 ≤ 2 * n4 * c32 * u_coeff_m6 := by
      have hu_pos : (0 : ℤ) ≤ u_coeff_m6 := by decide
      positivity
    have hmul := mul_nonneg hcoef_nn htb0
    have hCtb : 10 * 557149 * u_coeff_m6 = Ctb_int_m6 := by decide
    rw [← Finset.mul_sum]
    dsimp only [k23m6_tbTerm]
    have heq : 2 * n4 * c32 * u_coeff_m6 *
        (∑ u ∈ U5 n, (571490 - 5000 * dir3CutSum10 (extractPat5 c u)) +
          10 * 557149 * (n : ℤ) * (n - 1) * (((n - 1 : ℤ) ^ 3) - (n - 2 : ℤ) * (n - 3) * (n - 4))) =
        2 * n4 * c32 * u_coeff_m6 * (∑ u ∈ U5 n, (571490 - 5000 * dir3CutSum10 (extractPat5 c u))) +
        2 * n4 * c32 * Ctb_int_m6 * (n : ℤ) * (n - 1) * (((n - 1 : ℤ) ^ 3) - (n - 2 : ℤ) * (n - 3) * (n - 4)) := by
      rw [← hCtb]; ring
    rw [heq] at hmul
    linarith only [hmul]
  have hlow :
      -(2 * n4 * c32 * Ctb_int_m6 * (n : ℤ) * (n - 1) *
          (((n - 1 : ℤ) ^ 3) - (n - 2 : ℤ) * (n - 3) * (n - 4))) ≤
      ∑ u ∈ U5 n, k23m6_lhsU yRow_K23_m6 ws_v1_m6 vs_v1_m6 ws_mono_m6 vs_mono_m6
        ws_bi_m6 vs_bi_m6 ws_rain_m6 vs_rain_m6 n4 c32 (extractPat5 c u) := by
    dsimp only [k23m6_lhsU]
    simp only [Finset.sum_add_distrib]
    linarith only [hsum_bal, hsum_v1, hsum_m, hsum_b, hsum_r, hsum_tb]
  have hupp_each : ∀ u ∈ U5 n,
      k23m6_lhsU yRow_K23_m6 ws_v1_m6 vs_v1_m6 ws_mono_m6 vs_mono_m6
        ws_bi_m6 vs_bi_m6 ws_rain_m6 vs_rain_m6 n4 c32 (extractPat5 c u) ≤
      2 * (n4 * c32 * (-Delta_int_m6) + c32 * M1_int_m6 + n4 * M2_int_m6) :=
    fun u hu => k23m6_upp_each hOrbits c hno n4 c32 hn4_pos.le hc32_pos.le u hu
  have hupp_sum :
      ∑ u ∈ U5 n, k23m6_lhsU yRow_K23_m6 ws_v1_m6 vs_v1_m6 ws_mono_m6 vs_mono_m6
        ws_bi_m6 vs_bi_m6 ws_rain_m6 vs_rain_m6 n4 c32 (extractPat5 c u) ≤
      ((n : ℤ) * (n - 1) * (n - 2) * (n - 3) * (n - 4)) *
        (2 * (n4 * c32 * (-Delta_int_m6) + c32 * M1_int_m6 + n4 * M2_int_m6)) := by
    calc ∑ u ∈ U5 n, k23m6_lhsU yRow_K23_m6 ws_v1_m6 vs_v1_m6 ws_mono_m6 vs_mono_m6
            ws_bi_m6 vs_bi_m6 ws_rain_m6 vs_rain_m6 n4 c32 (extractPat5 c u)
        ≤ ∑ _u ∈ U5 n, (2 * (n4 * c32 * (-Delta_int_m6) + c32 * M1_int_m6 + n4 * M2_int_m6)) :=
          Finset.sum_le_sum hupp_each
      _ = ((U5 n).card : ℤ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((n : ℤ) * (n - 1) * (n - 2) * (n - 3) * (n - 4)) * _ := by rw [card_U5_eq hn5]
  have harith := k23m6_thresh_arith hn6288
  dsimp only [n4, c32] at harith hlow hupp_sum
  linarith only [hlow, hupp_sum, harith]

/-- Every balanced 6-coloring of `K_{6t+1}` with `t ≥ 1048` (`n = 6t + 1 ≥ 6289`) contains a rainbow `K_{2,3}`. -/
theorem hasRainbow_K23_m6 {n t : ℕ} (c : BalancedColoring n 6 t)
    (hn : n = 6 * t + 1) (ht : 1048 ≤ t) :
    HasRainbow c graphK23 :=
  hasRainbow_K23_m6_n c hn (by omega)

end Erdos811
