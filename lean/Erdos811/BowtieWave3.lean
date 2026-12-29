/-
  Erdos811/BowtieWave3.lean — Wave 3b: `rain`-Only Pure-Kernel Bowtie (m = 6) Theorems

  Reuses `Erdos811.BowtieStability` (`rainEvalPack6`, `rainEvalPack6_eq`, `patIsW33Fast_iff_prop`,
  `pat5Tree_all_of_chunks32`) with zero new block machinery to prove two exact 4-cut
  `rain`-only theorems matching `research/v2_5/certs/cert_bowtie_wave3_rain_lean.json`:

  1. `bowtie_w33_ge_3_20`:
     For EVERY balanced 6-coloring of `K_{6t+1}` (`t ≥ 1`, ZERO exceptions!) avoiding rainbow
     `Bowtie`, at least `3 / 20 = 0.15` of all ordered 5-tuples belong to `W_cut(3,3)`
     (250× stronger than Wave 2's `3 / 5000 = 0.0006`).
  2. `hasRainbow_Bowtie_of_W33_M0`:
     For every balanced 6-coloring of `K_{6t+1}` (`t ≥ 377`, `n ≥ 2263`)
     with all ordered 5-tuples in `W_cut(3,3)` and zero monochromatic triangles (`M = 0`),
     a rainbow `Bowtie` exists.

  Both theorems include direct Google DeepMind `FormalConjectures` `TopEdgeLabeling` bridges.
  Pure kernel: 0 `sorry`, 0 `native_decide`, 0 `maxHeartbeats`, standard axioms only.
-/
import Erdos811.BowtieStability

namespace Erdos811.BowtieWave3

open Erdos811 Erdos811.BowtieStability Finset

/-! ### Section 1: Monochromatic Triangle Predicate & Soundness -/

def HasMonoTri {n m t : ℕ} (c : BalancedColoring n m t) : Prop :=
  ∃ a b d : Fin n, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ c.color a b = c.color a d ∧ c.color a b = c.color b d

def patHasMonoTriFast (p : Pat5) : Bool :=
  (p.e0 == p.e1 && p.e0 == p.e4) ||
  (p.e0 == p.e2 && p.e0 == p.e5) ||
  (p.e0 == p.e3 && p.e0 == p.e6) ||
  (p.e1 == p.e2 && p.e1 == p.e7) ||
  (p.e1 == p.e3 && p.e1 == p.e8) ||
  (p.e2 == p.e3 && p.e2 == p.e9) ||
  (p.e4 == p.e5 && p.e4 == p.e7) ||
  (p.e4 == p.e6 && p.e4 == p.e8) ||
  (p.e5 == p.e6 && p.e5 == p.e9) ||
  (p.e7 == p.e8 && p.e7 == p.e9)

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
    apply permFun_injective σ
    rw [Pat5.edge_map _ _ hab, Pat5.edge_map _ _ had] at he1
    exact he1
  have h2 : (permPat5 π (extractPat5 c u)).edge a b = (permPat5 π (extractPat5 c u)).edge b d := by
    apply permFun_injective σ
    rw [Pat5.edge_map _ _ hab, Pat5.edge_map _ _ hbd] at he2
    exact he2
  rw [permPat5_edge π _ hab, permPat5_edge π _ had,
      extractPat5_edge c u (π.injective.ne hab),
      extractPat5_edge c u (π.injective.ne had)] at h1
  rw [permPat5_edge π _ hab, permPat5_edge π _ hbd,
      extractPat5_edge c u (π.injective.ne hab),
      extractPat5_edge c u (π.injective.ne hbd)] at h2
  exact ⟨u (π a), u (π b), u (π d),
    hu.ne (π.injective.ne hab), hu.ne (π.injective.ne had), hu.ne (π.injective.ne hbd),
    Fin.ext h1, Fin.ext h2⟩

/-! ### Section 2: Cert 1 — `Bowtie_W33_ge_3_20` (4 `rain` cuts, `t ≥ 1` zero exceptions) -/

def S_W33_3_20 : ℤ := 208170

def yRow_W33_3_20 (r1 r2 r3 r4 r5 : ℕ) : Option (Vec7 ℤ) :=
  match r1 with
  | 0 =>
    match r2 with
    | 0 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 1 => some ⟨0, -439, 20871, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, -439, 20871, 0, 0, 0, 0⟩
          | 1 => some ⟨-21569, 77213, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, -12903, -12903, 0, 0, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, -439, 20871, 0, 0, 0, 0⟩
          | 1 => some ⟨-21569, 77213, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, -12903, -12903, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨-21569, 77213, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 8003, -41422, 0, 0, 0, 0⟩
          | 2 => some ⟨47847, 0, -27699, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, -12903, -12903, 0, 0, 0, 0⟩
          | 1 => some ⟨47847, 0, -27699, 0, 0, 0, 0⟩
          | 2 => some ⟨47847, -27699, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨48648, 0, 0, 0, -35686, 0, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, -14539, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 10457, -11450, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 23351, -23427, -19216, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 10457, -11450, 0, 0, 0, 0⟩
          | 2 => some ⟨-212, 12228, -14054, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 23351, -23427, -19216, 0, 0, 0⟩
          | 1 => some ⟨-212, 12228, -14054, 0, 0, 0, 0⟩
          | 2 => some ⟨30902, -2840, 0, 13931, 0, 0, 0⟩
          | 3 => some ⟨0, 20024, 0, 0, -24341, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨-5591, 3644, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨-7726, 0, 1612, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 27046, -6985, -8361, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨-7726, 0, 1612, 0, 0, 0, 0⟩
          | 1 => some ⟨98150, -16, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨-2149, 0, 0, 8100, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 27046, -6985, -8361, 0, 0, 0⟩
          | 1 => some ⟨-2149, 0, 0, 8100, 0, 0, 0⟩
          | 2 => some ⟨24320, 0, -12862, 18628, 0, 0, 0⟩
          | 3 => some ⟨45159, 25765, 0, 0, -57003, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨18828, -30207, 42, 0, 0, 0, 0⟩
          | 1 => some ⟨8398, 0, -2099, 12124, 0, 0, 0⟩
          | 2 => some ⟨16018, 0, -13677, -1743, 0, 0, 0⟩
          | 3 => some ⟨0, 25603, -8913, 5236, -18774, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨8398, 0, -2099, 12124, 0, 0, 0⟩
          | 1 => some ⟨41546, 16361, -5259, 0, 0, 0, 0⟩
          | 2 => some ⟨-10374, 2851, -21726, 0, 0, 0, 0⟩
          | 3 => some ⟨39894, 3870, -1362, 0, -36673, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨16018, 0, -13677, -1743, 0, 0, 0⟩
          | 1 => some ⟨-10374, 2851, -21726, 0, 0, 0, 0⟩
          | 2 => some ⟨-3422, 1272, 1640, 0, 0, 0, 0⟩
          | 3 => some ⟨-1160, 10432, -11877, 0, 6902, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 25603, -8913, 5236, -18774, 0, 0⟩
          | 1 => some ⟨39894, 3870, -1362, 0, -36673, 0, 0⟩
          | 2 => some ⟨-1160, 10432, -11877, 0, 6902, 0, 0⟩
          | 3 => some ⟨25943, 0, 0, -2024, 6430, 0, 0⟩
          | 4 => some ⟨36406, -3451, 0, 23945, 23945, -27448, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | 1 =>
    match r2 with
    | 0 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, -14539, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 10457, -11450, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 23351, -23427, -19216, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨-5591, 3644, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨-7726, 0, 1612, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 27046, -6985, -8361, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨18828, -30207, 42, 0, 0, 0, 0⟩
          | 1 => some ⟨8398, 0, -2099, 12124, 0, 0, 0⟩
          | 2 => some ⟨16018, 0, -13677, -1743, 0, 0, 0⟩
          | 3 => some ⟨0, 25603, -8913, 5236, -18774, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 10457, -11450, 0, 0, 0, 0⟩
          | 2 => some ⟨-212, 12228, -14054, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨-7726, 0, 1612, 0, 0, 0, 0⟩
          | 1 => some ⟨98150, -16, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨-2149, 0, 0, 8100, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨8398, 0, -2099, 12124, 0, 0, 0⟩
          | 1 => some ⟨41546, 16361, -5259, 0, 0, 0, 0⟩
          | 2 => some ⟨-10374, 2851, -21726, 0, 0, 0, 0⟩
          | 3 => some ⟨39894, 3870, -1362, 0, -36673, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 23351, -23427, -19216, 0, 0, 0⟩
          | 1 => some ⟨-212, 12228, -14054, 0, 0, 0, 0⟩
          | 2 => some ⟨30902, -2840, 0, 13931, 0, 0, 0⟩
          | 3 => some ⟨0, 20024, 0, 0, -24341, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 27046, -6985, -8361, 0, 0, 0⟩
          | 1 => some ⟨-2149, 0, 0, 8100, 0, 0, 0⟩
          | 2 => some ⟨24320, 0, -12862, 18628, 0, 0, 0⟩
          | 3 => some ⟨45159, 25765, 0, 0, -57003, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨16018, 0, -13677, -1743, 0, 0, 0⟩
          | 1 => some ⟨-10374, 2851, -21726, 0, 0, 0, 0⟩
          | 2 => some ⟨-3422, 1272, 1640, 0, 0, 0, 0⟩
          | 3 => some ⟨-1160, 10432, -11877, 0, 6902, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 25603, 5236, -8913, -18774, 0, 0⟩
          | 1 => some ⟨39894, 3870, 0, -1362, -36673, 0, 0⟩
          | 2 => some ⟨25943, 0, -2024, 0, 6430, 0, 0⟩
          | 3 => some ⟨-1160, 10432, 0, -11877, 6902, 0, 0⟩
          | 4 => some ⟨36406, -3451, 23945, 0, 23945, -27448, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨-16, 98150, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨16361, 41546, -5259, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, -7726, 1612, 0, 0, 0, 0⟩
          | 1 => some ⟨10457, 0, -11450, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 8398, -2099, 12124, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, -2149, 0, 8100, 0, 0, 0⟩
          | 1 => some ⟨12228, -212, -14054, 0, 0, 0, 0⟩
          | 2 => some ⟨2851, -10374, -21726, 0, 0, 0, 0⟩
          | 3 => some ⟨3870, 39894, 0, -1362, -36673, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, -7726, 1612, 0, 0, 0, 0⟩
          | 1 => some ⟨10457, 0, -11450, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 8398, -2099, 12124, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨3644, -5591, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -14539, 0, 0, 0, 0⟩
          | 2 => some ⟨-30207, 18828, 42, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨27046, 0, -6985, -8361, 0, 0, 0⟩
          | 1 => some ⟨23351, 0, -23427, -19216, 0, 0, 0⟩
          | 2 => some ⟨0, 16018, -13677, -1743, 0, 0, 0⟩
          | 3 => some ⟨25603, 0, 5236, -8913, -18774, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, -2149, 0, 8100, 0, 0, 0⟩
          | 1 => some ⟨12228, -212, -14054, 0, 0, 0, 0⟩
          | 2 => some ⟨2851, -10374, -21726, 0, 0, 0, 0⟩
          | 3 => some ⟨3870, 39894, 0, -1362, -36673, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨27046, 0, -6985, -8361, 0, 0, 0⟩
          | 1 => some ⟨23351, 0, -23427, -19216, 0, 0, 0⟩
          | 2 => some ⟨0, 16018, -13677, -1743, 0, 0, 0⟩
          | 3 => some ⟨25603, 0, 5236, -8913, -18774, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 24320, -12862, 18628, 0, 0, 0⟩
          | 1 => some ⟨-2840, 30902, 0, 13931, 0, 0, 0⟩
          | 2 => some ⟨1272, -3422, 1640, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 25943, -2024, 0, 6430, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨25765, 45159, 0, 0, -57003, 0, 0⟩
          | 1 => some ⟨20024, 0, 0, 0, -24341, 0, 0⟩
          | 2 => some ⟨10432, -1160, -11877, 0, 6902, 0, 0⟩
          | 3 => some ⟨10432, -1160, 0, -11877, 6902, 0, 0⟩
          | 4 => some ⟨-3451, 36406, 23945, 23945, 0, -27448, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 2 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 18398, 18398, -5556, 0, 0, 0⟩
          | 1 => some ⟨38606, 19684, -22568, 0, 0, 0, 0⟩
          | 2 => some ⟨38606, -22568, 19684, 0, 0, 0, 0⟩
          | 3 => some ⟨13151, 5392, 5392, -2651, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨4906, 0, -17326, -5245, 0, 0, 0⟩
          | 1 => some ⟨5807, -15285, 0, -6951, 0, 0, 0⟩
          | 2 => some ⟨0, -17442, 0, 6215, 0, 0, 0⟩
          | 3 => some ⟨-6017, 13358, 28005, 0, -44762, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨-15285, 0, 5807, -6951, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, 16553, 0, 0, 0⟩
          | 2 => some ⟨19684, -22568, 38606, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 19017, 0, 17519, -19509, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨4494, 0, 9505, -1203, -10968, 0, 0⟩
          | 1 => some ⟨0, 0, 19017, 17519, -19509, 0, 0⟩
          | 2 => some ⟨0, 22162, 0, 0, -4055, 0, 0⟩
          | 3 => some ⟨408, -5697, 7017, 0, -26559, 0, 0⟩
          | 4 => some ⟨26258, 0, -7653, 10439, 17277, -42529, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨-15285, 5807, 0, -6951, 0, 0, 0⟩
          | 1 => some ⟨19684, 38606, -22568, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, 16553, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 19017, 17519, -19509, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 4906, -17326, -5245, 0, 0, 0⟩
          | 1 => some ⟨18398, 0, 18398, -5556, 0, 0, 0⟩
          | 2 => some ⟨0, -15285, 5807, -6951, 0, 0, 0⟩
          | 3 => some ⟨0, 4494, 9505, -1203, -10968, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨-17442, 0, 0, 6215, 0, 0, 0⟩
          | 1 => some ⟨-22568, 38606, 19684, 0, 0, 0, 0⟩
          | 2 => some ⟨-22568, 19684, 38606, 0, 0, 0, 0⟩
          | 3 => some ⟨22162, 0, 0, 0, -4055, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨13358, -6017, 28005, 0, -44762, 0, 0⟩
          | 1 => some ⟨5392, 13151, 5392, -2651, 0, 0, 0⟩
          | 2 => some ⟨19017, 0, 0, 17519, -19509, 0, 0⟩
          | 3 => some ⟨-5697, 408, 7017, 0, -26559, 0, 0⟩
          | 4 => some ⟨0, 26258, -7653, 17277, 10439, -42529, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨4906, -17326, 0, -5245, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -17442, 6215, 0, 0, 0⟩
          | 2 => some ⟨5807, 0, -15285, -6951, 0, 0, 0⟩
          | 3 => some ⟨-6017, 28005, 13358, 0, -44762, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨11861, 11861, 11861, 0, 0, 0, 0⟩
          | 1 => some ⟨-17326, 4906, 0, -5245, 0, 0, 0⟩
          | 2 => some ⟨-17326, 0, 4906, -5245, 0, 0, 0⟩
          | 3 => some ⟨-5138, 22825, 22825, 0, -31846, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, -17326, 4906, -5245, 0, 0, 0⟩
          | 1 => some ⟨0, 5807, -15285, -6951, 0, 0, 0⟩
          | 2 => some ⟨18398, 18398, 0, -5556, 0, 0, 0⟩
          | 3 => some ⟨0, 9505, 4494, -1203, -10968, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨22825, -5138, 22825, 0, -31846, 0, 0⟩
          | 1 => some ⟨28005, -6017, 13358, 0, -44762, 0, 0⟩
          | 2 => some ⟨9505, 0, 4494, -1203, -10968, 0, 0⟩
          | 3 => some ⟨0, 0, 12374, -13272, -67000, 0, 0⟩
          | 4 => some ⟨0, 0, 20511, -10828, -10828, -56588, 0⟩
          | _ => none
        | _ => none
      | 3 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨4494, 9505, 0, -1203, -10968, 0, 0⟩
          | 1 => some ⟨0, 0, 22162, 0, -4055, 0, 0⟩
          | 2 => some ⟨0, 19017, 0, 17519, -19509, 0, 0⟩
          | 3 => some ⟨408, 7017, -5697, 0, -26559, 0, 0⟩
          | 4 => some ⟨26258, -7653, 0, 10439, 17277, -42529, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨22825, 22825, -5138, 0, -31846, 0, 0⟩
          | 1 => some ⟨9505, 4494, 0, -1203, -10968, 0, 0⟩
          | 2 => some ⟨28005, 13358, -6017, 0, -44762, 0, 0⟩
          | 3 => some ⟨0, 12374, 0, -13272, -67000, 0, 0⟩
          | 4 => some ⟨0, 20511, 0, -10828, -10828, -56588, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨13358, 28005, -6017, 0, -44762, 0, 0⟩
          | 1 => some ⟨19017, 0, 0, 17519, -19509, 0, 0⟩
          | 2 => some ⟨5392, 5392, 13151, -2651, 0, 0, 0⟩
          | 3 => some ⟨-5697, 7017, 408, 0, -26559, 0, 0⟩
          | 4 => some ⟨0, -7653, 26258, 17277, 10439, -42529, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨12374, 0, 0, -13272, -67000, 0, 0⟩
          | 1 => some ⟨7017, 408, -5697, 0, -26559, 0, 0⟩
          | 2 => some ⟨7017, -5697, 408, 0, -26559, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 6061, -90873, 0, 0⟩
          | 4 => some ⟨40601, 9857, 9857, 0, -2519, -36458, 0⟩
          | _ => none
        | 4 =>
          match r5 with
          | 0 => some ⟨20511, 0, 0, -10828, -10828, -56588, 0⟩
          | 1 => some ⟨-7653, 26258, 0, 10439, 17277, -42529, 0⟩
          | 2 => some ⟨-7653, 0, 26258, 17277, 10439, -42529, 0⟩
          | 3 => some ⟨9857, 40601, 9857, 0, -2519, -36458, 0⟩
          | 4 => some ⟨9857, 9857, 40601, -2519, 0, -36458, 0⟩
          | 5 => some ⟨0, 0, 0, 4665, 4665, 4665, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

def ws_W33_3_20 : ℤ × ℤ × ℤ × ℤ := (2227, 1177, 538, 255)

def pack_W33_3_20 : Cut6 (ℤ × ℤ × ℤ × ℤ) := ⟨
  ⟨
    ⟨(0,0,0,3), (0,0,3,3), (0,0,-3,3), (3,2,0,4), (1,-5,0,4), (-4,3,0,4)⟩,
    ⟨(0,0,-6,-4), (0,0,-1,4), (0,0,-8,-1), (1,3,-1,3), (2,-6,-1,3), (-4,3,-1,3)⟩,
    ⟨(0,0,1,4), (0,0,0,6), (0,0,-2,3), (4,1,7,0), (2,-3,7,0), (-6,1,7,0)⟩,
    ⟨(0,1,-7,0), (-2,1,-2,0), (0,-1,-2,-3), (2,1,5,-2), (-4,-1,3,1), (-1,-3,3,1)⟩,
    ⟨(-1,-2,-7,0), (0,-3,-2,0), (0,2,-2,-3), (-2,3,3,1), (1,-2,5,-2), (-1,3,3,1)⟩,
    ⟨(0,1,-7,0), (2,1,-2,0), (0,-1,-2,-3), (4,-3,3,1), (4,-1,3,1), (-3,1,5,-2)⟩
  ⟩,
  ⟨
    ⟨(0,0,-1,4), (0,0,1,3), (0,0,0,6), (1,1,-7,0), (-1,-3,-7,0), (0,1,-7,0)⟩,
    ⟨(0,0,-3,-4), (0,0,-4,3), (0,0,0,4), (-1,1,-1,0), (0,-2,-1,0), (1,1,-1,0)⟩,
    ⟨(0,0,0,-1), (0,0,-2,3), (0,0,2,3), (0,-1,0,-3), (0,2,0,-3), (0,-1,0,-3)⟩,
    ⟨(3,3,-4,3), (0,2,0,4), (3,1,4,0), (2,1,3,-2), (-3,3,4,1), (3,-3,4,1)⟩,
    ⟨(1,-6,-4,3), (2,-5,0,4), (3,-3,4,0), (-3,-1,4,1), (2,-2,3,-2), (4,-1,4,1)⟩,
    ⟨(-5,3,-4,3), (-3,3,0,4), (-6,1,4,0), (0,-3,4,1), (0,3,4,1), (-3,1,3,-2)⟩
  ⟩,
  ⟨
    ⟨(0,0,6,-4), (0,0,8,-1), (0,0,1,4), (-2,3,2,3), (-3,-6,2,3), (5,3,2,3)⟩,
    ⟨(0,0,0,-5), (0,0,2,-4), (0,0,-3,-4), (-3,2,0,-1), (-1,-3,0,-1), (3,2,0,-1)⟩,
    ⟨(0,0,4,-4), (0,0,0,4), (0,0,4,3), (-1,1,1,0), (0,-2,1,0), (1,1,1,0)⟩,
    ⟨(0,2,-3,-1), (-3,3,-3,3), (0,1,-7,0), (-2,3,1,3), (-7,2,1,3), (4,-5,1,3)⟩,
    ⟨(-2,-3,-3,-1), (-2,-6,-3,3), (-1,-2,-7,0), (-8,2,1,3), (-2,-6,1,3), (4,2,1,3)⟩,
    ⟨(2,2,-3,-1), (6,3,-3,3), (1,1,-7,0), (3,-5,1,3), (4,2,1,3), (4,3,1,3)⟩
  ⟩,
  ⟨
    ⟨(1,1,7,0), (0,-1,2,-3), (-4,1,3,0), (0,1,-5,-2), (1,-1,-4,1), (-3,-3,-4,1)⟩,
    ⟨(3,2,3,-1), (1,1,6,0), (-1,3,3,3), (0,3,-1,3), (3,2,-1,3), (-1,-5,-1,3)⟩,
    ⟨(2,3,4,3), (-1,1,-4,0), (-4,2,0,4), (-1,1,-3,-2), (1,3,-4,1), (-4,-3,-4,1)⟩,
    ⟨(2,3,0,3), (-2,1,-2,-2), (-2,1,2,-2), (0,0,0,-8), (-3,3,0,3), (0,-8,0,3)⟩,
    ⟨(5,2,0,3), (3,-1,0,1), (1,3,0,1), (-2,3,4,3), (4,5,-4,3), (1,0,0,-1)⟩,
    ⟨(1,-5,0,3), (-1,-3,0,1), (-3,-3,0,1), (1,-8,4,3), (1,0,0,-1), (-3,-8,-4,3)⟩
  ⟩,
  ⟨
    ⟨(1,-2,7,0), (0,2,2,-3), (-1,-3,3,0), (3,3,-4,1), (-1,-2,-5,-2), (-1,3,-4,1)⟩,
    ⟨(2,-3,3,-1), (1,-2,6,0), (1,-6,3,3), (2,2,-1,3), (1,-6,-1,3), (1,2,-1,3)⟩,
    ⟨(0,-6,4,3), (-3,-3,-4,0), (-3,-5,0,4), (1,-1,-4,1), (-1,-2,-3,-2), (-3,-1,-4,1)⟩,
    ⟨(5,2,0,3), (2,3,0,1), (2,-1,0,1), (5,3,-4,3), (-2,5,4,3), (2,0,0,-1)⟩,
    ⟨(0,-6,0,3), (0,-2,-2,-2), (-1,-2,2,-2), (-3,5,0,3), (0,0,0,-8), (2,5,0,3)⟩,
    ⟨(-2,2,0,3), (-2,3,0,1), (-4,-1,0,1), (0,0,0,-1), (0,5,4,3), (-3,3,-4,3)⟩
  ⟩,
  ⟨
    ⟨(-2,1,7,0), (0,-1,2,-3), (5,1,3,0), (0,-3,-4,1), (0,-1,-4,1), (1,1,-5,-2)⟩,
    ⟨(-5,2,3,-1), (-2,1,6,0), (0,3,3,3), (-4,-5,-1,3), (-2,2,-1,3), (-2,3,-1,3)⟩,
    ⟨(-2,3,4,3), (4,1,-4,0), (7,3,0,4), (2,-3,-4,1), (3,3,-4,1), (2,1,-3,-2)⟩,
    ⟨(-2,-5,0,3), (-1,-3,0,1), (3,-3,0,1), (-1,-8,-4,3), (-2,0,0,-1), (2,-8,4,3)⟩,
    ⟨(-5,2,0,3), (-1,-1,0,1), (1,3,0,1), (-3,0,0,-1), (-2,5,-4,3), (1,3,4,3)⟩,
    ⟨(-3,3,0,3), (2,1,-2,-2), (3,1,2,-2), (1,-8,0,3), (3,3,0,3), (0,0,0,-8)⟩
  ⟩
⟩

private lemma cert_W33_3_20_yS3 : checkYRowS3 yRow_W33_3_20 = true := by decide +kernel

private def w33_3_20_ok (p : Pat5) : Bool :=
  if patHasBowtieFast p then true
  else
    match balAB20Fast 6 yRow_W33_3_20 p, rainEvalPack6 ws_W33_3_20 pack_W33_3_20 p with
    | (a, b), (s, d) =>
      let gap := 6 * a - s + S_W33_3_20 * (if patIsW33Fast p then 17 else -3)
      let e4 := 6 * b + d
      let e4pos := if e4 > 0 then e4 else 0
      decide (0 ≤ gap) && decide (0 ≤ 3 * gap - e4pos)

private lemma w33_3_20_q0_c0 : (((pat5TreeToList orbitsTree6_q0).drop 0).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q0_c1 : (((pat5TreeToList orbitsTree6_q0).drop 32).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q0_c2 : (((pat5TreeToList orbitsTree6_q0).drop 64).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q0_c3 : (((pat5TreeToList orbitsTree6_q0).drop 96).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q0_c4 : (((pat5TreeToList orbitsTree6_q0).drop 128).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q0_c5 : (((pat5TreeToList orbitsTree6_q0).drop 160).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q0_c6 : (((pat5TreeToList orbitsTree6_q0).drop 192).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q0_c7 : (((pat5TreeToList orbitsTree6_q0).drop 224).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q0_c8 : (((pat5TreeToList orbitsTree6_q0).drop 256).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q0_c9 : (((pat5TreeToList orbitsTree6_q0).drop 288).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q0 : orbitsTree6_q0.all w33_3_20_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree6_q0 w33_3_20_ok
    w33_3_20_q0_c0 w33_3_20_q0_c1 w33_3_20_q0_c2 w33_3_20_q0_c3 w33_3_20_q0_c4
    w33_3_20_q0_c5 w33_3_20_q0_c6 w33_3_20_q0_c7 w33_3_20_q0_c8 w33_3_20_q0_c9
    (by decide +kernel)
private lemma w33_3_20_q1_c0 : (((pat5TreeToList orbitsTree6_q1).drop 0).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q1_c1 : (((pat5TreeToList orbitsTree6_q1).drop 32).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q1_c2 : (((pat5TreeToList orbitsTree6_q1).drop 64).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q1_c3 : (((pat5TreeToList orbitsTree6_q1).drop 96).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q1_c4 : (((pat5TreeToList orbitsTree6_q1).drop 128).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q1_c5 : (((pat5TreeToList orbitsTree6_q1).drop 160).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q1_c6 : (((pat5TreeToList orbitsTree6_q1).drop 192).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q1_c7 : (((pat5TreeToList orbitsTree6_q1).drop 224).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q1_c8 : (((pat5TreeToList orbitsTree6_q1).drop 256).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q1_c9 : (((pat5TreeToList orbitsTree6_q1).drop 288).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q1 : orbitsTree6_q1.all w33_3_20_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree6_q1 w33_3_20_ok
    w33_3_20_q1_c0 w33_3_20_q1_c1 w33_3_20_q1_c2 w33_3_20_q1_c3 w33_3_20_q1_c4
    w33_3_20_q1_c5 w33_3_20_q1_c6 w33_3_20_q1_c7 w33_3_20_q1_c8 w33_3_20_q1_c9
    (by decide +kernel)
private lemma w33_3_20_q2_c0 : (((pat5TreeToList orbitsTree6_q2).drop 0).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q2_c1 : (((pat5TreeToList orbitsTree6_q2).drop 32).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q2_c2 : (((pat5TreeToList orbitsTree6_q2).drop 64).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q2_c3 : (((pat5TreeToList orbitsTree6_q2).drop 96).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q2_c4 : (((pat5TreeToList orbitsTree6_q2).drop 128).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q2_c5 : (((pat5TreeToList orbitsTree6_q2).drop 160).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q2_c6 : (((pat5TreeToList orbitsTree6_q2).drop 192).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q2_c7 : (((pat5TreeToList orbitsTree6_q2).drop 224).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q2_c8 : (((pat5TreeToList orbitsTree6_q2).drop 256).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q2_c9 : (((pat5TreeToList orbitsTree6_q2).drop 288).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q2 : orbitsTree6_q2.all w33_3_20_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree6_q2 w33_3_20_ok
    w33_3_20_q2_c0 w33_3_20_q2_c1 w33_3_20_q2_c2 w33_3_20_q2_c3 w33_3_20_q2_c4
    w33_3_20_q2_c5 w33_3_20_q2_c6 w33_3_20_q2_c7 w33_3_20_q2_c8 w33_3_20_q2_c9
    (by decide +kernel)
private lemma w33_3_20_q3_c0 : (((pat5TreeToList orbitsTree6_q3).drop 0).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q3_c1 : (((pat5TreeToList orbitsTree6_q3).drop 32).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q3_c2 : (((pat5TreeToList orbitsTree6_q3).drop 64).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q3_c3 : (((pat5TreeToList orbitsTree6_q3).drop 96).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q3_c4 : (((pat5TreeToList orbitsTree6_q3).drop 128).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q3_c5 : (((pat5TreeToList orbitsTree6_q3).drop 160).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q3_c6 : (((pat5TreeToList orbitsTree6_q3).drop 192).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q3_c7 : (((pat5TreeToList orbitsTree6_q3).drop 224).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q3_c8 : (((pat5TreeToList orbitsTree6_q3).drop 256).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q3_c9 : (((pat5TreeToList orbitsTree6_q3).drop 288).take 32).all w33_3_20_ok = true := by decide +kernel
private lemma w33_3_20_q3 : orbitsTree6_q3.all w33_3_20_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree6_q3 w33_3_20_ok
    w33_3_20_q3_c0 w33_3_20_q3_c1 w33_3_20_q3_c2 w33_3_20_q3_c3 w33_3_20_q3_c4
    w33_3_20_q3_c5 w33_3_20_q3_c6 w33_3_20_q3_c7 w33_3_20_q3_c8 w33_3_20_q3_c9
    (by decide +kernel)
private lemma w33_3_20_sp :
    w33_3_20_ok orbitsTree6_r = true ∧
    w33_3_20_ok orbitsTree6_rL = true ∧
    w33_3_20_ok orbitsTree6_rR = true := by decide +kernel
private lemma w33_3_20_check : orbitsTree6.all w33_3_20_ok = true :=
  orbitsTree6_all_of_quarters w33_3_20_q0 w33_3_20_q1 w33_3_20_q2 w33_3_20_q3
    w33_3_20_sp.1 w33_3_20_sp.2.1 w33_3_20_sp.2.2

/-- **WAVE 3b TIER A THEOREM 1 — Zero-Exception `W_cut(3,3) ≥ 3/20` (`Bowtie`, `m = 6`, ALL `t ≥ 1`)**:
In every balanced 6-coloring of `K_{6t+1}` (`t ≥ 1`, zero exceptions!) avoiding rainbow `Bowtie`,
at least `3 / 20 = 0.15` of all ordered 5-tuples belong to `W_cut(3,3)` (250× stronger than
Wave 2's `3 / 5000`). -/
theorem bowtie_w33_ge_3_20 {n t : ℕ} (c : BalancedColoring n 6 t)
    (hn : n = 6 * t + 1) (ht : 1 ≤ t) (hno : ¬ HasRainbow c graphBowtie) :
    3 * (U5 n).card ≤ 20 * ((U5 n).filter (fun u => isW33Tuple c u = true)).card := by
  have hn7 : 7 ≤ n := by omega
  have hn5 : 5 ≤ n := by omega
  let yW := yWOfRow yRow_W33_3_20
  let ws : Fin 4 → ℤ := fun k =>
    match k with | 0 => ws_W33_3_20.1 | 1 => ws_W33_3_20.2.1 | 2 => ws_W33_3_20.2.2.1 | 3 => ws_W33_3_20.2.2.2
  let psdSum (p : Pat5) : ℤ :=
    ∑ k : Fin 4, ws k * ((n - 4 : ℤ) * v3S5Raw 6 rainMatch6 (vCut6Of4 pack_W33_3_20 k) p +
                         v3D4Raw 6 rainMatch6 (vCut6Of4 pack_W33_3_20 k) p)
  have hpsd_nonneg : 0 ≤ ∑ u ∈ U5 n, psdSum (extractPat5 c u) := by
    have hswap : ∑ u ∈ U5 n, psdSum (extractPat5 c u) =
        ∑ k : Fin 4, ws k * ∑ u ∈ U5 n,
          ((n - 4 : ℤ) * v3S5Raw 6 rainMatch6 (vCut6Of4 pack_W33_3_20 k) (extractPat5 c u) +
           v3D4Raw 6 rainMatch6 (vCut6Of4 pack_W33_3_20 k) (extractPat5 c u)) := by
      simp only [psdSum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (sum_v3_psd_nonneg c hn5 rainMatch6 (vCut6Of4 pack_W33_3_20 k))
    fin_cases k <;> decide
  have htotal_le : ∑ u ∈ U5 n,
      (((n - 4 : ℤ) * balA120 6 yW (extractPat5 c u) - balB120 6 yW (extractPat5 c u)) -
       psdSum (extractPat5 c u)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, sum_balance_eq_zero c hn hn5 yW]
    omega
  have hpw : ∀ u ∈ U5 n,
      0 ≤ ((n - 4 : ℤ) * balA120 6 yW (extractPat5 c u) - balB120 6 yW (extractPat5 c u)) -
          psdSum (extractPat5 c u) +
          (n - 4 : ℤ) * (S_W33_3_20 * (if isW33Tuple c u then (17 : ℤ) else -3)) := by
    intro u hu
    have hu_inj : Function.Injective u := (mem_filter.mp hu).2
    let p := extractPat5 c u
    have hp_val : p.Valid 6 := extractPat5_valid c u
    rcases exists_canon5 p hp_val with ⟨π, σ, hval, hrgs, hmin⟩
    let q := (permPat5 π p).map (permFun σ)
    have hq_mem : orbitsTree6.Mem q := mem_of_checkRGSWitness orbits6_complete q hval hrgs hmin
    have hq_noB : patHasBowtieFast q = false := by
      by_contra h
      have ht' : patHasBowtieFast q = true := by cases h1 : patHasBowtieFast q <;> simp_all
      have hrq := patHasBowtieFast_sound ht'
      have hrp := Pat5.hasRainbow_perm π (Pat5.hasRainbow_recolor (permFun_injective σ) hrq)
      exact hno (hasRainbow_of_extractPat5 hu_inj hrp)
    have hball := Pat5Tree.all_sound w33_3_20_check q hq_mem
    dsimp only [w33_3_20_ok] at hball
    rw [hq_noB] at hball
    simp only [Bool.false_eq_true, ↓reduceIte] at hball
    rw [balAB20Fast_eq 6 yRow_W33_3_20 cert_W33_3_20_yS3 q] at hball
    rcases hsd : rainEvalPack6 ws_W33_3_20 pack_W33_3_20 q with ⟨sd1, sd2⟩
    rw [hsd] at hball
    have hA : balA120 6 yW p = 6 * balA20Fast 6 yW q := by
      rw [← balA120_perm 6 yW π p, ← balA120_recolor yW σ (permPat5 π p), balA120_eq_six_mul_fast]
    have hB : balB120 6 yW p = 6 * balB20Fast 6 yW q := by
      rw [← balB120_perm 6 yW π p, ← balB120_recolor yW σ (permPat5 π p), balB120_eq_six_mul_fast]
    have hW_eq : patIsW33Fast q = isW33Tuple c u := by
      apply Bool.eq_iff_iff.mpr
      rw [patIsW33Fast_iff_prop hval, show isW33Tuple c u = patIsW33Fast p from rfl,
          patIsW33Fast_iff_prop hp_val]
      exact (patIsW33Prop_recolor σ (permPat5 π p)).trans (patIsW33Prop_perm π p)
    have hpack := rainEvalPack6_eq ws_W33_3_20 pack_W33_3_20 hval
    have hpsd_eq : psdSum p =
        (n - 4 : ℤ) * (rainEvalPack6 ws_W33_3_20 pack_W33_3_20 q).1 +
        (rainEvalPack6 ws_W33_3_20 pack_W33_3_20 q).2 := by
      rw [hpack.1, hpack.2]
      dsimp only [psdSum]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hS : v3S5Raw 6 rainMatch6 (vCut6Of4 pack_W33_3_20 k) p =
          v3S5Raw 6 rainMatch6 (vCut6Of4 pack_W33_3_20 k) q := by
        dsimp only [q]
        rw [v3S5Raw_recolor6 _ σ (permPat5_valid π hp_val), v3S5Raw_perm6]
      have hD : v3D4Raw 6 rainMatch6 (vCut6Of4 pack_W33_3_20 k) p =
          v3D4Raw 6 rainMatch6 (vCut6Of4 pack_W33_3_20 k) q := by
        dsimp only [q]
        rw [v3D4Raw_recolor6 _ σ (permPat5_valid π hp_val), v3D4Raw_perm6]
      rw [hS, hD]; dsimp only [ws, q]; fin_cases k <;> dsimp only <;> ring
    rw [hA, hB, hpsd_eq, hsd]
    rw [hW_eq] at hball
    have hx_ge : (3 : ℤ) ≤ (n - 4 : ℤ) := by omega
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hball
    rcases hball with ⟨hgap, h3⟩
    generalize (n - 4 : ℤ) = x at hx_ge ⊢
    generalize balA20Fast 6 yW q = a20 at hgap h3 ⊢
    generalize balB20Fast 6 yW q = b20 at h3 ⊢
    have hxg : 0 ≤ (x - 3) * (6 * a20 - sd1 + S_W33_3_20 * if isW33Tuple c u = true then (17 : ℤ) else -3) :=
      mul_nonneg (by omega) hgap
    by_cases he4 : 6 * b20 + sd2 > 0
    · rw [if_pos he4] at h3; linarith
    · rw [if_neg he4] at h3; linarith
  let W := (U5 n).filter (fun u => isW33Tuple c u = true)
  let NW := (U5 n).filter (fun u => ¬ (isW33Tuple c u = true))
  have hpart : W.card + NW.card = (U5 n).card := by
    simpa [W, NW] using Finset.card_filter_add_card_filter_not (s := U5 n) (fun u => isW33Tuple c u = true)
  have hsum_nonneg : 0 ≤ ∑ u ∈ U5 n,
      (n - 4 : ℤ) * (S_W33_3_20 * (if isW33Tuple c u then (17 : ℤ) else -3)) := by
    have h1 := Finset.sum_nonneg hpw
    rw [Finset.sum_add_distrib] at h1
    omega
  have hsum_eval : ∑ u ∈ U5 n,
      (n - 4 : ℤ) * (S_W33_3_20 * (if isW33Tuple c u then (17 : ℤ) else -3)) =
      (n - 4 : ℤ) * S_W33_3_20 * (17 * (W.card : ℤ) - 3 * (NW.card : ℤ)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hs : ∑ u ∈ U5 n, (if isW33Tuple c u then (17 : ℤ) else -3) =
        17 * (W.card : ℤ) - 3 * (NW.card : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (U5 n) (fun u => isW33Tuple c u = true)]
      have s1 : ∑ u ∈ W, (if isW33Tuple c u then (17 : ℤ) else -3) = (W.card : ℤ) * 17 := by
        trans ∑ _u ∈ W, (17 : ℤ)
        · exact Finset.sum_congr rfl fun u hu => by rw [if_pos (mem_filter.mp hu).2]
        · simp [Finset.sum_const]
      have s2 : ∑ u ∈ NW, (if isW33Tuple c u then (17 : ℤ) else -3) = (NW.card : ℤ) * (-3) := by
        trans ∑ _u ∈ NW, (-3 : ℤ)
        · exact Finset.sum_congr rfl fun u hu => by rw [if_neg (mem_filter.mp hu).2]
        · simp [Finset.sum_const]
      rw [s1, s2]; ring
    rw [hs]; ring
  rw [hsum_eval] at hsum_nonneg
  have hpos : (0 : ℤ) < (n - 4 : ℤ) * S_W33_3_20 := by
    unfold S_W33_3_20; nlinarith
  have hineq : 0 ≤ 17 * (W.card : ℤ) - 3 * (NW.card : ℤ) := by nlinarith
  have hNW : (NW.card : ℤ) = ((U5 n).card : ℤ) - (W.card : ℤ) := by omega
  rw [hNW] at hineq
  have : 3 * ((U5 n).card : ℤ) ≤ 20 * (W.card : ℤ) := by omega
  exact_mod_cast this

/-- **Google DeepMind `FormalConjectures` `TopEdgeLabeling` Bridge** for `bowtie_w33_ge_3_20`. -/
theorem fc_bowtie_w33_ge_3_20 {n t : ℕ} (ht : 1 ≤ t) (hn : n = 6 * t + 1)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 6))
    (hbal : Erdos811.EndToEnd.FCIsBalanced C)
    (hno : ¬ ∃ f : graphBowtie.Copy ⊤, Erdos811.EndToEnd.FCIsRainbow f.toHom C) :
    3 * (U5 n).card ≤ 20 * ((U5 n).filter (fun u =>
      isW33Tuple (Erdos811.EndToEnd.balancedColoringOfFC (by decide : 0 < 6) hn C hbal) u = true)).card := by
  have hno' : ¬ HasRainbow (Erdos811.EndToEnd.balancedColoringOfFC (by decide : 0 < 6) hn C hbal) graphBowtie :=
    fun hr => hno ((Erdos811.EndToEnd.hasRainbow_iff_fc_copy (by decide : 0 < 6) hn C hbal graphBowtie).mp hr)
  exact bowtie_w33_ge_3_20 (Erdos811.EndToEnd.balancedColoringOfFC (by decide : 0 < 6) hn C hbal) hn ht hno'

/-! ### Section 3: Cert 2 — `W33_and_M0_infeas` (4 `rain` cuts, `t ≥ 377`, `n ≥ 2263`) -/

def t0_W33_M0 : ℕ := 377
def X0_W33_M0 : ℤ := 2259

def yRow_W33_M0 (r1 r2 r3 r4 r5 : ℕ) : Option (Vec7 ℤ) :=
  match r1 with
  | 0 =>
    match r2 with
    | 0 =>
      match r3 with
      | 1 =>
        match r4 with
        | 1 =>
          match r5 with
          | 2 => some ⟨13255, 0, 4712, -4997, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 1 => some ⟨13255, 0, 4712, -4997, 0, 0, 0⟩
          | 2 => some ⟨13255, 4712, 0, -4997, 0, 0, 0⟩
          | 3 => some ⟨0, -57073, -57073, -57073, 14161, 0, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, 5826, 0, 0, 0, 0⟩
          | 1 => some ⟨15072, 0, -3778, 0, 0, 0, 0⟩
          | 2 => some ⟨-1778, 12206, 315, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨15072, 0, -3778, 0, 0, 0, 0⟩
          | 2 => some ⟨-530, 11187, 0, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨-1778, 12206, 315, 0, 0, 0, 0⟩
          | 1 => some ⟨-530, 11187, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, -3032, 0, 0, 0, 0⟩
          | 3 => some ⟨-1028, 56919, 0, 0, 56845, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, -16991, 0, 2104, 0, 0, 0⟩
          | 1 => some ⟨-23820, 0, 35403, 0, 0, 0, 0⟩
          | 2 => some ⟨3368, -5930, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨-4958, 3181, 0, 0, 82, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨-23820, 0, 35403, 0, 0, 0, 0⟩
          | 1 => some ⟨-32860, 2600, 4461, 0, 0, 0, 0⟩
          | 2 => some ⟨-10937, 9533, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨-3876, 2332, 3018, -9288, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨3368, -5930, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨-10937, 9533, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨6497, -5219, -7515, 0, 235, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨-4958, 3181, 0, 0, 82, 0, 0⟩
          | 1 => some ⟨-3876, 2332, 3018, -9288, 0, 0, 0⟩
          | 2 => some ⟨6497, -5219, -7515, 0, 235, 0, 0⟩
          | 3 => some ⟨-7648, -2703, 5686, 0, 3742, 0, 0⟩
          | 4 => some ⟨-11273, -5352, 2193, 0, 0, 227, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | 1 =>
    match r2 with
    | 0 =>
      match r3 with
      | 0 =>
        match r4 with
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, 5826, 0, 0, 0, 0⟩
          | 1 => some ⟨15072, 0, -3778, 0, 0, 0, 0⟩
          | 2 => some ⟨-1778, 12206, 315, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, -16991, 0, 2104, 0, 0, 0⟩
          | 1 => some ⟨-23820, 0, 35403, 0, 0, 0, 0⟩
          | 2 => some ⟨3368, -5930, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨-4958, 3181, 0, 0, 82, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 1 =>
          match r5 with
          | 0 => some ⟨15072, 0, -3778, 0, 0, 0, 0⟩
          | 2 => some ⟨-530, 11187, 0, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨-23820, 0, 35403, 0, 0, 0, 0⟩
          | 1 => some ⟨-32860, 2600, 4461, 0, 0, 0, 0⟩
          | 2 => some ⟨-10937, 9533, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨-3876, 2332, 3018, -9288, 0, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 1 =>
          match r5 with
          | 0 => some ⟨-1778, 12206, 315, 0, 0, 0, 0⟩
          | 1 => some ⟨-530, 11187, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, -3032, 0, 0, 0, 0⟩
          | 3 => some ⟨-1028, 56919, 0, 0, 56845, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨3368, -5930, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨-10937, 9533, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨6497, -5219, -7515, 0, 235, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨-4958, 3181, 0, 0, 82, 0, 0⟩
          | 1 => some ⟨-3876, 2332, -9288, 3018, 0, 0, 0⟩
          | 2 => some ⟨-7648, -2703, 0, 5686, 3742, 0, 0⟩
          | 3 => some ⟨6497, -5219, 0, -7515, 235, 0, 0⟩
          | 4 => some ⟨-11273, -5352, 0, 2193, 0, 227, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 2 => some ⟨2600, -32860, 4461, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 15072, -3778, 0, 0, 0, 0⟩
          | 2 => some ⟨0, -23820, 35403, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨11187, -530, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨9533, -10937, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨2332, -3876, -9288, 3018, 0, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 15072, -3778, 0, 0, 0, 0⟩
          | 2 => some ⟨0, -23820, 35403, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, 5826, 0, 0, 0, 0⟩
          | 2 => some ⟨-16991, 0, 0, 2104, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨12206, -1778, 315, 0, 0, 0, 0⟩
          | 2 => some ⟨-5930, 3368, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨3181, -4958, 0, 0, 82, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨11187, -530, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨9533, -10937, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨2332, -3876, -9288, 3018, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨12206, -1778, 315, 0, 0, 0, 0⟩
          | 2 => some ⟨-5930, 3368, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨3181, -4958, 0, 0, 82, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, -3032, 0, 0, 0, 0⟩
          | 3 => some ⟨-2703, -7648, 0, 5686, 3742, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨56919, -1028, 0, 0, 56845, 0, 0⟩
          | 2 => some ⟨-5219, 6497, -7515, 0, 235, 0, 0⟩
          | 3 => some ⟨-5219, 6497, 0, -7515, 235, 0, 0⟩
          | 4 => some ⟨-5352, -11273, 0, 0, 2193, 227, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 2 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 1 => some ⟨7652, -3176, 0, 13046, 0, 0, 0⟩
          | 2 => some ⟨7652, 0, -3176, 13046, 0, 0, 0⟩
          | 3 => some ⟨10076, -22864, -22864, 0, 21432, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, -2884, 16073, -8627, 0, 0, 0⟩
          | 1 => some ⟨9258, -13579, 10507, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 5813, 0, -3966, 0, 0, 0⟩
          | 3 => some ⟨-6799, 29920, 0, -4495, 23213, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨-13579, 10507, 9258, 0, 0, 0, 0⟩
          | 2 => some ⟨-3176, 0, 7652, 13046, 0, 0, 0⟩
          | 3 => some ⟨1593, 0, 919, -4220, -631, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨710, 0, 9573, -3664, 0, 0, 0⟩
          | 1 => some ⟨919, 1593, 0, -4220, -631, 0, 0⟩
          | 2 => some ⟨-4224, 7520, -4224, -12668, 0, 0, 0⟩
          | 3 => some ⟨-3749, 902, -4657, 0, 1491, 0, 0⟩
          | 4 => some ⟨-4712, 937, -4998, -3647, 5372, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨-13579, 9258, 10507, 0, 0, 0, 0⟩
          | 1 => some ⟨-3176, 7652, 0, 13046, 0, 0, 0⟩
          | 3 => some ⟨1593, 919, 0, -4220, -631, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨-2884, 0, 16073, -8627, 0, 0, 0⟩
          | 2 => some ⟨10507, -13579, 9258, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 710, 9573, -3664, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5813, 0, 0, -3966, 0, 0, 0⟩
          | 1 => some ⟨0, 7652, -3176, 13046, 0, 0, 0⟩
          | 2 => some ⟨0, -3176, 7652, 13046, 0, 0, 0⟩
          | 3 => some ⟨7520, -4224, -4224, -12668, 0, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨29920, -6799, 0, -4495, 23213, 0, 0⟩
          | 1 => some ⟨-22864, 10076, -22864, 0, 21432, 0, 0⟩
          | 2 => some ⟨0, 1593, 919, -4220, -631, 0, 0⟩
          | 3 => some ⟨902, -3749, -4657, 0, 1491, 0, 0⟩
          | 4 => some ⟨937, -4712, -4998, 5372, -3647, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 16073, -2884, -8627, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 5813, -3966, 0, 0, 0⟩
          | 2 => some ⟨9258, 10507, -13579, 0, 0, 0, 0⟩
          | 3 => some ⟨-6799, 0, 29920, -4495, 23213, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨32824, 32824, 32824, 0, 0, 0, 0⟩
          | 1 => some ⟨16073, 0, -2884, -8627, 0, 0, 0⟩
          | 2 => some ⟨16073, -2884, 0, -8627, 0, 0, 0⟩
          | 3 => some ⟨18399, 12583, 12583, 0, -5357, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨-2884, 16073, 0, -8627, 0, 0, 0⟩
          | 1 => some ⟨10507, 9258, -13579, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 9573, 710, -3664, 0, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨12583, 18399, 12583, 0, -5357, 0, 0⟩
          | 1 => some ⟨0, -6799, 29920, -4495, 23213, 0, 0⟩
          | 2 => some ⟨9573, 0, 710, -3664, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 2720, -1902, 0, 0, 0⟩
          | 4 => some ⟨5668, 5668, 0, 2155, 2155, -3345, 0⟩
          | _ => none
        | _ => none
      | 3 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨710, 9573, 0, -3664, 0, 0, 0⟩
          | 1 => some ⟨-4224, -4224, 7520, -12668, 0, 0, 0⟩
          | 2 => some ⟨919, 0, 1593, -4220, -631, 0, 0⟩
          | 3 => some ⟨-3749, -4657, 902, 0, 1491, 0, 0⟩
          | 4 => some ⟨-4712, -4998, 937, -3647, 5372, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨12583, 12583, 18399, 0, -5357, 0, 0⟩
          | 1 => some ⟨9573, 710, 0, -3664, 0, 0, 0⟩
          | 2 => some ⟨0, 29920, -6799, -4495, 23213, 0, 0⟩
          | 3 => some ⟨0, 2720, 0, -1902, 0, 0, 0⟩
          | 4 => some ⟨5668, 0, 5668, 2155, 2155, -3345, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨29920, 0, -6799, -4495, 23213, 0, 0⟩
          | 1 => some ⟨0, 919, 1593, -4220, -631, 0, 0⟩
          | 2 => some ⟨-22864, -22864, 10076, 0, 21432, 0, 0⟩
          | 3 => some ⟨902, -4657, -3749, 0, 1491, 0, 0⟩
          | 4 => some ⟨937, -4998, -4712, 5372, -3647, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨2720, 0, 0, -1902, 0, 0, 0⟩
          | 1 => some ⟨-4657, -3749, 902, 0, 1491, 0, 0⟩
          | 2 => some ⟨-4657, 902, -3749, 0, 1491, 0, 0⟩
          | 4 => some ⟨-6286, -5453, -5453, 7585, 5688, 0, 0⟩
          | _ => none
        | 4 =>
          match r5 with
          | 0 => some ⟨0, 5668, 5668, 2155, 2155, -3345, 0⟩
          | 1 => some ⟨-4998, -4712, 937, -3647, 5372, 0, 0⟩
          | 2 => some ⟨-4998, 937, -4712, 5372, -3647, 0, 0⟩
          | 3 => some ⟨-5453, -6286, -5453, 7585, 5688, 0, 0⟩
          | 4 => some ⟨-5453, -5453, -6286, 5688, 7585, 0, 0⟩
          | 5 => some ⟨0, 0, 0, 10971, 10971, 10971, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

def ws_W33_M0 : ℤ × ℤ × ℤ × ℤ := (294, 31, 5, 20)

def pack_W33_M0 : Cut6 (ℤ × ℤ × ℤ × ℤ) := ⟨
  ⟨
    ⟨(0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0)⟩,
    ⟨(1,1,0,0), (-3,-4,0,1), (0,6,0,6), (0,1,0,1), (0,1,0,1), (0,1,0,1)⟩,
    ⟨(-3,-4,0,0), (6,-6,0,0), (0,0,0,0), (0,0,0,-1), (0,0,0,-1), (0,0,0,-1)⟩,
    ⟨(0,0,0,1), (0,0,0,1), (0,1,0,-2), (0,-1,2,0), (0,0,1,-1), (0,0,1,-1)⟩,
    ⟨(0,0,0,1), (0,0,0,1), (0,1,-2,-2), (0,0,1,-1), (0,-1,0,0), (0,0,0,-1)⟩,
    ⟨(0,0,0,1), (0,0,0,1), (0,1,2,-2), (0,0,-2,-1), (0,0,-2,-1), (0,-1,-2,0)⟩
  ⟩,
  ⟨
    ⟨(-3,-4,0,0), (0,0,0,0), (6,-6,0,0), (0,0,0,1), (0,0,0,1), (0,0,0,1)⟩,
    ⟨(1,1,0,-2), (0,0,0,0), (-3,-4,0,1), (0,0,0,0), (0,0,0,0), (0,0,0,0)⟩,
    ⟨(0,6,0,0), (0,0,0,0), (0,0,0,0), (0,1,-3,0), (0,1,-1,0), (0,1,4,0)⟩,
    ⟨(0,1,0,1), (0,0,0,0), (0,0,0,0), (0,-1,-1,0), (0,0,1,0), (0,0,-1,0)⟩,
    ⟨(0,1,0,1), (0,0,0,0), (0,0,0,0), (0,0,1,0), (0,-1,1,0), (0,0,-1,0)⟩,
    ⟨(0,1,0,1), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,1,0), (0,-1,-1,0)⟩
  ⟩,
  ⟨
    ⟨(1,1,0,0), (0,6,0,-6), (-3,-4,0,-1), (0,1,0,-1), (0,1,0,-1), (0,1,0,-1)⟩,
    ⟨(1,-1,0,0), (1,1,0,-2), (1,1,0,2), (0,-1,1,0), (0,-1,0,0), (0,-1,-1,0)⟩,
    ⟨(1,1,0,2), (-3,-4,0,-1), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0)⟩,
    ⟨(0,-1,0,2), (0,1,0,0), (0,0,0,1), (0,-1,-1,2), (0,-1,1,-1), (0,-1,-1,-1)⟩,
    ⟨(0,-1,1,2), (0,1,0,0), (0,0,0,1), (0,-1,1,-1), (0,-1,-1,2), (0,-1,-1,-1)⟩,
    ⟨(0,-1,-1,2), (0,1,0,0), (0,0,0,1), (0,-1,0,-1), (0,-1,-1,-1), (0,-1,1,2)⟩
  ⟩,
  ⟨
    ⟨(0,0,0,-1), (0,1,3,2), (0,0,0,-1), (0,-1,3,0), (0,0,1,1), (0,0,1,1)⟩,
    ⟨(0,-1,-1,-2), (0,0,0,-1), (0,1,0,0), (0,-1,0,-2), (0,-1,-1,1), (0,-1,0,1)⟩,
    ⟨(0,1,0,-1), (0,0,0,0), (0,0,0,0), (0,-1,-4,0), (0,0,-1,0), (0,0,1,0)⟩,
    ⟨(0,-1,1,0), (0,-1,1,0), (0,-1,-3,0), (0,3,0,0), (0,0,-1,0), (0,0,0,0)⟩,
    ⟨(0,-1,-1,0), (0,0,0,0), (0,0,-1,0), (0,0,0,-2), (0,0,1,2), (0,-1,0,0)⟩,
    ⟨(0,-1,0,0), (0,0,0,0), (0,0,2,0), (0,0,0,-2), (0,-1,0,0), (0,0,-1,2)⟩
  ⟩,
  ⟨
    ⟨(0,0,0,-1), (0,1,3,2), (0,0,0,-1), (0,0,0,1), (0,-1,1,0), (0,0,0,1)⟩,
    ⟨(0,-1,-1,-2), (0,0,0,-1), (0,1,0,0), (0,-1,0,1), (0,-1,0,-2), (0,-1,0,1)⟩,
    ⟨(0,1,0,-1), (0,0,0,0), (0,0,0,0), (0,0,-1,0), (0,-1,-2,0), (0,0,1,0)⟩,
    ⟨(0,-1,-1,0), (0,0,0,0), (0,0,-1,0), (0,0,1,2), (0,0,-1,-2), (0,-1,0,0)⟩,
    ⟨(0,-1,0,0), (0,-1,2,0), (0,-1,-3,0), (0,0,-1,0), (0,3,0,0), (0,0,0,0)⟩,
    ⟨(0,-1,0,0), (0,0,0,0), (0,0,2,0), (0,-1,0,0), (0,0,0,-2), (0,0,-1,2)⟩
  ⟩,
  ⟨
    ⟨(0,0,0,-1), (0,1,-6,2), (0,0,0,-1), (0,0,0,1), (0,0,0,1), (0,-1,-5,0)⟩,
    ⟨(0,-1,2,-2), (0,0,0,-1), (0,1,0,0), (0,-1,1,1), (0,-1,1,1), (0,-1,-1,-2)⟩,
    ⟨(0,1,0,-1), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,-1,0), (0,-1,6,0)⟩,
    ⟨(0,-1,1,0), (0,0,0,0), (0,0,-1,0), (0,0,0,2), (0,-1,0,0), (0,0,1,-2)⟩,
    ⟨(0,-1,1,0), (0,0,0,0), (0,0,0,0), (0,-1,0,0), (0,0,0,2), (0,0,0,-2)⟩,
    ⟨(0,-1,-1,0), (0,-1,-3,0), (0,-1,5,0), (0,0,1,0), (0,0,1,0), (0,3,0,0)⟩
  ⟩
⟩

private lemma cert_W33_M0_yS3 : checkYRowS3 yRow_W33_M0 = true := by decide +kernel

private def w33_m0_ok (p : Pat5) : Bool :=
  if patHasBowtieFast p || !patIsW33Fast p || patHasMonoTriFast p then true
  else
    match balAB20Fast 6 yRow_W33_M0 p, rainEvalPack6 ws_W33_M0 pack_W33_M0 p with
    | (a, b), (s, d) =>
      let gap := 6 * a - s
      let e4 := 6 * b + d
      decide (0 < gap) && decide (0 < X0_W33_M0 * gap - e4)

private lemma w33_m0_q0_c0 : (((pat5TreeToList orbitsTree6_q0).drop 0).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q0_c1 : (((pat5TreeToList orbitsTree6_q0).drop 32).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q0_c2 : (((pat5TreeToList orbitsTree6_q0).drop 64).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q0_c3 : (((pat5TreeToList orbitsTree6_q0).drop 96).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q0_c4 : (((pat5TreeToList orbitsTree6_q0).drop 128).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q0_c5 : (((pat5TreeToList orbitsTree6_q0).drop 160).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q0_c6 : (((pat5TreeToList orbitsTree6_q0).drop 192).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q0_c7 : (((pat5TreeToList orbitsTree6_q0).drop 224).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q0_c8 : (((pat5TreeToList orbitsTree6_q0).drop 256).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q0_c9 : (((pat5TreeToList orbitsTree6_q0).drop 288).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q0 : orbitsTree6_q0.all w33_m0_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree6_q0 w33_m0_ok
    w33_m0_q0_c0 w33_m0_q0_c1 w33_m0_q0_c2 w33_m0_q0_c3 w33_m0_q0_c4
    w33_m0_q0_c5 w33_m0_q0_c6 w33_m0_q0_c7 w33_m0_q0_c8 w33_m0_q0_c9
    (by decide +kernel)
private lemma w33_m0_q1_c0 : (((pat5TreeToList orbitsTree6_q1).drop 0).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q1_c1 : (((pat5TreeToList orbitsTree6_q1).drop 32).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q1_c2 : (((pat5TreeToList orbitsTree6_q1).drop 64).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q1_c3 : (((pat5TreeToList orbitsTree6_q1).drop 96).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q1_c4 : (((pat5TreeToList orbitsTree6_q1).drop 128).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q1_c5 : (((pat5TreeToList orbitsTree6_q1).drop 160).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q1_c6 : (((pat5TreeToList orbitsTree6_q1).drop 192).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q1_c7 : (((pat5TreeToList orbitsTree6_q1).drop 224).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q1_c8 : (((pat5TreeToList orbitsTree6_q1).drop 256).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q1_c9 : (((pat5TreeToList orbitsTree6_q1).drop 288).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q1 : orbitsTree6_q1.all w33_m0_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree6_q1 w33_m0_ok
    w33_m0_q1_c0 w33_m0_q1_c1 w33_m0_q1_c2 w33_m0_q1_c3 w33_m0_q1_c4
    w33_m0_q1_c5 w33_m0_q1_c6 w33_m0_q1_c7 w33_m0_q1_c8 w33_m0_q1_c9
    (by decide +kernel)
private lemma w33_m0_q2_c0 : (((pat5TreeToList orbitsTree6_q2).drop 0).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q2_c1 : (((pat5TreeToList orbitsTree6_q2).drop 32).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q2_c2 : (((pat5TreeToList orbitsTree6_q2).drop 64).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q2_c3 : (((pat5TreeToList orbitsTree6_q2).drop 96).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q2_c4 : (((pat5TreeToList orbitsTree6_q2).drop 128).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q2_c5 : (((pat5TreeToList orbitsTree6_q2).drop 160).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q2_c6 : (((pat5TreeToList orbitsTree6_q2).drop 192).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q2_c7 : (((pat5TreeToList orbitsTree6_q2).drop 224).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q2_c8 : (((pat5TreeToList orbitsTree6_q2).drop 256).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q2_c9 : (((pat5TreeToList orbitsTree6_q2).drop 288).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q2 : orbitsTree6_q2.all w33_m0_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree6_q2 w33_m0_ok
    w33_m0_q2_c0 w33_m0_q2_c1 w33_m0_q2_c2 w33_m0_q2_c3 w33_m0_q2_c4
    w33_m0_q2_c5 w33_m0_q2_c6 w33_m0_q2_c7 w33_m0_q2_c8 w33_m0_q2_c9
    (by decide +kernel)
private lemma w33_m0_q3_c0 : (((pat5TreeToList orbitsTree6_q3).drop 0).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q3_c1 : (((pat5TreeToList orbitsTree6_q3).drop 32).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q3_c2 : (((pat5TreeToList orbitsTree6_q3).drop 64).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q3_c3 : (((pat5TreeToList orbitsTree6_q3).drop 96).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q3_c4 : (((pat5TreeToList orbitsTree6_q3).drop 128).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q3_c5 : (((pat5TreeToList orbitsTree6_q3).drop 160).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q3_c6 : (((pat5TreeToList orbitsTree6_q3).drop 192).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q3_c7 : (((pat5TreeToList orbitsTree6_q3).drop 224).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q3_c8 : (((pat5TreeToList orbitsTree6_q3).drop 256).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q3_c9 : (((pat5TreeToList orbitsTree6_q3).drop 288).take 32).all w33_m0_ok = true := by decide +kernel
private lemma w33_m0_q3 : orbitsTree6_q3.all w33_m0_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree6_q3 w33_m0_ok
    w33_m0_q3_c0 w33_m0_q3_c1 w33_m0_q3_c2 w33_m0_q3_c3 w33_m0_q3_c4
    w33_m0_q3_c5 w33_m0_q3_c6 w33_m0_q3_c7 w33_m0_q3_c8 w33_m0_q3_c9
    (by decide +kernel)
private lemma w33_m0_sp :
    w33_m0_ok orbitsTree6_r = true ∧
    w33_m0_ok orbitsTree6_rL = true ∧
    w33_m0_ok orbitsTree6_rR = true := by decide +kernel
private lemma w33_m0_check : orbitsTree6.all w33_m0_ok = true :=
  orbitsTree6_all_of_quarters w33_m0_q0 w33_m0_q1 w33_m0_q2 w33_m0_q3
    w33_m0_sp.1 w33_m0_sp.2.1 w33_m0_sp.2.2

/-- **WAVE 3b TIER A THEOREM 2 — `Bowtie` (`m = 6`) for Pure `W_cut(3,3)` with `M = 0` (`t ≥ 377`)**:
Every balanced 6-coloring of `K_{6t+1}` (`t ≥ 377`, `n ≥ 2263`) in which every
ordered 5-tuple lies in `W_cut(3,3)` and no monochromatic triangle exists (`M = 0`) contains
a rainbow `Bowtie`. -/
theorem hasRainbow_Bowtie_of_W33_M0 {n t : ℕ} (c : BalancedColoring n 6 t)
    (hn : n = 6 * t + 1) (ht : t0_W33_M0 ≤ t)
    (hW : ∀ u ∈ U5 n, isW33Tuple c u = true)
    (hM0 : ¬ HasMonoTri c) :
    HasRainbow c graphBowtie := by
  by_contra hno
  unfold t0_W33_M0 at ht
  have hn5 : 5 ≤ n := by omega
  let yW := yWOfRow yRow_W33_M0
  let ws : Fin 4 → ℤ := fun k =>
    match k with | 0 => ws_W33_M0.1 | 1 => ws_W33_M0.2.1 | 2 => ws_W33_M0.2.2.1 | 3 => ws_W33_M0.2.2.2
  let psdSum (p : Pat5) : ℤ :=
    ∑ k : Fin 4, ws k * ((n - 4 : ℤ) * v3S5Raw 6 rainMatch6 (vCut6Of4 pack_W33_M0 k) p +
                         v3D4Raw 6 rainMatch6 (vCut6Of4 pack_W33_M0 k) p)
  have hpsd_nonneg : 0 ≤ ∑ u ∈ U5 n, psdSum (extractPat5 c u) := by
    have hswap : ∑ u ∈ U5 n, psdSum (extractPat5 c u) =
        ∑ k : Fin 4, ws k * ∑ u ∈ U5 n,
          ((n - 4 : ℤ) * v3S5Raw 6 rainMatch6 (vCut6Of4 pack_W33_M0 k) (extractPat5 c u) +
           v3D4Raw 6 rainMatch6 (vCut6Of4 pack_W33_M0 k) (extractPat5 c u)) := by
      simp only [psdSum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (sum_v3_psd_nonneg c hn5 rainMatch6 (vCut6Of4 pack_W33_M0 k))
    fin_cases k <;> decide
  have htotal_le : ∑ u ∈ U5 n,
      (((n - 4 : ℤ) * balA120 6 yW (extractPat5 c u) - balB120 6 yW (extractPat5 c u)) -
       psdSum (extractPat5 c u)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, sum_balance_eq_zero c hn hn5 yW]
    omega
  have hpw : ∀ u ∈ U5 n,
      0 < ((n - 4 : ℤ) * balA120 6 yW (extractPat5 c u) - balB120 6 yW (extractPat5 c u)) -
          psdSum (extractPat5 c u) := by
    intro u hu
    have hu_inj : Function.Injective u := (mem_filter.mp hu).2
    let p := extractPat5 c u
    have hp_val : p.Valid 6 := extractPat5_valid c u
    rcases exists_canon5 p hp_val with ⟨π, σ, hval, hrgs, hmin⟩
    let q := (permPat5 π p).map (permFun σ)
    have hq_mem : orbitsTree6.Mem q := mem_of_checkRGSWitness orbits6_complete q hval hrgs hmin
    have hq_noB : patHasBowtieFast q = false := by
      by_contra h
      have ht' : patHasBowtieFast q = true := by cases h1 : patHasBowtieFast q <;> simp_all
      have hrq := patHasBowtieFast_sound ht'
      have hrp := Pat5.hasRainbow_perm π (Pat5.hasRainbow_recolor (permFun_injective σ) hrq)
      exact hno (hasRainbow_of_extractPat5 hu_inj hrp)
    have hW_eq : patIsW33Fast q = true := by
      have : patIsW33Fast q = isW33Tuple c u := by
        apply Bool.eq_iff_iff.mpr
        rw [patIsW33Fast_iff_prop hval, show isW33Tuple c u = patIsW33Fast p from rfl,
            patIsW33Fast_iff_prop hp_val]
        exact (patIsW33Prop_recolor σ (permPat5 π p)).trans (patIsW33Prop_perm π p)
      rw [this, hW u hu]
    have hq_noM : patHasMonoTriFast q = false := by
      by_contra h
      have ht' : patHasMonoTriFast q = true := by cases h1 : patHasMonoTriFast q <;> simp_all
      exact hM0 (hasMonoTri_of_patHasMonoTriFast hu_inj ht')
    have hball := Pat5Tree.all_sound w33_m0_check q hq_mem
    dsimp only [w33_m0_ok] at hball
    rw [hq_noB, hW_eq, hq_noM] at hball
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hball
    rw [balAB20Fast_eq 6 yRow_W33_M0 cert_W33_M0_yS3 q] at hball
    rcases hsd : rainEvalPack6 ws_W33_M0 pack_W33_M0 q with ⟨sd1, sd2⟩
    rw [hsd] at hball
    have hA : balA120 6 yW p = 6 * balA20Fast 6 yW q := by
      rw [← balA120_perm 6 yW π p, ← balA120_recolor yW σ (permPat5 π p), balA120_eq_six_mul_fast]
    have hB : balB120 6 yW p = 6 * balB20Fast 6 yW q := by
      rw [← balB120_perm 6 yW π p, ← balB120_recolor yW σ (permPat5 π p), balB120_eq_six_mul_fast]
    have hpack := rainEvalPack6_eq ws_W33_M0 pack_W33_M0 hval
    have hpsd_eq : psdSum p =
        (n - 4 : ℤ) * (rainEvalPack6 ws_W33_M0 pack_W33_M0 q).1 +
        (rainEvalPack6 ws_W33_M0 pack_W33_M0 q).2 := by
      rw [hpack.1, hpack.2]
      dsimp only [psdSum]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hS : v3S5Raw 6 rainMatch6 (vCut6Of4 pack_W33_M0 k) p =
          v3S5Raw 6 rainMatch6 (vCut6Of4 pack_W33_M0 k) q := by
        dsimp only [q]
        rw [v3S5Raw_recolor6 _ σ (permPat5_valid π hp_val), v3S5Raw_perm6]
      have hD : v3D4Raw 6 rainMatch6 (vCut6Of4 pack_W33_M0 k) p =
          v3D4Raw 6 rainMatch6 (vCut6Of4 pack_W33_M0 k) q := by
        dsimp only [q]
        rw [v3D4Raw_recolor6 _ σ (permPat5_valid π hp_val), v3D4Raw_perm6]
      rw [hS, hD]; dsimp only [ws, q]; fin_cases k <;> dsimp only <;> ring
    rw [hA, hB, hpsd_eq, hsd]
    have hx_ge : X0_W33_M0 ≤ (n - 4 : ℤ) := by unfold X0_W33_M0; omega
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hball
    rcases hball with ⟨hgap, hX⟩
    generalize (n - 4 : ℤ) = x at hx_ge ⊢
    generalize balA20Fast 6 yW q = a20 at hgap hX ⊢
    generalize balB20Fast 6 yW q = b20 at hX ⊢
    have hxg : 0 ≤ (x - X0_W33_M0) * (6 * a20 - sd1) := mul_nonneg (by omega) (le_of_lt hgap)
    linarith
  have hsum_pos : 0 < ∑ u ∈ U5 n,
      (((n - 4 : ℤ) * balA120 6 yW (extractPat5 c u) - balB120 6 yW (extractPat5 c u)) -
       psdSum (extractPat5 c u)) :=
    Finset.sum_pos hpw (card_U5_pos hn5)
  omega

/-- **Google DeepMind `FormalConjectures` `TopEdgeLabeling` Bridge** for `hasRainbow_Bowtie_of_W33_M0`. -/
theorem fc_hasRainbow_Bowtie_of_W33_M0 {n t : ℕ} (ht : t0_W33_M0 ≤ t) (hn : n = 6 * t + 1)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 6))
    (hbal : Erdos811.EndToEnd.FCIsBalanced C)
    (hW : ∀ u ∈ U5 n,
      isW33Tuple (Erdos811.EndToEnd.balancedColoringOfFC (by decide : 0 < 6) hn C hbal) u = true)
    (hM0 : ¬ HasMonoTri (Erdos811.EndToEnd.balancedColoringOfFC (by decide : 0 < 6) hn C hbal)) :
    ∃ f : graphBowtie.Copy ⊤, Erdos811.EndToEnd.FCIsRainbow f.toHom C := by
  have hr := hasRainbow_Bowtie_of_W33_M0
    (Erdos811.EndToEnd.balancedColoringOfFC (by decide : 0 < 6) hn C hbal) hn ht hW hM0
  exact (Erdos811.EndToEnd.hasRainbow_iff_fc_copy (by decide : 0 < 6) hn C hbal graphBowtie).mp hr

end Erdos811.BowtieWave3
