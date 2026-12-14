import Erdos811.Orbits7
import Erdos811.K5MinusP4QShard0
import Erdos811.K5MinusP4QShard1
import Erdos811.K5MinusP4QShard2
import Erdos811.K5MinusP4QShard3
import Erdos811.K5MinusP4QShard4
import Erdos811.K5MinusP4QShard5
import Erdos811.K5MinusP4QShard6
import Erdos811.K5MinusP4QShard7
import Erdos811.K5MinusP4QShard8
import Erdos811.K5MinusP4QShard9
import Erdos811.K5MinusP4QShard10
import Erdos811.K5MinusP4QShard11
import Erdos811.K5MinusP4QShard12
import Erdos811.K5MinusP4QShard13
import Erdos811.K5MinusP4Check0
import Erdos811.K5MinusP4Check1
import Erdos811.K5MinusP4Check2
import Erdos811.K5MinusP4Check3

/-!
# Step 2: Monochromatic Triangle Lower Bound for `K_5 - (P_3 ⊔ K_2)` at `m = 7`

Proves that any balanced 7-coloring of `K_n` (`n = 7t + 1 ≥ 9924`, i.e. `t ≥ 1418`)
without a rainbow `K_5 - (P_3 ⊔ K_2)` satisfies `n (n - 1) (n - 2) < 2500 * orderedMonoTri c`
(i.e. `M(G) > 1/2500`), matching `verify_k5p4_m7_mono_exact.py` and `k5p4_m7_mono_cert.json`.
-/

namespace Erdos811

private lemma check_v1_ranges :
    checkRangesCover 0 (v1FlagsArr 7).size [(0, 196)] = true := by
  decide +kernel

private lemma check_v1_total :
    checkShardsTotal [cnt_v1_s0] [qsum_v1_s0] sizes_v1_m7 qnum_v1_m7 = true :=
  checkShardsTotal_of_toList [cnt_v1_s0] [qsum_v1_s0] sizes_v1_m7 qnum_v1_m7 (by decide +kernel)

private lemma check_mono_ranges :
    checkRangesCover 0 (v3FlagsArr 7).size [(0, 343)] = true := by
  decide +kernel

private lemma check_mono_total :
    checkShardsTotal [cnt_mono_s0] [qsum_mono_s0] sizes_mono_m7 qnum_mono_m7 = true :=
  checkShardsTotal_of_toList [cnt_mono_s0] [qsum_mono_s0] sizes_mono_m7 qnum_mono_m7 (by decide +kernel)

private lemma check_bi_ranges :
    checkRangesCover 0 (v3FlagsArr 7).size [(0, 47), (47, 101), (101, 172), (172, 343)] = true := by
  decide +kernel

private lemma check_bi_total :
    checkShardsTotal [cnt_bi_s0, cnt_bi_s1, cnt_bi_s2, cnt_bi_s3]
      [qsum_bi_s0, qsum_bi_s1, qsum_bi_s2, qsum_bi_s3] sizes_bi_m7 qnum_bi_m7 = true :=
  checkShardsTotal_of_toList [cnt_bi_s0, cnt_bi_s1, cnt_bi_s2, cnt_bi_s3]
    [qsum_bi_s0, qsum_bi_s1, qsum_bi_s2, qsum_bi_s3] sizes_bi_m7 qnum_bi_m7 (by decide +kernel)

private lemma check_rain_ranges :
    checkRangesCover 0 (v3FlagsArr 7).size
      [(0, 23), (23, 47), (47, 72), (72, 101), (101, 134), (134, 172), (172, 223), (223, 343)] = true := by
  decide +kernel

private lemma check_rain_total :
    checkShardsTotal [cnt_rain_s0, cnt_rain_s1, cnt_rain_s2, cnt_rain_s3,
        cnt_rain_s4, cnt_rain_s5, cnt_rain_s6, cnt_rain_s7]
      [qsum_rain_s0, qsum_rain_s1, qsum_rain_s2, qsum_rain_s3,
        qsum_rain_s4, qsum_rain_s5, qsum_rain_s6, qsum_rain_s7]
      sizes_rain_m7 qnum_rain_m7 = true :=
  checkShardsTotal_of_toList [cnt_rain_s0, cnt_rain_s1, cnt_rain_s2, cnt_rain_s3,
      cnt_rain_s4, cnt_rain_s5, cnt_rain_s6, cnt_rain_s7]
    [qsum_rain_s0, qsum_rain_s1, qsum_rain_s2, qsum_rain_s3,
      qsum_rain_s4, qsum_rain_s5, qsum_rain_s6, qsum_rain_s7]
    sizes_rain_m7 qnum_rain_m7 (by decide +kernel)

/-- Exact monochromatic triangle lower bound for `n = 7t + 1 ≥ 9924`. -/
theorem k5MinusP4_monoTri_lb_n {n t : ℕ} (c : BalancedColoring n 7 t)
    (hn : n = 7 * t + 1) (hn9924 : 9924 ≤ n)
    (hno : ¬ HasRainbow c graphK5MinusP4) :
    n * (n - 1) * (n - 2) < 2500 * orderedMonoTri c := by
  have hTree := orbitsTree7_all_of_quarters k5p4_check_q0 k5p4_check_q1 k5p4_check_q2 k5p4_check_q3
    k5p4_check_r k5p4_check_rL k5p4_check_rR
  have hOrbits : ∀ p : Pat5, p.Valid 7 → p.IsRGS → p.IsS5Min →
      checkOrbitK5P4 yRow_K5MinusP4_m7 codes_v1_m7 qint_v1_m7
        codes_mono_m7 qint_mono_m7 codes_bi_m7 qint_bi_m7 codes_rain_m7 qint_rain_m7 p = true :=
    fun p hp hrgs hmin => Pat5Tree.all_sound hTree p (mem_of_checkRGSWitness orbits7_complete p hp hrgs hmin)
  exact k5MinusP4_monoTri_of_cert yRow_K5MinusP4_m7 yRow_K5MinusP4_m7_s3
    codes_v1_m7 codes_v1_m7_sorted sizes_v1_m7 qnum_v1_m7 qint_v1_m7 sz_v1_m7_eq qint_v1_m7_scale
    ws_v1_m7 ws_v1_m7_nonneg vs_v1_m7 [(0, 196)] check_v1_ranges
    [cnt_v1_s0] [qsum_v1_s0] check_v1_total ⟨rfl, rfl⟩
    (fun idx hidx => by
      match idx with
      | 0 => exact shard_v1_s0_ok
      | _ + 1 => exact (Nat.not_lt_of_ge (Nat.le_add_left 1 _) hidx).elim)
    codes_mono_m7 codes_mono_m7_sorted sizes_mono_m7 qnum_mono_m7 qint_mono_m7 sz_mono_m7_eq qint_mono_m7_scale
    ws_mono_m7 ws_mono_m7_nonneg vs_mono_m7 [(0, 343)] check_mono_ranges
    [cnt_mono_s0] [qsum_mono_s0] check_mono_total ⟨rfl, rfl⟩
    (fun idx hidx => by
      match idx with
      | 0 => exact shard_mono_s0_ok
      | _ + 1 => exact (Nat.not_lt_of_ge (Nat.le_add_left 1 _) hidx).elim)
    codes_bi_m7 codes_bi_m7_sorted sizes_bi_m7 qnum_bi_m7 qint_bi_m7 sz_bi_m7_eq qint_bi_m7_scale
    ws_bi_m7 ws_bi_m7_nonneg vs_bi_m7 [(0, 47), (47, 101), (101, 172), (172, 343)] check_bi_ranges
    [cnt_bi_s0, cnt_bi_s1, cnt_bi_s2, cnt_bi_s3]
    [qsum_bi_s0, qsum_bi_s1, qsum_bi_s2, qsum_bi_s3] check_bi_total ⟨rfl, rfl⟩
    (fun idx hidx => by
      match idx with
      | 0 => exact shard_bi_s0_ok
      | 1 => exact shard_bi_s1_ok
      | 2 => exact shard_bi_s2_ok
      | 3 => exact shard_bi_s3_ok
      | _ + 4 => exact (Nat.not_lt_of_ge (Nat.le_add_left 4 _) hidx).elim)
    codes_rain_m7 codes_rain_m7_sorted sizes_rain_m7 qnum_rain_m7 qint_rain_m7 sz_rain_m7_eq qint_rain_m7_scale
    ws_rain_m7 ws_rain_m7_nonneg vs_rain_m7
    [(0, 23), (23, 47), (47, 72), (72, 101), (101, 134), (134, 172), (172, 223), (223, 343)] check_rain_ranges
    [cnt_rain_s0, cnt_rain_s1, cnt_rain_s2, cnt_rain_s3, cnt_rain_s4, cnt_rain_s5, cnt_rain_s6, cnt_rain_s7]
    [qsum_rain_s0, qsum_rain_s1, qsum_rain_s2, qsum_rain_s3, qsum_rain_s4, qsum_rain_s5, qsum_rain_s6, qsum_rain_s7]
    check_rain_total ⟨rfl, rfl⟩
    (fun idx hidx => by
      match idx with
      | 0 => exact shard_rain_s0_ok
      | 1 => exact shard_rain_s1_ok
      | 2 => exact shard_rain_s2_ok
      | 3 => exact shard_rain_s3_ok
      | 4 => exact shard_rain_s4_ok
      | 5 => exact shard_rain_s5_ok
      | 6 => exact shard_rain_s6_ok
      | 7 => exact shard_rain_s7_ok
      | _ + 8 => exact (Nat.not_lt_of_ge (Nat.le_add_left 8 _) hidx).elim)
    hOrbits c hn hn9924 hno

/-- Exact monochromatic triangle lower bound for `t ≥ 1418` (`n = 7t + 1 ≥ 9927`). -/
theorem k5MinusP4_monoTri_lb {n t : ℕ} (c : BalancedColoring n 7 t)
    (hn : n = 7 * t + 1) (ht : 1418 ≤ t)
    (hno : ¬ HasRainbow c graphK5MinusP4) :
    n * (n - 1) * (n - 2) < 2500 * orderedMonoTri c :=
  k5MinusP4_monoTri_lb_n c hn (by omega) hno

end Erdos811
