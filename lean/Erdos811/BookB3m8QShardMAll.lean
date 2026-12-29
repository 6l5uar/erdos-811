import Erdos811.BookB3m8QShardM0
import Erdos811.BookB3m8QShardM1
import Erdos811.BookB3m8QShardM2
import Erdos811.BookB3m8QShardM3
import Erdos811.BookB3m8QShardM4
import Erdos811.BookB3m8QShardM5
import Erdos811.BookB3m8QShardM6
import Erdos811.BookB3m8QShardM7
import Erdos811.BookB3m8QShardM8
import Erdos811.BookB3m8QShardM9
import Erdos811.BookB3m8QShardM10
import Erdos811.BookB3m8QShardM11
import Erdos811.K5MinusP4FastList

namespace Erdos811.BookB3Ge8
open Erdos811

def ranges_mono_m8 : List (ℕ × ℕ) := [(0, 24), (24, 48), (48, 72), (72, 96), (96, 125), (125, 155), (155, 188), (188, 225), (225, 269), (269, 323), (323, 402), (402, 512)]
def cnts_mono_m8 : List (Array ℕ) := [cnt_mono_s0, cnt_mono_s1, cnt_mono_s2, cnt_mono_s3, cnt_mono_s4, cnt_mono_s5, cnt_mono_s6, cnt_mono_s7, cnt_mono_s8, cnt_mono_s9, cnt_mono_s10, cnt_mono_s11]
def qsums_mono_m8 : List (Array ℤ) := [qsum_mono_s0, qsum_mono_s1, qsum_mono_s2, qsum_mono_s3, qsum_mono_s4, qsum_mono_s5, qsum_mono_s6, qsum_mono_s7, qsum_mono_s8, qsum_mono_s9, qsum_mono_s10, qsum_mono_s11]

lemma sz_mono_m8_eq : codes_mono_m8.size = sizes_mono_m8.size := by decide +kernel
lemma hranges_mono_m8 : checkRangesCover 0 (v3FlagsArr 8).size ranges_mono_m8 = true := by decide +kernel
lemma htot_mono_m8 : checkShardsTotal cnts_mono_m8 qsums_mono_m8 sizes_mono_m8 qnum_mono_m8 = true :=
  checkShardsTotal_of_toList cnts_mono_m8 qsums_mono_m8 sizes_mono_m8 qnum_mono_m8 (by decide +kernel)
lemma hlen_mono_m8 : cnts_mono_m8.length = ranges_mono_m8.length ∧ qsums_mono_m8.length = ranges_mono_m8.length := ⟨rfl, rfl⟩
lemma hshards_mono_m8 : ∀ idx, idx < ranges_mono_m8.length →
    checkShardAcc (fun x y => canonV3Code 0 (x, y)) (v3FlagsArr 8) ws_mono_m8 vs_mono_m8 codes_mono_m8
      ranges_mono_m8[idx]!.1 ranges_mono_m8[idx]!.2 cnts_mono_m8[idx]! qsums_mono_m8[idx]! = true := by
  intro idx hidx; match idx with
  | 0 => exact shard_mono_s0_ok
  | 1 => exact shard_mono_s1_ok
  | 2 => exact shard_mono_s2_ok
  | 3 => exact shard_mono_s3_ok
  | 4 => exact shard_mono_s4_ok
  | 5 => exact shard_mono_s5_ok
  | 6 => exact shard_mono_s6_ok
  | 7 => exact shard_mono_s7_ok
  | 8 => exact shard_mono_s8_ok
  | 9 => exact shard_mono_s9_ok
  | 10 => exact shard_mono_s10_ok
  | 11 => exact shard_mono_s11_ok
  | _ + 12 => exact (Nat.not_lt_of_ge (Nat.le_add_left 12 _) hidx).elim

end Erdos811.BookB3Ge8
