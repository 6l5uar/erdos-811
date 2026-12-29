import Erdos811.BookB3m8QShardR0
import Erdos811.BookB3m8QShardR1
import Erdos811.BookB3m8QShardR2
import Erdos811.BookB3m8QShardR3
import Erdos811.BookB3m8QShardR4
import Erdos811.BookB3m8QShardR5
import Erdos811.BookB3m8QShardR6
import Erdos811.BookB3m8QShardR7
import Erdos811.BookB3m8QShardR8
import Erdos811.BookB3m8QShardR9
import Erdos811.BookB3m8QShardR10
import Erdos811.BookB3m8QShardR11
import Erdos811.K5MinusP4FastList

namespace Erdos811.BookB3Ge8
open Erdos811

def ranges_rain_m8 : List (ℕ × ℕ) := [(0, 24), (24, 48), (48, 72), (72, 96), (96, 125), (125, 155), (155, 188), (188, 225), (225, 269), (269, 323), (323, 402), (402, 512)]
def cnts_rain_m8 : List (Array ℕ) := [cnt_rain_s0, cnt_rain_s1, cnt_rain_s2, cnt_rain_s3, cnt_rain_s4, cnt_rain_s5, cnt_rain_s6, cnt_rain_s7, cnt_rain_s8, cnt_rain_s9, cnt_rain_s10, cnt_rain_s11]
def qsums_rain_m8 : List (Array ℤ) := [qsum_rain_s0, qsum_rain_s1, qsum_rain_s2, qsum_rain_s3, qsum_rain_s4, qsum_rain_s5, qsum_rain_s6, qsum_rain_s7, qsum_rain_s8, qsum_rain_s9, qsum_rain_s10, qsum_rain_s11]

lemma sz_rain_m8_eq : codes_rain_m8.size = sizes_rain_m8.size := by decide +kernel
lemma hranges_rain_m8 : checkRangesCover 0 (v3FlagsArr 8).size ranges_rain_m8 = true := by decide +kernel
lemma htot_rain_m8 : checkShardsTotal cnts_rain_m8 qsums_rain_m8 sizes_rain_m8 qnum_rain_m8 = true :=
  checkShardsTotal_of_toList cnts_rain_m8 qsums_rain_m8 sizes_rain_m8 qnum_rain_m8 (by decide +kernel)
lemma hlen_rain_m8 : cnts_rain_m8.length = ranges_rain_m8.length ∧ qsums_rain_m8.length = ranges_rain_m8.length := ⟨rfl, rfl⟩
lemma hshards_rain_m8 : ∀ idx, idx < ranges_rain_m8.length →
    checkShardAcc (fun x y => canonV3Code 2 (x, y)) (v3FlagsArr 8) ws_rain_m8 vs_rain_m8 codes_rain_m8
      ranges_rain_m8[idx]!.1 ranges_rain_m8[idx]!.2 cnts_rain_m8[idx]! qsums_rain_m8[idx]! = true := by
  intro idx hidx; match idx with
  | 0 => exact shard_rain_s0_ok
  | 1 => exact shard_rain_s1_ok
  | 2 => exact shard_rain_s2_ok
  | 3 => exact shard_rain_s3_ok
  | 4 => exact shard_rain_s4_ok
  | 5 => exact shard_rain_s5_ok
  | 6 => exact shard_rain_s6_ok
  | 7 => exact shard_rain_s7_ok
  | 8 => exact shard_rain_s8_ok
  | 9 => exact shard_rain_s9_ok
  | 10 => exact shard_rain_s10_ok
  | 11 => exact shard_rain_s11_ok
  | _ + 12 => exact (Nat.not_lt_of_ge (Nat.le_add_left 12 _) hidx).elim

end Erdos811.BookB3Ge8
