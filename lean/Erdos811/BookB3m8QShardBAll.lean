import Erdos811.BookB3m8QShardB0
import Erdos811.BookB3m8QShardB1
import Erdos811.BookB3m8QShardB2
import Erdos811.BookB3m8QShardB3
import Erdos811.BookB3m8QShardB4
import Erdos811.BookB3m8QShardB5
import Erdos811.BookB3m8QShardB6
import Erdos811.BookB3m8QShardB7
import Erdos811.BookB3m8QShardB8
import Erdos811.BookB3m8QShardB9
import Erdos811.BookB3m8QShardB10
import Erdos811.BookB3m8QShardB11
import Erdos811.K5MinusP4FastList

namespace Erdos811.BookB3Ge8
open Erdos811

def ranges_bi_m8 : List (ℕ × ℕ) := [(0, 24), (24, 48), (48, 72), (72, 96), (96, 125), (125, 155), (155, 188), (188, 225), (225, 269), (269, 323), (323, 402), (402, 512)]
def cnts_bi_m8 : List (Array ℕ) := [cnt_bi_s0, cnt_bi_s1, cnt_bi_s2, cnt_bi_s3, cnt_bi_s4, cnt_bi_s5, cnt_bi_s6, cnt_bi_s7, cnt_bi_s8, cnt_bi_s9, cnt_bi_s10, cnt_bi_s11]
def qsums_bi_m8 : List (Array ℤ) := [qsum_bi_s0, qsum_bi_s1, qsum_bi_s2, qsum_bi_s3, qsum_bi_s4, qsum_bi_s5, qsum_bi_s6, qsum_bi_s7, qsum_bi_s8, qsum_bi_s9, qsum_bi_s10, qsum_bi_s11]

lemma sz_bi_m8_eq : codes_bi_m8.size = sizes_bi_m8.size := by decide +kernel
lemma hranges_bi_m8 : checkRangesCover 0 (v3FlagsArr 8).size ranges_bi_m8 = true := by decide +kernel
lemma htot_bi_m8 : checkShardsTotal cnts_bi_m8 qsums_bi_m8 sizes_bi_m8 qnum_bi_m8 = true :=
  checkShardsTotal_of_toList cnts_bi_m8 qsums_bi_m8 sizes_bi_m8 qnum_bi_m8 (by decide +kernel)
lemma hlen_bi_m8 : cnts_bi_m8.length = ranges_bi_m8.length ∧ qsums_bi_m8.length = ranges_bi_m8.length := ⟨rfl, rfl⟩
lemma hshards_bi_m8 : ∀ idx, idx < ranges_bi_m8.length →
    checkShardAcc (fun x y => canonV3Code 1 (x, y)) (v3FlagsArr 8) ws_bi_m8 vs_bi_m8 codes_bi_m8
      ranges_bi_m8[idx]!.1 ranges_bi_m8[idx]!.2 cnts_bi_m8[idx]! qsums_bi_m8[idx]! = true := by
  intro idx hidx; match idx with
  | 0 => exact shard_bi_s0_ok
  | 1 => exact shard_bi_s1_ok
  | 2 => exact shard_bi_s2_ok
  | 3 => exact shard_bi_s3_ok
  | 4 => exact shard_bi_s4_ok
  | 5 => exact shard_bi_s5_ok
  | 6 => exact shard_bi_s6_ok
  | 7 => exact shard_bi_s7_ok
  | 8 => exact shard_bi_s8_ok
  | 9 => exact shard_bi_s9_ok
  | 10 => exact shard_bi_s10_ok
  | 11 => exact shard_bi_s11_ok
  | _ + 12 => exact (Nat.not_lt_of_ge (Nat.le_add_left 12 _) hidx).elim

end Erdos811.BookB3Ge8
