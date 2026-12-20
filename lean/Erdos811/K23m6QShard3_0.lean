import Erdos811.K23m6CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K23m6QShard3Data

namespace Erdos811

theorem shard_bi_m6_s1_step0 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 6) ws_bi_m6 vs_bi_m6 codes_bi_m6
      (81 - 64 + 1) 64 81 (Array.replicate 921 0) (Array.replicate 921 0) = some (cnt_bi_m6_s1_st1, qsum_bi_m6_s1_st1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_bi_m6_s1_step1 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 6) ws_bi_m6 vs_bi_m6 codes_bi_m6
      (100 - 81 + 1) 81 100 cnt_bi_m6_s1_st1 qsum_bi_m6_s1_st1 = some (cnt_bi_m6_s1_st2, qsum_bi_m6_s1_st2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_bi_m6_s1_step2 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 6) ws_bi_m6 vs_bi_m6 codes_bi_m6
      (123 - 100 + 1) 100 123 cnt_bi_m6_s1_st2 qsum_bi_m6_s1_st2 = some (cnt_bi_m6_s1_st3, qsum_bi_m6_s1_st3) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
