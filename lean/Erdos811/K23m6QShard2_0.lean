import Erdos811.K23m6CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K23m6QShard2Data

namespace Erdos811

theorem shard_bi_m6_s0_step0 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 6) ws_bi_m6 vs_bi_m6 codes_bi_m6
      (11 - 0 + 1) 0 11 (Array.replicate 921 0) (Array.replicate 921 0) = some (cnt_bi_m6_s0_st1, qsum_bi_m6_s0_st1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_bi_m6_s0_step1 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 6) ws_bi_m6 vs_bi_m6 codes_bi_m6
      (23 - 11 + 1) 11 23 cnt_bi_m6_s0_st1 qsum_bi_m6_s0_st1 = some (cnt_bi_m6_s0_st2, qsum_bi_m6_s0_st2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_bi_m6_s0_step2 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 6) ws_bi_m6 vs_bi_m6 codes_bi_m6
      (36 - 23 + 1) 23 36 cnt_bi_m6_s0_st2 qsum_bi_m6_s0_st2 = some (cnt_bi_m6_s0_st3, qsum_bi_m6_s0_st3) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
