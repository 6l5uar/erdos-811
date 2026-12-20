import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard0Data

namespace Erdos811

theorem shard_v1_s0_step0 :
    shardLoopI (fun x y => canonV1Flat (x, y)) (v1FlagsArr 7) ws_v1_m7 vs_v1_m7 codes_v1_m7
      (13 - 0 + 1) 0 13 (Array.replicate 56 0) (Array.replicate 56 0) = some (cnt_v1_s0_st1, qsum_v1_s0_st1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_v1_s0_step1 :
    shardLoopI (fun x y => canonV1Flat (x, y)) (v1FlagsArr 7) ws_v1_m7 vs_v1_m7 codes_v1_m7
      (27 - 13 + 1) 13 27 cnt_v1_s0_st1 qsum_v1_s0_st1 = some (cnt_v1_s0_st2, qsum_v1_s0_st2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_v1_s0_step2 :
    shardLoopI (fun x y => canonV1Flat (x, y)) (v1FlagsArr 7) ws_v1_m7 vs_v1_m7 codes_v1_m7
      (42 - 27 + 1) 27 42 cnt_v1_s0_st2 qsum_v1_s0_st2 = some (cnt_v1_s0_st3, qsum_v1_s0_st3) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_v1_s0_step3 :
    shardLoopI (fun x y => canonV1Flat (x, y)) (v1FlagsArr 7) ws_v1_m7 vs_v1_m7 codes_v1_m7
      (59 - 42 + 1) 42 59 cnt_v1_s0_st3 qsum_v1_s0_st3 = some (cnt_v1_s0_st4, qsum_v1_s0_st4) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
