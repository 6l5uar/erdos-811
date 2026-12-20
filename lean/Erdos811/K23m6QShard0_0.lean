import Erdos811.K23m6CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K23m6QShard0Data

namespace Erdos811

theorem shard_v1_m6_s0_step0 :
    shardLoopI (fun x y => canonV1Flat (x, y)) (v1FlagsArr 6) ws_v1_m6 vs_v1_m6 codes_v1_m6
      (21 - 0 + 1) 0 21 (Array.replicate 56 0) (Array.replicate 56 0) = some (cnt_v1_m6_s0_st1, qsum_v1_m6_s0_st1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_v1_m6_s0_step1 :
    shardLoopI (fun x y => canonV1Flat (x, y)) (v1FlagsArr 6) ws_v1_m6 vs_v1_m6 codes_v1_m6
      (48 - 21 + 1) 21 48 cnt_v1_m6_s0_st1 qsum_v1_m6_s0_st1 = some (cnt_v1_m6_s0_st2, qsum_v1_m6_s0_st2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_v1_m6_s0_step2 :
    shardLoopI (fun x y => canonV1Flat (x, y)) (v1FlagsArr 6) ws_v1_m6 vs_v1_m6 codes_v1_m6
      (92 - 48 + 1) 48 92 cnt_v1_m6_s0_st2 qsum_v1_m6_s0_st2 = some (cnt_v1_m6_s0_st3, qsum_v1_m6_s0_st3) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_v1_m6_s0_step3 :
    shardLoopI (fun x y => canonV1Flat (x, y)) (v1FlagsArr 6) ws_v1_m6 vs_v1_m6 codes_v1_m6
      (126 - 92 + 1) 92 126 cnt_v1_m6_s0_st3 qsum_v1_m6_s0_st3 = some (cnt_v1_m6_s0, qsum_v1_m6_s0) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
