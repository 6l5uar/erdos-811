import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard0Data

namespace Erdos811

theorem shard_v1_s0_step4 :
    shardLoopI (fun x y => canonV1Flat (x, y)) (v1FlagsArr 7) ws_v1_m7 vs_v1_m7 codes_v1_m7
      (78 - 59 + 1) 59 78 cnt_v1_s0_st4 qsum_v1_s0_st4 = some (cnt_v1_s0_st5, qsum_v1_s0_st5) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_v1_s0_step5 :
    shardLoopI (fun x y => canonV1Flat (x, y)) (v1FlagsArr 7) ws_v1_m7 vs_v1_m7 codes_v1_m7
      (101 - 78 + 1) 78 101 cnt_v1_s0_st5 qsum_v1_s0_st5 = some (cnt_v1_s0_st6, qsum_v1_s0_st6) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_v1_s0_step6 :
    shardLoopI (fun x y => canonV1Flat (x, y)) (v1FlagsArr 7) ws_v1_m7 vs_v1_m7 codes_v1_m7
      (132 - 101 + 1) 101 132 cnt_v1_s0_st6 qsum_v1_s0_st6 = some (cnt_v1_s0_st7, qsum_v1_s0_st7) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_v1_s0_step7 :
    shardLoopI (fun x y => canonV1Flat (x, y)) (v1FlagsArr 7) ws_v1_m7 vs_v1_m7 codes_v1_m7
      (196 - 132 + 1) 132 196 cnt_v1_s0_st7 qsum_v1_s0_st7 = some (cnt_v1_s0, qsum_v1_s0) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
