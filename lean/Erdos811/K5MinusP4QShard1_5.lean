import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard1Data

namespace Erdos811

theorem shard_mono_s0_step20 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (208 - 191 + 1) 191 208 cnt_mono_s0_st20 qsum_mono_s0_st20 = some (cnt_mono_s0_st21, qsum_mono_s0_st21) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_s0_step21 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (227 - 208 + 1) 208 227 cnt_mono_s0_st21 qsum_mono_s0_st21 = some (cnt_mono_s0_st22, qsum_mono_s0_st22) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_s0_step22 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (250 - 227 + 1) 227 250 cnt_mono_s0_st22 qsum_mono_s0_st22 = some (cnt_mono_s0_st23, qsum_mono_s0_st23) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_s0_step23 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (282 - 250 + 1) 250 282 cnt_mono_s0_st23 qsum_mono_s0_st23 = some (cnt_mono_s0_st24, qsum_mono_s0_st24) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
