import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard1Data

namespace Erdos811

theorem shard_mono_s0_step4 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (36 - 28 + 1) 28 36 cnt_mono_s0_st4 qsum_mono_s0_st4 = some (cnt_mono_s0_st5, qsum_mono_s0_st5) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_s0_step5 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (44 - 36 + 1) 36 44 cnt_mono_s0_st5 qsum_mono_s0_st5 = some (cnt_mono_s0_st6, qsum_mono_s0_st6) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_s0_step6 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (52 - 44 + 1) 44 52 cnt_mono_s0_st6 qsum_mono_s0_st6 = some (cnt_mono_s0_st7, qsum_mono_s0_st7) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_s0_step7 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (60 - 52 + 1) 52 60 cnt_mono_s0_st7 qsum_mono_s0_st7 = some (cnt_mono_s0_st8, qsum_mono_s0_st8) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
