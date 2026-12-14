import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard1Data

namespace Erdos811

theorem shard_mono_s0_step8 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (68 - 60 + 1) 60 68 cnt_mono_s0_st8 qsum_mono_s0_st8 = some (cnt_mono_s0_st9, qsum_mono_s0_st9) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_s0_step9 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (77 - 68 + 1) 68 77 cnt_mono_s0_st9 qsum_mono_s0_st9 = some (cnt_mono_s0_st10, qsum_mono_s0_st10) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_s0_step10 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (86 - 77 + 1) 77 86 cnt_mono_s0_st10 qsum_mono_s0_st10 = some (cnt_mono_s0_st11, qsum_mono_s0_st11) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_s0_step11 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (95 - 86 + 1) 86 95 cnt_mono_s0_st11 qsum_mono_s0_st11 = some (cnt_mono_s0_st12, qsum_mono_s0_st12) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
