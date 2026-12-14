import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard1Data

namespace Erdos811

theorem shard_mono_s0_step12 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (105 - 95 + 1) 95 105 cnt_mono_s0_st12 qsum_mono_s0_st12 = some (cnt_mono_s0_st13, qsum_mono_s0_st13) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_s0_step13 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (115 - 105 + 1) 105 115 cnt_mono_s0_st13 qsum_mono_s0_st13 = some (cnt_mono_s0_st14, qsum_mono_s0_st14) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_s0_step14 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (126 - 115 + 1) 115 126 cnt_mono_s0_st14 qsum_mono_s0_st14 = some (cnt_mono_s0_st15, qsum_mono_s0_st15) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_s0_step15 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (137 - 126 + 1) 126 137 cnt_mono_s0_st15 qsum_mono_s0_st15 = some (cnt_mono_s0_st16, qsum_mono_s0_st16) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
