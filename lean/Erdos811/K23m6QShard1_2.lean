import Erdos811.K23m6CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K23m6QShard1Data

namespace Erdos811

theorem shard_mono_m6_s0_step8 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
      (160 - 126 + 1) 126 160 cnt_mono_m6_s0_st8 qsum_mono_m6_s0_st8 = some (cnt_mono_m6_s0_st9, qsum_mono_m6_s0_st9) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_m6_s0_step9 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
      (216 - 160 + 1) 160 216 cnt_mono_m6_s0_st9 qsum_mono_m6_s0_st9 = some (cnt_mono_m6_s0, qsum_mono_m6_s0) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
