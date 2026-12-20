import Erdos811.K23m6CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K23m6QShard1Data

namespace Erdos811

theorem shard_mono_m6_s0_step4 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
      (65 - 50 + 1) 50 65 cnt_mono_m6_s0_st4 qsum_mono_m6_s0_st4 = some (cnt_mono_m6_s0_st5, qsum_mono_m6_s0_st5) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_m6_s0_step5 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
      (82 - 65 + 1) 65 82 cnt_mono_m6_s0_st5 qsum_mono_m6_s0_st5 = some (cnt_mono_m6_s0_st6, qsum_mono_m6_s0_st6) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_m6_s0_step6 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
      (102 - 82 + 1) 82 102 cnt_mono_m6_s0_st6 qsum_mono_m6_s0_st6 = some (cnt_mono_m6_s0_st7, qsum_mono_m6_s0_st7) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_m6_s0_step7 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
      (126 - 102 + 1) 102 126 cnt_mono_m6_s0_st7 qsum_mono_m6_s0_st7 = some (cnt_mono_m6_s0_st8, qsum_mono_m6_s0_st8) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
