import Erdos811.K23m6CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K23m6QShard1Data

namespace Erdos811

theorem shard_mono_m6_s0_step0 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
      (11 - 0 + 1) 0 11 (Array.replicate 119 0) (Array.replicate 119 0) = some (cnt_mono_m6_s0_st1, qsum_mono_m6_s0_st1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_m6_s0_step1 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
      (23 - 11 + 1) 11 23 cnt_mono_m6_s0_st1 qsum_mono_m6_s0_st1 = some (cnt_mono_m6_s0_st2, qsum_mono_m6_s0_st2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_m6_s0_step2 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
      (36 - 23 + 1) 23 36 cnt_mono_m6_s0_st2 qsum_mono_m6_s0_st2 = some (cnt_mono_m6_s0_st3, qsum_mono_m6_s0_st3) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_m6_s0_step3 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
      (50 - 36 + 1) 36 50 cnt_mono_m6_s0_st3 qsum_mono_m6_s0_st3 = some (cnt_mono_m6_s0_st4, qsum_mono_m6_s0_st4) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
