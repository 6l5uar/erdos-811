import Erdos811.K23m6CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K23m6QShard4Data

namespace Erdos811

theorem shard_rain_m6_s0_step0 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 6) ws_rain_m6 vs_rain_m6 codes_rain_m6
      (11 - 0 + 1) 0 11 (Array.replicate 938 0) (Array.replicate 938 0) = some (cnt_rain_m6_s0_st1, qsum_rain_m6_s0_st1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_m6_s0_step1 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 6) ws_rain_m6 vs_rain_m6 codes_rain_m6
      (23 - 11 + 1) 11 23 cnt_rain_m6_s0_st1 qsum_rain_m6_s0_st1 = some (cnt_rain_m6_s0_st2, qsum_rain_m6_s0_st2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_m6_s0_step2 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 6) ws_rain_m6 vs_rain_m6 codes_rain_m6
      (28 - 23 + 1) 23 28 cnt_rain_m6_s0_st2 qsum_rain_m6_s0_st2 = some (cnt_rain_m6_s0, qsum_rain_m6_s0) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
