import Erdos811.K23m6CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K23m6QShard5Data

namespace Erdos811

theorem shard_rain_m6_s1_step0 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 6) ws_rain_m6 vs_rain_m6 codes_rain_m6
      (41 - 28 + 1) 28 41 (Array.replicate 938 0) (Array.replicate 938 0) = some (cnt_rain_m6_s1_st1, qsum_rain_m6_s1_st1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_m6_s1_step1 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 6) ws_rain_m6 vs_rain_m6 codes_rain_m6
      (55 - 41 + 1) 41 55 cnt_rain_m6_s1_st1 qsum_rain_m6_s1_st1 = some (cnt_rain_m6_s1_st2, qsum_rain_m6_s1_st2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_m6_s1_step2 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 6) ws_rain_m6 vs_rain_m6 codes_rain_m6
      (64 - 55 + 1) 55 64 cnt_rain_m6_s1_st2 qsum_rain_m6_s1_st2 = some (cnt_rain_m6_s1, qsum_rain_m6_s1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
