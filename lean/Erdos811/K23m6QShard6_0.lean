import Erdos811.K23m6CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K23m6QShard6Data

namespace Erdos811

theorem shard_rain_m6_s2_step0 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 6) ws_rain_m6 vs_rain_m6 codes_rain_m6
      (81 - 64 + 1) 64 81 (Array.replicate 938 0) (Array.replicate 938 0) = some (cnt_rain_m6_s2_st1, qsum_rain_m6_s2_st1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_m6_s2_step1 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 6) ws_rain_m6 vs_rain_m6 codes_rain_m6
      (100 - 81 + 1) 81 100 cnt_rain_m6_s2_st1 qsum_rain_m6_s2_st1 = some (cnt_rain_m6_s2_st2, qsum_rain_m6_s2_st2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_m6_s2_step2 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 6) ws_rain_m6 vs_rain_m6 codes_rain_m6
      (108 - 100 + 1) 100 108 cnt_rain_m6_s2_st2 qsum_rain_m6_s2_st2 = some (cnt_rain_m6_s2, qsum_rain_m6_s2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
