import Erdos811.K23m6CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K23m6QShard7Data

namespace Erdos811

theorem shard_rain_m6_s3_step0 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 6) ws_rain_m6 vs_rain_m6 codes_rain_m6
      (134 - 108 + 1) 108 134 (Array.replicate 938 0) (Array.replicate 938 0) = some (cnt_rain_m6_s3_st1, qsum_rain_m6_s3_st1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_m6_s3_step1 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 6) ws_rain_m6 vs_rain_m6 codes_rain_m6
      (174 - 134 + 1) 134 174 cnt_rain_m6_s3_st1 qsum_rain_m6_s3_st1 = some (cnt_rain_m6_s3_st2, qsum_rain_m6_s3_st2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_m6_s3_step2 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 6) ws_rain_m6 vs_rain_m6 codes_rain_m6
      (216 - 174 + 1) 174 216 cnt_rain_m6_s3_st2 qsum_rain_m6_s3_st2 = some (cnt_rain_m6_s3, qsum_rain_m6_s3) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
