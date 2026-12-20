import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard9Data

namespace Erdos811

theorem shard_rain_s3_step0 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (81 - 72 + 1) 72 81 (Array.replicate 981 0) (Array.replicate 981 0) = some (cnt_rain_s3_st1, qsum_rain_s3_st1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_s3_step1 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (90 - 81 + 1) 81 90 cnt_rain_s3_st1 qsum_rain_s3_st1 = some (cnt_rain_s3_st2, qsum_rain_s3_st2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_s3_step2 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (100 - 90 + 1) 90 100 cnt_rain_s3_st2 qsum_rain_s3_st2 = some (cnt_rain_s3_st3, qsum_rain_s3_st3) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
