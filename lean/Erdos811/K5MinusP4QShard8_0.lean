import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard8Data

namespace Erdos811

theorem shard_rain_s2_step0 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (55 - 47 + 1) 47 55 (Array.replicate 981 0) (Array.replicate 981 0) = some (cnt_rain_s2_st1, qsum_rain_s2_st1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_s2_step1 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (63 - 55 + 1) 55 63 cnt_rain_s2_st1 qsum_rain_s2_st1 = some (cnt_rain_s2_st2, qsum_rain_s2_st2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_s2_step2 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (72 - 63 + 1) 63 72 cnt_rain_s2_st2 qsum_rain_s2_st2 = some (cnt_rain_s2, qsum_rain_s2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
