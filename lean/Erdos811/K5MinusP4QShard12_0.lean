import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard12Data

namespace Erdos811

theorem shard_rain_s6_step0 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (187 - 172 + 1) 172 187 (Array.replicate 981 0) (Array.replicate 981 0) = some (cnt_rain_s6_st1, qsum_rain_s6_st1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_s6_step1 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (203 - 187 + 1) 187 203 cnt_rain_s6_st1 qsum_rain_s6_st1 = some (cnt_rain_s6_st2, qsum_rain_s6_st2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_s6_step2 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (222 - 203 + 1) 203 222 cnt_rain_s6_st2 qsum_rain_s6_st2 = some (cnt_rain_s6_st3, qsum_rain_s6_st3) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
