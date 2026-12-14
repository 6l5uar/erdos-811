import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard13Data

namespace Erdos811

theorem shard_rain_s7_step0 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (245 - 223 + 1) 223 245 (Array.replicate 981 0) (Array.replicate 981 0) = some (cnt_rain_s7_st1, qsum_rain_s7_st1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_s7_step1 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (274 - 245 + 1) 245 274 cnt_rain_s7_st1 qsum_rain_s7_st1 = some (cnt_rain_s7_st2, qsum_rain_s7_st2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_s7_step2 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (343 - 274 + 1) 274 343 cnt_rain_s7_st2 qsum_rain_s7_st2 = some (cnt_rain_s7, qsum_rain_s7) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
