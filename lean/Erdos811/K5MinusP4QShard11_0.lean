import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard11Data

namespace Erdos811

theorem shard_rain_s5_step0 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (146 - 134 + 1) 134 146 (Array.replicate 981 0) (Array.replicate 981 0) = some (cnt_rain_s5_st1, qsum_rain_s5_st1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_s5_step1 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (159 - 146 + 1) 146 159 cnt_rain_s5_st1 qsum_rain_s5_st1 = some (cnt_rain_s5_st2, qsum_rain_s5_st2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_s5_step2 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (172 - 159 + 1) 159 172 cnt_rain_s5_st2 qsum_rain_s5_st2 = some (cnt_rain_s5, qsum_rain_s5) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
