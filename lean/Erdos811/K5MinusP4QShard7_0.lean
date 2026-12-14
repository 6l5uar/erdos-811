import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard7Data

namespace Erdos811

theorem shard_rain_s1_step0 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (30 - 23 + 1) 23 30 (Array.replicate 981 0) (Array.replicate 981 0) = some (cnt_rain_s1_st1, qsum_rain_s1_st1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_s1_step1 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (38 - 30 + 1) 30 38 cnt_rain_s1_st1 qsum_rain_s1_st1 = some (cnt_rain_s1_st2, qsum_rain_s1_st2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_rain_s1_step2 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (46 - 38 + 1) 38 46 cnt_rain_s1_st2 qsum_rain_s1_st2 = some (cnt_rain_s1_st3, qsum_rain_s1_st3) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
