import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard12Data

namespace Erdos811

theorem shard_rain_s6_step3 :
    shardLoopI (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
      (223 - 222 + 1) 222 223 cnt_rain_s6_st3 qsum_rain_s6_st3 = some (cnt_rain_s6, qsum_rain_s6) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
