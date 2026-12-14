import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard2Data

namespace Erdos811

theorem shard_bi_s0_step6 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (47 - 44 + 1) 44 47 cnt_bi_s0_st6 qsum_bi_s0_st6 = some (cnt_bi_s0, qsum_bi_s0) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
