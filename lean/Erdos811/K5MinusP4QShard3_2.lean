import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard3Data

namespace Erdos811

theorem shard_bi_s1_step6 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (101 - 100 + 1) 100 101 cnt_bi_s1_st6 qsum_bi_s1_st6 = some (cnt_bi_s1, qsum_bi_s1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
