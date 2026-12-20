import Erdos811.K23m6CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K23m6QShard3Data

namespace Erdos811

theorem shard_bi_m6_s1_step3 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 6) ws_bi_m6 vs_bi_m6 codes_bi_m6
      (155 - 123 + 1) 123 155 cnt_bi_m6_s1_st3 qsum_bi_m6_s1_st3 = some (cnt_bi_m6_s1_st4, qsum_bi_m6_s1_st4) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_bi_m6_s1_step4 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 6) ws_bi_m6 vs_bi_m6 codes_bi_m6
      (216 - 155 + 1) 155 216 cnt_bi_m6_s1_st4 qsum_bi_m6_s1_st4 = some (cnt_bi_m6_s1, qsum_bi_m6_s1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
