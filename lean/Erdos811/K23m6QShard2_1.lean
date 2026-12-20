import Erdos811.K23m6CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K23m6QShard2Data

namespace Erdos811

theorem shard_bi_m6_s0_step3 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 6) ws_bi_m6 vs_bi_m6 codes_bi_m6
      (50 - 36 + 1) 36 50 cnt_bi_m6_s0_st3 qsum_bi_m6_s0_st3 = some (cnt_bi_m6_s0_st4, qsum_bi_m6_s0_st4) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_bi_m6_s0_step4 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 6) ws_bi_m6 vs_bi_m6 codes_bi_m6
      (64 - 50 + 1) 50 64 cnt_bi_m6_s0_st4 qsum_bi_m6_s0_st4 = some (cnt_bi_m6_s0, qsum_bi_m6_s0) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
