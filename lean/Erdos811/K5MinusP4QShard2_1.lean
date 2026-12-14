import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard2Data

namespace Erdos811

theorem shard_bi_s0_step3 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (28 - 21 + 1) 21 28 cnt_bi_s0_st3 qsum_bi_s0_st3 = some (cnt_bi_s0_st4, qsum_bi_s0_st4) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_bi_s0_step4 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (36 - 28 + 1) 28 36 cnt_bi_s0_st4 qsum_bi_s0_st4 = some (cnt_bi_s0_st5, qsum_bi_s0_st5) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_bi_s0_step5 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (44 - 36 + 1) 36 44 cnt_bi_s0_st5 qsum_bi_s0_st5 = some (cnt_bi_s0_st6, qsum_bi_s0_st6) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
