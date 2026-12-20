import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard3Data

namespace Erdos811

theorem shard_bi_s1_step3 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (81 - 72 + 1) 72 81 cnt_bi_s1_st3 qsum_bi_s1_st3 = some (cnt_bi_s1_st4, qsum_bi_s1_st4) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_bi_s1_step4 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (90 - 81 + 1) 81 90 cnt_bi_s1_st4 qsum_bi_s1_st4 = some (cnt_bi_s1_st5, qsum_bi_s1_st5) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_bi_s1_step5 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (100 - 90 + 1) 90 100 cnt_bi_s1_st5 qsum_bi_s1_st5 = some (cnt_bi_s1_st6, qsum_bi_s1_st6) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
