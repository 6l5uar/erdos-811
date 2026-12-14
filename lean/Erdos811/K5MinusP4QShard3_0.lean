import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard3Data

namespace Erdos811

theorem shard_bi_s1_step0 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (55 - 47 + 1) 47 55 (Array.replicate 931 0) (Array.replicate 931 0) = some (cnt_bi_s1_st1, qsum_bi_s1_st1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_bi_s1_step1 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (63 - 55 + 1) 55 63 cnt_bi_s1_st1 qsum_bi_s1_st1 = some (cnt_bi_s1_st2, qsum_bi_s1_st2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_bi_s1_step2 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (72 - 63 + 1) 63 72 cnt_bi_s1_st2 qsum_bi_s1_st2 = some (cnt_bi_s1_st3, qsum_bi_s1_st3) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
