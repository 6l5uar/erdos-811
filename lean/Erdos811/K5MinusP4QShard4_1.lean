import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard4Data

namespace Erdos811

theorem shard_bi_s2_step3 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (145 - 133 + 1) 133 145 cnt_bi_s2_st3 qsum_bi_s2_st3 = some (cnt_bi_s2_st4, qsum_bi_s2_st4) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_bi_s2_step4 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (158 - 145 + 1) 145 158 cnt_bi_s2_st4 qsum_bi_s2_st4 = some (cnt_bi_s2_st5, qsum_bi_s2_st5) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_bi_s2_step5 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (172 - 158 + 1) 158 172 cnt_bi_s2_st5 qsum_bi_s2_st5 = some (cnt_bi_s2, qsum_bi_s2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
