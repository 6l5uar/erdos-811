import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard5Data

namespace Erdos811

theorem shard_bi_s3_step0 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (187 - 172 + 1) 172 187 (Array.replicate 931 0) (Array.replicate 931 0) = some (cnt_bi_s3_st1, qsum_bi_s3_st1) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_bi_s3_step1 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (203 - 187 + 1) 187 203 cnt_bi_s3_st1 qsum_bi_s3_st1 = some (cnt_bi_s3_st2, qsum_bi_s3_st2) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_bi_s3_step2 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (222 - 203 + 1) 203 222 cnt_bi_s3_st2 qsum_bi_s3_st2 = some (cnt_bi_s3_st3, qsum_bi_s3_st3) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
