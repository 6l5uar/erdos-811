import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard5Data

namespace Erdos811

theorem shard_bi_s3_step3 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (244 - 222 + 1) 222 244 cnt_bi_s3_st3 qsum_bi_s3_st3 = some (cnt_bi_s3_st4, qsum_bi_s3_st4) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_bi_s3_step4 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (273 - 244 + 1) 244 273 cnt_bi_s3_st4 qsum_bi_s3_st4 = some (cnt_bi_s3_st5, qsum_bi_s3_st5) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_bi_s3_step5 :
    shardLoopI (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
      (343 - 273 + 1) 273 343 cnt_bi_s3_st5 qsum_bi_s3_st5 = some (cnt_bi_s3, qsum_bi_s3) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
