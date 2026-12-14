import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard5Data
import Erdos811.K5MinusP4QShard5_0
import Erdos811.K5MinusP4QShard5_1

namespace Erdos811

theorem shard_bi_s3_ok :
    checkShardAcc (fun x y => canonV3Code 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7 172 343 cnt_bi_s3 qsum_bi_s3 = true := by
  have hfn : (fun (x y : V3Flag 7) => canonV3Code 1 (x, y)) = (fun x y => canonV3Flat 1 (x, y)) := funext fun x => funext fun y => (canonV3Flat_eq 1 (x, y)).symm
  rw [hfn]
  apply checkShardAcc_of_shardLoopI
  have h0 := shard_bi_s3_step0
  have h1 := shardLoopI_split (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
    172 187 203 (by decide) (by decide) _ _ _ _ _ _ h0 shard_bi_s3_step1
  have h2 := shardLoopI_split (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
    172 203 222 (by decide) (by decide) _ _ _ _ _ _ h1 shard_bi_s3_step2
  have h3 := shardLoopI_split (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
    172 222 244 (by decide) (by decide) _ _ _ _ _ _ h2 shard_bi_s3_step3
  have h4 := shardLoopI_split (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
    172 244 273 (by decide) (by decide) _ _ _ _ _ _ h3 shard_bi_s3_step4
  have h5 := shardLoopI_split (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
    172 273 343 (by decide) (by decide) _ _ _ _ _ _ h4 shard_bi_s3_step5
  have hsz_c : codes_bi_m7.size = 931 := by decide +kernel
  rw [hsz_c]
  exact h5

end Erdos811
