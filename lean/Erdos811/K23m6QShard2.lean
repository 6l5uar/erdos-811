import Erdos811.K23m6CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K23m6QShard2Data
import Erdos811.K23m6QShard2_0
import Erdos811.K23m6QShard2_1

namespace Erdos811

theorem shard_bi_m6_s0_ok :
    checkShardAcc (fun (x y : V3Flag 6) => canonV3Code 1 (x, y)) (v3FlagsArr 6) ws_bi_m6 vs_bi_m6 codes_bi_m6 0 64 cnt_bi_m6_s0 qsum_bi_m6_s0 = true := by
  have hfn : (fun (x y : V3Flag 6) => canonV3Code 1 (x, y)) = (fun (x y : V3Flag 6) => canonV3Flat 1 (x, y)) := funext fun x => funext fun y => (canonV3Flat_eq 1 (x, y)).symm
  rw [hfn]
  apply checkShardAcc_of_shardLoopI
  have h0 := shard_bi_m6_s0_step0
  have h1 := shardLoopI_split (fun (x y : V3Flag 6) => canonV3Flat 1 (x, y)) (v3FlagsArr 6) ws_bi_m6 vs_bi_m6 codes_bi_m6
    0 11 23 (by decide) (by decide) _ _ _ _ _ _ h0 shard_bi_m6_s0_step1
  have h2 := shardLoopI_split (fun (x y : V3Flag 6) => canonV3Flat 1 (x, y)) (v3FlagsArr 6) ws_bi_m6 vs_bi_m6 codes_bi_m6
    0 23 36 (by decide) (by decide) _ _ _ _ _ _ h1 shard_bi_m6_s0_step2
  have h3 := shardLoopI_split (fun (x y : V3Flag 6) => canonV3Flat 1 (x, y)) (v3FlagsArr 6) ws_bi_m6 vs_bi_m6 codes_bi_m6
    0 36 50 (by decide) (by decide) _ _ _ _ _ _ h2 shard_bi_m6_s0_step3
  have h4 := shardLoopI_split (fun (x y : V3Flag 6) => canonV3Flat 1 (x, y)) (v3FlagsArr 6) ws_bi_m6 vs_bi_m6 codes_bi_m6
    0 50 64 (by decide) (by decide) _ _ _ _ _ _ h3 shard_bi_m6_s0_step4
  have hsz_c : codes_bi_m6.size = 921 := by decide +kernel
  rw [hsz_c]; exact h4

end Erdos811
