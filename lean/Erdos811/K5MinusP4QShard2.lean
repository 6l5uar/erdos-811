import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard2Data
import Erdos811.K5MinusP4QShard2_0
import Erdos811.K5MinusP4QShard2_1
import Erdos811.K5MinusP4QShard2_2

namespace Erdos811

theorem shard_bi_s0_ok :
    checkShardAcc (fun x y => canonV3Code 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7 0 47 cnt_bi_s0 qsum_bi_s0 = true := by
  have hfn : (fun (x y : V3Flag 7) => canonV3Code 1 (x, y)) = (fun x y => canonV3Flat 1 (x, y)) := funext fun x => funext fun y => (canonV3Flat_eq 1 (x, y)).symm
  rw [hfn]
  apply checkShardAcc_of_shardLoopI
  have h0 := shard_bi_s0_step0
  have h1 := shardLoopI_split (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
    0 7 14 (by decide) (by decide) _ _ _ _ _ _ h0 shard_bi_s0_step1
  have h2 := shardLoopI_split (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
    0 14 21 (by decide) (by decide) _ _ _ _ _ _ h1 shard_bi_s0_step2
  have h3 := shardLoopI_split (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
    0 21 28 (by decide) (by decide) _ _ _ _ _ _ h2 shard_bi_s0_step3
  have h4 := shardLoopI_split (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
    0 28 36 (by decide) (by decide) _ _ _ _ _ _ h3 shard_bi_s0_step4
  have h5 := shardLoopI_split (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
    0 36 44 (by decide) (by decide) _ _ _ _ _ _ h4 shard_bi_s0_step5
  have h6 := shardLoopI_split (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
    0 44 47 (by decide) (by decide) _ _ _ _ _ _ h5 shard_bi_s0_step6
  have hsz_c : codes_bi_m7.size = 931 := by decide +kernel
  rw [hsz_c]
  exact h6

end Erdos811
