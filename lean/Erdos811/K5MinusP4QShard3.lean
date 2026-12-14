import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard3Data
import Erdos811.K5MinusP4QShard3_0
import Erdos811.K5MinusP4QShard3_1
import Erdos811.K5MinusP4QShard3_2

namespace Erdos811

theorem shard_bi_s1_ok :
    checkShardAcc (fun x y => canonV3Code 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7 47 101 cnt_bi_s1 qsum_bi_s1 = true := by
  have hfn : (fun (x y : V3Flag 7) => canonV3Code 1 (x, y)) = (fun x y => canonV3Flat 1 (x, y)) := funext fun x => funext fun y => (canonV3Flat_eq 1 (x, y)).symm
  rw [hfn]
  apply checkShardAcc_of_shardLoopI
  have h0 := shard_bi_s1_step0
  have h1 := shardLoopI_split (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
    47 55 63 (by decide) (by decide) _ _ _ _ _ _ h0 shard_bi_s1_step1
  have h2 := shardLoopI_split (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
    47 63 72 (by decide) (by decide) _ _ _ _ _ _ h1 shard_bi_s1_step2
  have h3 := shardLoopI_split (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
    47 72 81 (by decide) (by decide) _ _ _ _ _ _ h2 shard_bi_s1_step3
  have h4 := shardLoopI_split (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
    47 81 90 (by decide) (by decide) _ _ _ _ _ _ h3 shard_bi_s1_step4
  have h5 := shardLoopI_split (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
    47 90 100 (by decide) (by decide) _ _ _ _ _ _ h4 shard_bi_s1_step5
  have h6 := shardLoopI_split (fun x y => canonV3Flat 1 (x, y)) (v3FlagsArr 7) ws_bi_m7 vs_bi_m7 codes_bi_m7
    47 100 101 (by decide) (by decide) _ _ _ _ _ _ h5 shard_bi_s1_step6
  have hsz_c : codes_bi_m7.size = 931 := by decide +kernel
  rw [hsz_c]
  exact h6

end Erdos811
