import Erdos811.K23m6CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K23m6QShard1Data
import Erdos811.K23m6QShard1_0
import Erdos811.K23m6QShard1_1
import Erdos811.K23m6QShard1_2

namespace Erdos811

theorem shard_mono_m6_s0_ok :
    checkShardAcc (fun (x y : V3Flag 6) => canonV3Code 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6 0 216 cnt_mono_m6_s0 qsum_mono_m6_s0 = true := by
  have hfn : (fun (x y : V3Flag 6) => canonV3Code 0 (x, y)) = (fun (x y : V3Flag 6) => canonV3Flat 0 (x, y)) := funext fun x => funext fun y => (canonV3Flat_eq 0 (x, y)).symm
  rw [hfn]
  apply checkShardAcc_of_shardLoopI
  have h0 := shard_mono_m6_s0_step0
  have h1 := shardLoopI_split (fun (x y : V3Flag 6) => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
    0 11 23 (by decide) (by decide) _ _ _ _ _ _ h0 shard_mono_m6_s0_step1
  have h2 := shardLoopI_split (fun (x y : V3Flag 6) => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
    0 23 36 (by decide) (by decide) _ _ _ _ _ _ h1 shard_mono_m6_s0_step2
  have h3 := shardLoopI_split (fun (x y : V3Flag 6) => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
    0 36 50 (by decide) (by decide) _ _ _ _ _ _ h2 shard_mono_m6_s0_step3
  have h4 := shardLoopI_split (fun (x y : V3Flag 6) => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
    0 50 65 (by decide) (by decide) _ _ _ _ _ _ h3 shard_mono_m6_s0_step4
  have h5 := shardLoopI_split (fun (x y : V3Flag 6) => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
    0 65 82 (by decide) (by decide) _ _ _ _ _ _ h4 shard_mono_m6_s0_step5
  have h6 := shardLoopI_split (fun (x y : V3Flag 6) => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
    0 82 102 (by decide) (by decide) _ _ _ _ _ _ h5 shard_mono_m6_s0_step6
  have h7 := shardLoopI_split (fun (x y : V3Flag 6) => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
    0 102 126 (by decide) (by decide) _ _ _ _ _ _ h6 shard_mono_m6_s0_step7
  have h8 := shardLoopI_split (fun (x y : V3Flag 6) => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
    0 126 160 (by decide) (by decide) _ _ _ _ _ _ h7 shard_mono_m6_s0_step8
  have h9 := shardLoopI_split (fun (x y : V3Flag 6) => canonV3Flat 0 (x, y)) (v3FlagsArr 6) ws_mono_m6 vs_mono_m6 codes_mono_m6
    0 160 216 (by decide) (by decide) _ _ _ _ _ _ h8 shard_mono_m6_s0_step9
  have hsz_c : codes_mono_m6.size = 119 := by decide +kernel
  rw [hsz_c]; exact h9

end Erdos811
