import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard0Data
import Erdos811.K5MinusP4QShard0_0
import Erdos811.K5MinusP4QShard0_1

namespace Erdos811

theorem shard_v1_s0_ok :
    checkShardAcc (fun x y => canonV1Code (x, y)) (v1FlagsArr 7) ws_v1_m7 vs_v1_m7 codes_v1_m7 0 196 cnt_v1_s0 qsum_v1_s0 = true := by
  have hfn : (fun (x y : V1Flag 7) => canonV1Code (x, y)) = (fun x y => canonV1Flat (x, y)) := funext fun x => funext fun y => (canonV1Flat_eq (x, y)).symm
  rw [hfn]
  apply checkShardAcc_of_shardLoopI
  have h0 := shard_v1_s0_step0
  have h1 := shardLoopI_split (fun x y => canonV1Flat (x, y)) (v1FlagsArr 7) ws_v1_m7 vs_v1_m7 codes_v1_m7
    0 13 27 (by decide) (by decide) _ _ _ _ _ _ h0 shard_v1_s0_step1
  have h2 := shardLoopI_split (fun x y => canonV1Flat (x, y)) (v1FlagsArr 7) ws_v1_m7 vs_v1_m7 codes_v1_m7
    0 27 42 (by decide) (by decide) _ _ _ _ _ _ h1 shard_v1_s0_step2
  have h3 := shardLoopI_split (fun x y => canonV1Flat (x, y)) (v1FlagsArr 7) ws_v1_m7 vs_v1_m7 codes_v1_m7
    0 42 59 (by decide) (by decide) _ _ _ _ _ _ h2 shard_v1_s0_step3
  have h4 := shardLoopI_split (fun x y => canonV1Flat (x, y)) (v1FlagsArr 7) ws_v1_m7 vs_v1_m7 codes_v1_m7
    0 59 78 (by decide) (by decide) _ _ _ _ _ _ h3 shard_v1_s0_step4
  have h5 := shardLoopI_split (fun x y => canonV1Flat (x, y)) (v1FlagsArr 7) ws_v1_m7 vs_v1_m7 codes_v1_m7
    0 78 101 (by decide) (by decide) _ _ _ _ _ _ h4 shard_v1_s0_step5
  have h6 := shardLoopI_split (fun x y => canonV1Flat (x, y)) (v1FlagsArr 7) ws_v1_m7 vs_v1_m7 codes_v1_m7
    0 101 132 (by decide) (by decide) _ _ _ _ _ _ h5 shard_v1_s0_step6
  have h7 := shardLoopI_split (fun x y => canonV1Flat (x, y)) (v1FlagsArr 7) ws_v1_m7 vs_v1_m7 codes_v1_m7
    0 132 196 (by decide) (by decide) _ _ _ _ _ _ h6 shard_v1_s0_step7
  simpa [codes_v1_m7] using h7

end Erdos811
