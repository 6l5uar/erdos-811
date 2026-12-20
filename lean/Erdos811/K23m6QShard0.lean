import Erdos811.K23m6CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K23m6QShard0Data
import Erdos811.K23m6QShard0_0

namespace Erdos811

theorem shard_v1_m6_s0_ok :
    checkShardAcc (fun (x y : V1Flag 6) => canonV1Code (x, y)) (v1FlagsArr 6) ws_v1_m6 vs_v1_m6 codes_v1_m6 0 126 cnt_v1_m6_s0 qsum_v1_m6_s0 = true := by
  have hfn : (fun (x y : V1Flag 6) => canonV1Code (x, y)) = (fun (x y : V1Flag 6) => canonV1Flat (x, y)) := funext fun x => funext fun y => (canonV1Flat_eq (x, y)).symm
  rw [hfn]
  apply checkShardAcc_of_shardLoopI
  have h0 := shard_v1_m6_s0_step0
  have h1 := shardLoopI_split (fun (x y : V1Flag 6) => canonV1Flat (x, y)) (v1FlagsArr 6) ws_v1_m6 vs_v1_m6 codes_v1_m6
    0 21 48 (by decide) (by decide) _ _ _ _ _ _ h0 shard_v1_m6_s0_step1
  have h2 := shardLoopI_split (fun (x y : V1Flag 6) => canonV1Flat (x, y)) (v1FlagsArr 6) ws_v1_m6 vs_v1_m6 codes_v1_m6
    0 48 92 (by decide) (by decide) _ _ _ _ _ _ h1 shard_v1_m6_s0_step2
  have h3 := shardLoopI_split (fun (x y : V1Flag 6) => canonV1Flat (x, y)) (v1FlagsArr 6) ws_v1_m6 vs_v1_m6 codes_v1_m6
    0 92 126 (by decide) (by decide) _ _ _ _ _ _ h2 shard_v1_m6_s0_step3
  have hsz_c : codes_v1_m6.size = 56 := by decide +kernel
  rw [hsz_c]; exact h3

end Erdos811
