import Erdos811.K23m6CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K23m6QShard5Data
import Erdos811.K23m6QShard5_0

namespace Erdos811

theorem shard_rain_m6_s1_ok :
    checkShardAcc (fun (x y : V3Flag 6) => canonV3Code 2 (x, y)) (v3FlagsArr 6) ws_rain_m6 vs_rain_m6 codes_rain_m6 28 64 cnt_rain_m6_s1 qsum_rain_m6_s1 = true := by
  have hfn : (fun (x y : V3Flag 6) => canonV3Code 2 (x, y)) = (fun (x y : V3Flag 6) => canonV3Flat 2 (x, y)) := funext fun x => funext fun y => (canonV3Flat_eq 2 (x, y)).symm
  rw [hfn]
  apply checkShardAcc_of_shardLoopI
  have h0 := shard_rain_m6_s1_step0
  have h1 := shardLoopI_split (fun (x y : V3Flag 6) => canonV3Flat 2 (x, y)) (v3FlagsArr 6) ws_rain_m6 vs_rain_m6 codes_rain_m6
    28 41 55 (by decide) (by decide) _ _ _ _ _ _ h0 shard_rain_m6_s1_step1
  have h2 := shardLoopI_split (fun (x y : V3Flag 6) => canonV3Flat 2 (x, y)) (v3FlagsArr 6) ws_rain_m6 vs_rain_m6 codes_rain_m6
    28 55 64 (by decide) (by decide) _ _ _ _ _ _ h1 shard_rain_m6_s1_step2
  have hsz_c : codes_rain_m6.size = 938 := by decide +kernel
  rw [hsz_c]; exact h2

end Erdos811
