import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard11Data
import Erdos811.K5MinusP4QShard11_0

namespace Erdos811

theorem shard_rain_s5_ok :
    checkShardAcc (fun x y => canonV3Code 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7 134 172 cnt_rain_s5 qsum_rain_s5 = true := by
  have hfn : (fun (x y : V3Flag 7) => canonV3Code 2 (x, y)) = (fun x y => canonV3Flat 2 (x, y)) := funext fun x => funext fun y => (canonV3Flat_eq 2 (x, y)).symm
  rw [hfn]
  apply checkShardAcc_of_shardLoopI
  have h0 := shard_rain_s5_step0
  have h1 := shardLoopI_split (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
    134 146 159 (by decide) (by decide) _ _ _ _ _ _ h0 shard_rain_s5_step1
  have h2 := shardLoopI_split (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
    134 159 172 (by decide) (by decide) _ _ _ _ _ _ h1 shard_rain_s5_step2
  have hsz_c : codes_rain_m7.size = 981 := by decide +kernel
  rw [hsz_c]
  exact h2

end Erdos811
