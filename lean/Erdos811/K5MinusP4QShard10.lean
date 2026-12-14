import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard10Data
import Erdos811.K5MinusP4QShard10_0
import Erdos811.K5MinusP4QShard10_1

namespace Erdos811

theorem shard_rain_s4_ok :
    checkShardAcc (fun x y => canonV3Code 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7 101 134 cnt_rain_s4 qsum_rain_s4 = true := by
  have hfn : (fun (x y : V3Flag 7) => canonV3Code 2 (x, y)) = (fun x y => canonV3Flat 2 (x, y)) := funext fun x => funext fun y => (canonV3Flat_eq 2 (x, y)).symm
  rw [hfn]
  apply checkShardAcc_of_shardLoopI
  have h0 := shard_rain_s4_step0
  have h1 := shardLoopI_split (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
    101 111 122 (by decide) (by decide) _ _ _ _ _ _ h0 shard_rain_s4_step1
  have h2 := shardLoopI_split (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
    101 122 133 (by decide) (by decide) _ _ _ _ _ _ h1 shard_rain_s4_step2
  have h3 := shardLoopI_split (fun x y => canonV3Flat 2 (x, y)) (v3FlagsArr 7) ws_rain_m7 vs_rain_m7 codes_rain_m7
    101 133 134 (by decide) (by decide) _ _ _ _ _ _ h2 shard_rain_s4_step3
  have hsz_c : codes_rain_m7.size = 981 := by decide +kernel
  rw [hsz_c]
  exact h3

end Erdos811
