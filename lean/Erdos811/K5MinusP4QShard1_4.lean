import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard1Data

namespace Erdos811

theorem shard_mono_s0_step16 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (149 - 137 + 1) 137 149 cnt_mono_s0_st16 qsum_mono_s0_st16 = some (cnt_mono_s0_st17, qsum_mono_s0_st17) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_s0_step17 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (162 - 149 + 1) 149 162 cnt_mono_s0_st17 qsum_mono_s0_st17 = some (cnt_mono_s0_st18, qsum_mono_s0_st18) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_s0_step18 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (176 - 162 + 1) 162 176 cnt_mono_s0_st18 qsum_mono_s0_st18 = some (cnt_mono_s0_st19, qsum_mono_s0_st19) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

theorem shard_mono_s0_step19 :
    shardLoopI (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
      (191 - 176 + 1) 176 191 cnt_mono_s0_st19 qsum_mono_s0_st19 = some (cnt_mono_s0_st20, qsum_mono_s0_st20) :=
  checkShardStep_of_fast _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

end Erdos811
