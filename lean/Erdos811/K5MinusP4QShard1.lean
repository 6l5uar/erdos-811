import Erdos811.K5MinusP4CertMatData
import Erdos811.K5MinusP4FastShard
import Erdos811.K5MinusP4FlatCanon
import Erdos811.K5MinusP4QShard1Data
import Erdos811.K5MinusP4QShard1_0
import Erdos811.K5MinusP4QShard1_1
import Erdos811.K5MinusP4QShard1_2
import Erdos811.K5MinusP4QShard1_3
import Erdos811.K5MinusP4QShard1_4
import Erdos811.K5MinusP4QShard1_5
import Erdos811.K5MinusP4QShard1_6

namespace Erdos811

theorem shard_mono_s0_ok :
    checkShardAcc (fun x y => canonV3Code 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7 0 343 cnt_mono_s0 qsum_mono_s0 = true := by
  have hfn : (fun (x y : V3Flag 7) => canonV3Code 0 (x, y)) = (fun x y => canonV3Flat 0 (x, y)) := funext fun x => funext fun y => (canonV3Flat_eq 0 (x, y)).symm
  rw [hfn]
  apply checkShardAcc_of_shardLoopI
  have h0 := shard_mono_s0_step0
  have h1 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 7 14 (by decide) (by decide) _ _ _ _ _ _ h0 shard_mono_s0_step1
  have h2 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 14 21 (by decide) (by decide) _ _ _ _ _ _ h1 shard_mono_s0_step2
  have h3 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 21 28 (by decide) (by decide) _ _ _ _ _ _ h2 shard_mono_s0_step3
  have h4 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 28 36 (by decide) (by decide) _ _ _ _ _ _ h3 shard_mono_s0_step4
  have h5 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 36 44 (by decide) (by decide) _ _ _ _ _ _ h4 shard_mono_s0_step5
  have h6 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 44 52 (by decide) (by decide) _ _ _ _ _ _ h5 shard_mono_s0_step6
  have h7 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 52 60 (by decide) (by decide) _ _ _ _ _ _ h6 shard_mono_s0_step7
  have h8 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 60 68 (by decide) (by decide) _ _ _ _ _ _ h7 shard_mono_s0_step8
  have h9 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 68 77 (by decide) (by decide) _ _ _ _ _ _ h8 shard_mono_s0_step9
  have h10 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 77 86 (by decide) (by decide) _ _ _ _ _ _ h9 shard_mono_s0_step10
  have h11 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 86 95 (by decide) (by decide) _ _ _ _ _ _ h10 shard_mono_s0_step11
  have h12 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 95 105 (by decide) (by decide) _ _ _ _ _ _ h11 shard_mono_s0_step12
  have h13 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 105 115 (by decide) (by decide) _ _ _ _ _ _ h12 shard_mono_s0_step13
  have h14 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 115 126 (by decide) (by decide) _ _ _ _ _ _ h13 shard_mono_s0_step14
  have h15 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 126 137 (by decide) (by decide) _ _ _ _ _ _ h14 shard_mono_s0_step15
  have h16 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 137 149 (by decide) (by decide) _ _ _ _ _ _ h15 shard_mono_s0_step16
  have h17 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 149 162 (by decide) (by decide) _ _ _ _ _ _ h16 shard_mono_s0_step17
  have h18 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 162 176 (by decide) (by decide) _ _ _ _ _ _ h17 shard_mono_s0_step18
  have h19 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 176 191 (by decide) (by decide) _ _ _ _ _ _ h18 shard_mono_s0_step19
  have h20 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 191 208 (by decide) (by decide) _ _ _ _ _ _ h19 shard_mono_s0_step20
  have h21 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 208 227 (by decide) (by decide) _ _ _ _ _ _ h20 shard_mono_s0_step21
  have h22 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 227 250 (by decide) (by decide) _ _ _ _ _ _ h21 shard_mono_s0_step22
  have h23 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 250 282 (by decide) (by decide) _ _ _ _ _ _ h22 shard_mono_s0_step23
  have h24 := shardLoopI_split (fun x y => canonV3Flat 0 (x, y)) (v3FlagsArr 7) ws_mono_m7 vs_mono_m7 codes_mono_m7
    0 282 343 (by decide) (by decide) _ _ _ _ _ _ h23 shard_mono_s0_step24
  simpa [codes_mono_m7] using h24

end Erdos811
