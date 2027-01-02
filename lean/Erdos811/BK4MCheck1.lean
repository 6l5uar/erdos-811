import Erdos811.BK4MQTree
import Erdos811.Orbits6
import Erdos811.K5MinusP4CheckHelpers

namespace Erdos811.BowtieK4FreeM1600TierA
open Erdos811

private lemma orb_q1_c0 : ((orbitsTree6_q1.toList.drop 0).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c1 : ((orbitsTree6_q1.toList.drop 16).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c2 : ((orbitsTree6_q1.toList.drop 32).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c3 : ((orbitsTree6_q1.toList.drop 48).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c4 : ((orbitsTree6_q1.toList.drop 64).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c5 : ((orbitsTree6_q1.toList.drop 80).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c6 : ((orbitsTree6_q1.toList.drop 96).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c7 : ((orbitsTree6_q1.toList.drop 112).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c8 : ((orbitsTree6_q1.toList.drop 128).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c9 : ((orbitsTree6_q1.toList.drop 144).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c10 : ((orbitsTree6_q1.toList.drop 160).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c11 : ((orbitsTree6_q1.toList.drop 176).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c12 : ((orbitsTree6_q1.toList.drop 192).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c13 : ((orbitsTree6_q1.toList.drop 208).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c14 : ((orbitsTree6_q1.toList.drop 224).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c15 : ((orbitsTree6_q1.toList.drop 240).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c16 : ((orbitsTree6_q1.toList.drop 256).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c17 : ((orbitsTree6_q1.toList.drop 272).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c18 : ((orbitsTree6_q1.toList.drop 288).take 16).all checkOrbitTree = true := by decide +kernel
private lemma orb_q1_c19 : ((orbitsTree6_q1.toList.drop 304).take 16).all checkOrbitTree = true := by decide +kernel

lemma orb_q1 : orbitsTree6_q1.all checkOrbitArr = true := by
  rw [show checkOrbitArr = checkOrbitTree from funext checkOrbitArr_eq_tree]
  apply pat5Tree_all_of_drop0
  have h20 : (orbitsTree6_q1.toList.drop 320).all checkOrbitTree = true :=
    list_all_drop_end 320 orbitsTree6_q1.toList (by decide +kernel)
  have h19 : (orbitsTree6_q1.toList.drop 304).all checkOrbitTree = true := list_all_drop_step 304 16 orbitsTree6_q1.toList orb_q1_c19 h20
  have h18 : (orbitsTree6_q1.toList.drop 288).all checkOrbitTree = true := list_all_drop_step 288 16 orbitsTree6_q1.toList orb_q1_c18 h19
  have h17 : (orbitsTree6_q1.toList.drop 272).all checkOrbitTree = true := list_all_drop_step 272 16 orbitsTree6_q1.toList orb_q1_c17 h18
  have h16 : (orbitsTree6_q1.toList.drop 256).all checkOrbitTree = true := list_all_drop_step 256 16 orbitsTree6_q1.toList orb_q1_c16 h17
  have h15 : (orbitsTree6_q1.toList.drop 240).all checkOrbitTree = true := list_all_drop_step 240 16 orbitsTree6_q1.toList orb_q1_c15 h16
  have h14 : (orbitsTree6_q1.toList.drop 224).all checkOrbitTree = true := list_all_drop_step 224 16 orbitsTree6_q1.toList orb_q1_c14 h15
  have h13 : (orbitsTree6_q1.toList.drop 208).all checkOrbitTree = true := list_all_drop_step 208 16 orbitsTree6_q1.toList orb_q1_c13 h14
  have h12 : (orbitsTree6_q1.toList.drop 192).all checkOrbitTree = true := list_all_drop_step 192 16 orbitsTree6_q1.toList orb_q1_c12 h13
  have h11 : (orbitsTree6_q1.toList.drop 176).all checkOrbitTree = true := list_all_drop_step 176 16 orbitsTree6_q1.toList orb_q1_c11 h12
  have h10 : (orbitsTree6_q1.toList.drop 160).all checkOrbitTree = true := list_all_drop_step 160 16 orbitsTree6_q1.toList orb_q1_c10 h11
  have h9 : (orbitsTree6_q1.toList.drop 144).all checkOrbitTree = true := list_all_drop_step 144 16 orbitsTree6_q1.toList orb_q1_c9 h10
  have h8 : (orbitsTree6_q1.toList.drop 128).all checkOrbitTree = true := list_all_drop_step 128 16 orbitsTree6_q1.toList orb_q1_c8 h9
  have h7 : (orbitsTree6_q1.toList.drop 112).all checkOrbitTree = true := list_all_drop_step 112 16 orbitsTree6_q1.toList orb_q1_c7 h8
  have h6 : (orbitsTree6_q1.toList.drop 96).all checkOrbitTree = true := list_all_drop_step 96 16 orbitsTree6_q1.toList orb_q1_c6 h7
  have h5 : (orbitsTree6_q1.toList.drop 80).all checkOrbitTree = true := list_all_drop_step 80 16 orbitsTree6_q1.toList orb_q1_c5 h6
  have h4 : (orbitsTree6_q1.toList.drop 64).all checkOrbitTree = true := list_all_drop_step 64 16 orbitsTree6_q1.toList orb_q1_c4 h5
  have h3 : (orbitsTree6_q1.toList.drop 48).all checkOrbitTree = true := list_all_drop_step 48 16 orbitsTree6_q1.toList orb_q1_c3 h4
  have h2 : (orbitsTree6_q1.toList.drop 32).all checkOrbitTree = true := list_all_drop_step 32 16 orbitsTree6_q1.toList orb_q1_c2 h3
  have h1 : (orbitsTree6_q1.toList.drop 16).all checkOrbitTree = true := list_all_drop_step 16 16 orbitsTree6_q1.toList orb_q1_c1 h2
  have h0 : (orbitsTree6_q1.toList.drop 0).all checkOrbitTree = true := list_all_drop_step 0 16 orbitsTree6_q1.toList orb_q1_c0 h1
  exact h0

end Erdos811.BowtieK4FreeM1600TierA
