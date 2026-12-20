import Erdos811.K5MinusP4CheckHelpers
import Erdos811.K5MinusP4Check3_0
import Erdos811.K5MinusP4Check3_1
import Erdos811.K5MinusP4Check3_2
import Erdos811.K5MinusP4Check3_3
import Erdos811.K5MinusP4Check3_4
import Erdos811.K5MinusP4Check3_5
import Erdos811.K5MinusP4Check3_6

namespace Erdos811

theorem k5p4_check_q3 :
    orbitsTree7_q3.all (checkOrbitK5P4 yRow_K5MinusP4_m7 codes_v1_m7 qint_v1_m7
      codes_mono_m7 qint_mono_m7 codes_bi_m7 qint_bi_m7 codes_rain_m7 qint_rain_m7) = true := by
  rw [checkOrbitK5P4_m7_eq]
  apply pat5Tree_all_of_drop0
  have h20 := k5p4_q3_end
  have h19 : (orbitsTree7_q3.toList.drop 304).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 304 16 orbitsTree7_q3.toList k5p4_q3_c19 h20
  have h18 : (orbitsTree7_q3.toList.drop 288).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 288 16 orbitsTree7_q3.toList k5p4_q3_c18 h19
  have h17 : (orbitsTree7_q3.toList.drop 272).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 272 16 orbitsTree7_q3.toList k5p4_q3_c17 h18
  have h16 : (orbitsTree7_q3.toList.drop 256).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 256 16 orbitsTree7_q3.toList k5p4_q3_c16 h17
  have h15 : (orbitsTree7_q3.toList.drop 240).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 240 16 orbitsTree7_q3.toList k5p4_q3_c15 h16
  have h14 : (orbitsTree7_q3.toList.drop 224).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 224 16 orbitsTree7_q3.toList k5p4_q3_c14 h15
  have h13 : (orbitsTree7_q3.toList.drop 208).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 208 16 orbitsTree7_q3.toList k5p4_q3_c13 h14
  have h12 : (orbitsTree7_q3.toList.drop 192).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 192 16 orbitsTree7_q3.toList k5p4_q3_c12 h13
  have h11 : (orbitsTree7_q3.toList.drop 176).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 176 16 orbitsTree7_q3.toList k5p4_q3_c11 h12
  have h10 : (orbitsTree7_q3.toList.drop 160).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 160 16 orbitsTree7_q3.toList k5p4_q3_c10 h11
  have h9 : (orbitsTree7_q3.toList.drop 144).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 144 16 orbitsTree7_q3.toList k5p4_q3_c9 h10
  have h8 : (orbitsTree7_q3.toList.drop 128).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 128 16 orbitsTree7_q3.toList k5p4_q3_c8 h9
  have h7 : (orbitsTree7_q3.toList.drop 112).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 112 16 orbitsTree7_q3.toList k5p4_q3_c7 h8
  have h6 : (orbitsTree7_q3.toList.drop 96).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 96 16 orbitsTree7_q3.toList k5p4_q3_c6 h7
  have h5 : (orbitsTree7_q3.toList.drop 80).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 80 16 orbitsTree7_q3.toList k5p4_q3_c5 h6
  have h4 : (orbitsTree7_q3.toList.drop 64).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 64 16 orbitsTree7_q3.toList k5p4_q3_c4 h5
  have h3 : (orbitsTree7_q3.toList.drop 48).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 48 16 orbitsTree7_q3.toList k5p4_q3_c3 h4
  have h2 : (orbitsTree7_q3.toList.drop 32).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 32 16 orbitsTree7_q3.toList k5p4_q3_c2 h3
  have h1 : (orbitsTree7_q3.toList.drop 16).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 16 16 orbitsTree7_q3.toList k5p4_q3_c1 h2
  have h0 : (orbitsTree7_q3.toList.drop 0).all checkOrbitK5P4_m7 = true :=
    list_all_drop_step 0 16 orbitsTree7_q3.toList k5p4_q3_c0 h1
  exact h0

end Erdos811
