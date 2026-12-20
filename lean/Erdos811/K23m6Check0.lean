import Erdos811.K23m6CheckHelpers
import Erdos811.K23m6Check0_0
import Erdos811.K23m6Check0_1
import Erdos811.K23m6Check0_2
import Erdos811.K23m6Check0_3
import Erdos811.K23m6Check0_4
import Erdos811.K23m6Check0_5
import Erdos811.K23m6Check0_6

namespace Erdos811

theorem k23m6_check_q0 :
    orbitsTree6_q0.all (checkOrbitK23 yRow_K23_m6 codes_v1_m6 qint_v1_m6
      codes_mono_m6 qint_mono_m6 codes_bi_m6 qint_bi_m6 codes_rain_m6 qint_rain_m6) = true := by
  rw [checkOrbitK23_m6_eq]
  apply pat5Tree_all_of_drop0
  have h19 := k23m6_q0_end
  have h18 : (orbitsTree6_q0.toList.drop 288).all checkOrbitK23_m6 = true :=
    list_all_drop_step 288 16 orbitsTree6_q0.toList k23m6_q0_c18 h19
  have h17 : (orbitsTree6_q0.toList.drop 272).all checkOrbitK23_m6 = true :=
    list_all_drop_step 272 16 orbitsTree6_q0.toList k23m6_q0_c17 h18
  have h16 : (orbitsTree6_q0.toList.drop 256).all checkOrbitK23_m6 = true :=
    list_all_drop_step 256 16 orbitsTree6_q0.toList k23m6_q0_c16 h17
  have h15 : (orbitsTree6_q0.toList.drop 240).all checkOrbitK23_m6 = true :=
    list_all_drop_step 240 16 orbitsTree6_q0.toList k23m6_q0_c15 h16
  have h14 : (orbitsTree6_q0.toList.drop 224).all checkOrbitK23_m6 = true :=
    list_all_drop_step 224 16 orbitsTree6_q0.toList k23m6_q0_c14 h15
  have h13 : (orbitsTree6_q0.toList.drop 208).all checkOrbitK23_m6 = true :=
    list_all_drop_step 208 16 orbitsTree6_q0.toList k23m6_q0_c13 h14
  have h12 : (orbitsTree6_q0.toList.drop 192).all checkOrbitK23_m6 = true :=
    list_all_drop_step 192 16 orbitsTree6_q0.toList k23m6_q0_c12 h13
  have h11 : (orbitsTree6_q0.toList.drop 176).all checkOrbitK23_m6 = true :=
    list_all_drop_step 176 16 orbitsTree6_q0.toList k23m6_q0_c11 h12
  have h10 : (orbitsTree6_q0.toList.drop 160).all checkOrbitK23_m6 = true :=
    list_all_drop_step 160 16 orbitsTree6_q0.toList k23m6_q0_c10 h11
  have h9 : (orbitsTree6_q0.toList.drop 144).all checkOrbitK23_m6 = true :=
    list_all_drop_step 144 16 orbitsTree6_q0.toList k23m6_q0_c9 h10
  have h8 : (orbitsTree6_q0.toList.drop 128).all checkOrbitK23_m6 = true :=
    list_all_drop_step 128 16 orbitsTree6_q0.toList k23m6_q0_c8 h9
  have h7 : (orbitsTree6_q0.toList.drop 112).all checkOrbitK23_m6 = true :=
    list_all_drop_step 112 16 orbitsTree6_q0.toList k23m6_q0_c7 h8
  have h6 : (orbitsTree6_q0.toList.drop 96).all checkOrbitK23_m6 = true :=
    list_all_drop_step 96 16 orbitsTree6_q0.toList k23m6_q0_c6 h7
  have h5 : (orbitsTree6_q0.toList.drop 80).all checkOrbitK23_m6 = true :=
    list_all_drop_step 80 16 orbitsTree6_q0.toList k23m6_q0_c5 h6
  have h4 : (orbitsTree6_q0.toList.drop 64).all checkOrbitK23_m6 = true :=
    list_all_drop_step 64 16 orbitsTree6_q0.toList k23m6_q0_c4 h5
  have h3 : (orbitsTree6_q0.toList.drop 48).all checkOrbitK23_m6 = true :=
    list_all_drop_step 48 16 orbitsTree6_q0.toList k23m6_q0_c3 h4
  have h2 : (orbitsTree6_q0.toList.drop 32).all checkOrbitK23_m6 = true :=
    list_all_drop_step 32 16 orbitsTree6_q0.toList k23m6_q0_c2 h3
  have h1 : (orbitsTree6_q0.toList.drop 16).all checkOrbitK23_m6 = true :=
    list_all_drop_step 16 16 orbitsTree6_q0.toList k23m6_q0_c1 h2
  have h0 : (orbitsTree6_q0.toList.drop 0).all checkOrbitK23_m6 = true :=
    list_all_drop_step 0 16 orbitsTree6_q0.toList k23m6_q0_c0 h1
  exact h0

theorem k23m6_check_r :
    checkOrbitK23 yRow_K23_m6 codes_v1_m6 qint_v1_m6
      codes_mono_m6 qint_mono_m6 codes_bi_m6 qint_bi_m6 codes_rain_m6 qint_rain_m6
      orbitsTree6_r = true := by
  rw [checkOrbitK23_m6_eq_tree]
  decide +kernel

theorem k23m6_check_rL :
    checkOrbitK23 yRow_K23_m6 codes_v1_m6 qint_v1_m6
      codes_mono_m6 qint_mono_m6 codes_bi_m6 qint_bi_m6 codes_rain_m6 qint_rain_m6
      orbitsTree6_rL = true := by
  rw [checkOrbitK23_m6_eq_tree]
  decide +kernel

theorem k23m6_check_rR :
    checkOrbitK23 yRow_K23_m6 codes_v1_m6 qint_v1_m6
      codes_mono_m6 qint_mono_m6 codes_bi_m6 qint_bi_m6 codes_rain_m6 qint_rain_m6
      orbitsTree6_rR = true := by
  rw [checkOrbitK23_m6_eq_tree]
  decide +kernel

end Erdos811
