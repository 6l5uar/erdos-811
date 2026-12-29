import Erdos811.BookB3m8CheckHelpers
import Erdos811.BookB3m8Check0_0
import Erdos811.BookB3m8Check0_1
import Erdos811.BookB3m8Check0_2
import Erdos811.BookB3m8Check0_3
import Erdos811.BookB3m8Check0_4
import Erdos811.BookB3m8Check0_5
import Erdos811.BookB3m8Check0_6

namespace Erdos811.BookB3Ge8
open Erdos811

theorem b3m8_check_q0 :
    orbitsTree7_q0.all (checkOrbitB3m8 yRow_b3_m8 lamArr_b3_m8 M_tb_b3_m8 406319
      codes_mono_m8 qint_mono_m8 codes_bi_m8 qint_bi_m8 codes_rain_m8 qint_rain_m8) = true := by
  rw [checkOrbitB3m8_m8_eq]
  apply pat5Tree_all_of_drop0
  have h20 := b3m8_q0_end
  have h19 : (orbitsTree7_q0.toList.drop 304).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 304 16 orbitsTree7_q0.toList b3m8_q0_c19 h20
  have h18 : (orbitsTree7_q0.toList.drop 288).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 288 16 orbitsTree7_q0.toList b3m8_q0_c18 h19
  have h17 : (orbitsTree7_q0.toList.drop 272).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 272 16 orbitsTree7_q0.toList b3m8_q0_c17 h18
  have h16 : (orbitsTree7_q0.toList.drop 256).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 256 16 orbitsTree7_q0.toList b3m8_q0_c16 h17
  have h15 : (orbitsTree7_q0.toList.drop 240).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 240 16 orbitsTree7_q0.toList b3m8_q0_c15 h16
  have h14 : (orbitsTree7_q0.toList.drop 224).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 224 16 orbitsTree7_q0.toList b3m8_q0_c14 h15
  have h13 : (orbitsTree7_q0.toList.drop 208).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 208 16 orbitsTree7_q0.toList b3m8_q0_c13 h14
  have h12 : (orbitsTree7_q0.toList.drop 192).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 192 16 orbitsTree7_q0.toList b3m8_q0_c12 h13
  have h11 : (orbitsTree7_q0.toList.drop 176).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 176 16 orbitsTree7_q0.toList b3m8_q0_c11 h12
  have h10 : (orbitsTree7_q0.toList.drop 160).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 160 16 orbitsTree7_q0.toList b3m8_q0_c10 h11
  have h9 : (orbitsTree7_q0.toList.drop 144).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 144 16 orbitsTree7_q0.toList b3m8_q0_c9 h10
  have h8 : (orbitsTree7_q0.toList.drop 128).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 128 16 orbitsTree7_q0.toList b3m8_q0_c8 h9
  have h7 : (orbitsTree7_q0.toList.drop 112).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 112 16 orbitsTree7_q0.toList b3m8_q0_c7 h8
  have h6 : (orbitsTree7_q0.toList.drop 96).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 96 16 orbitsTree7_q0.toList b3m8_q0_c6 h7
  have h5 : (orbitsTree7_q0.toList.drop 80).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 80 16 orbitsTree7_q0.toList b3m8_q0_c5 h6
  have h4 : (orbitsTree7_q0.toList.drop 64).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 64 16 orbitsTree7_q0.toList b3m8_q0_c4 h5
  have h3 : (orbitsTree7_q0.toList.drop 48).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 48 16 orbitsTree7_q0.toList b3m8_q0_c3 h4
  have h2 : (orbitsTree7_q0.toList.drop 32).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 32 16 orbitsTree7_q0.toList b3m8_q0_c2 h3
  have h1 : (orbitsTree7_q0.toList.drop 16).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 16 16 orbitsTree7_q0.toList b3m8_q0_c1 h2
  have h0 : (orbitsTree7_q0.toList.drop 0).all checkOrbitB3m8_m8 = true :=
    list_all_drop_step 0 16 orbitsTree7_q0.toList b3m8_q0_c0 h1
  exact h0

theorem b3m8_check_r :
    checkOrbitB3m8 yRow_b3_m8 lamArr_b3_m8 M_tb_b3_m8 406319
      codes_mono_m8 qint_mono_m8 codes_bi_m8 qint_bi_m8 codes_rain_m8 qint_rain_m8
      orbitsTree7_r = true := by
  rw [checkOrbitB3m8_m8_eq_tree]
  decide +kernel

theorem b3m8_check_rL :
    checkOrbitB3m8 yRow_b3_m8 lamArr_b3_m8 M_tb_b3_m8 406319
      codes_mono_m8 qint_mono_m8 codes_bi_m8 qint_bi_m8 codes_rain_m8 qint_rain_m8
      orbitsTree7_rL = true := by
  rw [checkOrbitB3m8_m8_eq_tree]
  decide +kernel

theorem b3m8_check_rR :
    checkOrbitB3m8 yRow_b3_m8 lamArr_b3_m8 M_tb_b3_m8 406319
      codes_mono_m8 qint_mono_m8 codes_bi_m8 qint_bi_m8 codes_rain_m8 qint_rain_m8
      orbitsTree7_rR = true := by
  rw [checkOrbitB3m8_m8_eq_tree]
  decide +kernel

end Erdos811.BookB3Ge8
