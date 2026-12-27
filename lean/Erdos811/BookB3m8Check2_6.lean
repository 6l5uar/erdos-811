import Erdos811.BookB3m8CheckHelpers

namespace Erdos811.BookB3Ge8
open Erdos811

theorem b3m8_q2_c18 :
    ((orbitsTree7_q2.toList.drop 288).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

theorem b3m8_q2_c19 :
    ((orbitsTree7_q2.toList.drop 304).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

theorem b3m8_q2_end :
    (orbitsTree7_q2.toList.drop 320).all checkOrbitB3m8_m8 = true :=
  list_all_drop_end 320 orbitsTree7_q2.toList (by decide +kernel)

end Erdos811.BookB3Ge8
