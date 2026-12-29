import Erdos811.BookB3m8CheckHelpers

namespace Erdos811.BookB3Ge8
open Erdos811

theorem b3m8_q2_c6 :
    ((orbitsTree7_q2.toList.drop 96).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

theorem b3m8_q2_c7 :
    ((orbitsTree7_q2.toList.drop 112).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

theorem b3m8_q2_c8 :
    ((orbitsTree7_q2.toList.drop 128).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

end Erdos811.BookB3Ge8
