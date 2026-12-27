import Erdos811.BookB3m8CheckHelpers

namespace Erdos811.BookB3Ge8
open Erdos811

theorem b3m8_q0_c3 :
    ((orbitsTree7_q0.toList.drop 48).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

theorem b3m8_q0_c4 :
    ((orbitsTree7_q0.toList.drop 64).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

theorem b3m8_q0_c5 :
    ((orbitsTree7_q0.toList.drop 80).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

end Erdos811.BookB3Ge8
