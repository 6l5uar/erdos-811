import Erdos811.BookB3m8CheckHelpers

namespace Erdos811.BookB3Ge8
open Erdos811

theorem b3m8_q0_c0 :
    ((orbitsTree7_q0.toList.drop 0).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

theorem b3m8_q0_c1 :
    ((orbitsTree7_q0.toList.drop 16).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

theorem b3m8_q0_c2 :
    ((orbitsTree7_q0.toList.drop 32).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

end Erdos811.BookB3Ge8
