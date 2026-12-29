import Erdos811.BookB3m8CheckHelpers

namespace Erdos811.BookB3Ge8
open Erdos811

theorem b3m8_q1_c9 :
    ((orbitsTree7_q1.toList.drop 144).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

theorem b3m8_q1_c10 :
    ((orbitsTree7_q1.toList.drop 160).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

theorem b3m8_q1_c11 :
    ((orbitsTree7_q1.toList.drop 176).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

end Erdos811.BookB3Ge8
