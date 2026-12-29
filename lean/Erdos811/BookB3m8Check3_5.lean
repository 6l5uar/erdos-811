import Erdos811.BookB3m8CheckHelpers

namespace Erdos811.BookB3Ge8
open Erdos811

theorem b3m8_q3_c15 :
    ((orbitsTree7_q3.toList.drop 240).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

theorem b3m8_q3_c16 :
    ((orbitsTree7_q3.toList.drop 256).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

theorem b3m8_q3_c17 :
    ((orbitsTree7_q3.toList.drop 272).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

end Erdos811.BookB3Ge8
