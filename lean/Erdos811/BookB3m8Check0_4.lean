import Erdos811.BookB3m8CheckHelpers

namespace Erdos811.BookB3Ge8
open Erdos811

theorem b3m8_q0_c12 :
    ((orbitsTree7_q0.toList.drop 192).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

theorem b3m8_q0_c13 :
    ((orbitsTree7_q0.toList.drop 208).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

theorem b3m8_q0_c14 :
    ((orbitsTree7_q0.toList.drop 224).take 16).all checkOrbitB3m8_m8 = true := by
  decide +kernel

end Erdos811.BookB3Ge8
