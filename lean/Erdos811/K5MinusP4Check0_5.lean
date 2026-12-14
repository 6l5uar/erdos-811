import Erdos811.K5MinusP4CheckHelpers

namespace Erdos811

theorem k5p4_q0_c15 :
    ((orbitsTree7_q0.toList.drop 240).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

theorem k5p4_q0_c16 :
    ((orbitsTree7_q0.toList.drop 256).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

theorem k5p4_q0_c17 :
    ((orbitsTree7_q0.toList.drop 272).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

end Erdos811
