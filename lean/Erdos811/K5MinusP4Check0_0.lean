import Erdos811.K5MinusP4CheckHelpers

namespace Erdos811

theorem k5p4_q0_c0 :
    ((orbitsTree7_q0.toList.drop 0).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

theorem k5p4_q0_c1 :
    ((orbitsTree7_q0.toList.drop 16).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

theorem k5p4_q0_c2 :
    ((orbitsTree7_q0.toList.drop 32).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

end Erdos811
