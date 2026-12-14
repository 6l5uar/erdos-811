import Erdos811.K5MinusP4CheckHelpers

namespace Erdos811

theorem k5p4_q1_c3 :
    ((orbitsTree7_q1.toList.drop 48).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

theorem k5p4_q1_c4 :
    ((orbitsTree7_q1.toList.drop 64).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

theorem k5p4_q1_c5 :
    ((orbitsTree7_q1.toList.drop 80).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

end Erdos811
