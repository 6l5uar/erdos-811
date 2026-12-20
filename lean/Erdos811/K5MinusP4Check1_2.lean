import Erdos811.K5MinusP4CheckHelpers

namespace Erdos811

theorem k5p4_q1_c6 :
    ((orbitsTree7_q1.toList.drop 96).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

theorem k5p4_q1_c7 :
    ((orbitsTree7_q1.toList.drop 112).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

theorem k5p4_q1_c8 :
    ((orbitsTree7_q1.toList.drop 128).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

end Erdos811
