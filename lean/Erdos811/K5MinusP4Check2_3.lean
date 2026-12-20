import Erdos811.K5MinusP4CheckHelpers

namespace Erdos811

theorem k5p4_q2_c9 :
    ((orbitsTree7_q2.toList.drop 144).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

theorem k5p4_q2_c10 :
    ((orbitsTree7_q2.toList.drop 160).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

theorem k5p4_q2_c11 :
    ((orbitsTree7_q2.toList.drop 176).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

end Erdos811
