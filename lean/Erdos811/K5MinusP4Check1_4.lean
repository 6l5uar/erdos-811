import Erdos811.K5MinusP4CheckHelpers

namespace Erdos811

theorem k5p4_q1_c12 :
    ((orbitsTree7_q1.toList.drop 192).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

theorem k5p4_q1_c13 :
    ((orbitsTree7_q1.toList.drop 208).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

theorem k5p4_q1_c14 :
    ((orbitsTree7_q1.toList.drop 224).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

end Erdos811
