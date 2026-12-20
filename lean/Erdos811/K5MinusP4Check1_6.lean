import Erdos811.K5MinusP4CheckHelpers

namespace Erdos811

theorem k5p4_q1_c18 :
    ((orbitsTree7_q1.toList.drop 288).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

theorem k5p4_q1_c19 :
    ((orbitsTree7_q1.toList.drop 304).take 16).all checkOrbitK5P4_m7 = true := by
  decide +kernel

theorem k5p4_q1_end :
    (orbitsTree7_q1.toList.drop 320).all checkOrbitK5P4_m7 = true :=
  list_all_drop_end 320 orbitsTree7_q1.toList (by decide +kernel)

end Erdos811
