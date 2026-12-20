import Erdos811.K23m6CheckHelpers

namespace Erdos811

theorem k23m6_q1_c9 :
    ((orbitsTree6_q1.toList.drop 144).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

theorem k23m6_q1_c10 :
    ((orbitsTree6_q1.toList.drop 160).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

theorem k23m6_q1_c11 :
    ((orbitsTree6_q1.toList.drop 176).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

end Erdos811
