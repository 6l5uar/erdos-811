import Erdos811.K23m6CheckHelpers

namespace Erdos811

theorem k23m6_q2_c0 :
    ((orbitsTree6_q2.toList.drop 0).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

theorem k23m6_q2_c1 :
    ((orbitsTree6_q2.toList.drop 16).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

theorem k23m6_q2_c2 :
    ((orbitsTree6_q2.toList.drop 32).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

end Erdos811
