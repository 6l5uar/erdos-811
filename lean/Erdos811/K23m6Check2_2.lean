import Erdos811.K23m6CheckHelpers

namespace Erdos811

theorem k23m6_q2_c6 :
    ((orbitsTree6_q2.toList.drop 96).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

theorem k23m6_q2_c7 :
    ((orbitsTree6_q2.toList.drop 112).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

theorem k23m6_q2_c8 :
    ((orbitsTree6_q2.toList.drop 128).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

end Erdos811
