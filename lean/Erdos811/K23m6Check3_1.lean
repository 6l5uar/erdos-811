import Erdos811.K23m6CheckHelpers

namespace Erdos811

theorem k23m6_q3_c3 :
    ((orbitsTree6_q3.toList.drop 48).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

theorem k23m6_q3_c4 :
    ((orbitsTree6_q3.toList.drop 64).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

theorem k23m6_q3_c5 :
    ((orbitsTree6_q3.toList.drop 80).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

end Erdos811
