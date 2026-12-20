import Erdos811.K23m6CheckHelpers

namespace Erdos811

theorem k23m6_q3_c15 :
    ((orbitsTree6_q3.toList.drop 240).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

theorem k23m6_q3_c16 :
    ((orbitsTree6_q3.toList.drop 256).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

theorem k23m6_q3_c17 :
    ((orbitsTree6_q3.toList.drop 272).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

end Erdos811
