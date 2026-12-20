import Erdos811.K23m6CheckHelpers

namespace Erdos811

theorem k23m6_q2_c12 :
    ((orbitsTree6_q2.toList.drop 192).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

theorem k23m6_q2_c13 :
    ((orbitsTree6_q2.toList.drop 208).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

theorem k23m6_q2_c14 :
    ((orbitsTree6_q2.toList.drop 224).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

end Erdos811
