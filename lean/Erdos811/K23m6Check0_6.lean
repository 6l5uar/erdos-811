import Erdos811.K23m6CheckHelpers

namespace Erdos811

theorem k23m6_q0_c18 :
    ((orbitsTree6_q0.toList.drop 288).take 16).all checkOrbitK23_m6 = true := by
  decide +kernel

theorem k23m6_q0_end :
    (orbitsTree6_q0.toList.drop 304).all checkOrbitK23_m6 = true :=
  list_all_drop_end 304 orbitsTree6_q0.toList (by decide +kernel)

end Erdos811
