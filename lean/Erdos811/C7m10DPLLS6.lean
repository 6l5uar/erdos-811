import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem root_809_ok :
    checkRootOnly (getClassList 809) apAnc_809 gt_809 = true := by
  decide +kernel

end Erdos811.C7m10
