import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem root_800_ok :
    checkRootOnly (getClassList 800) apAnc_800 gt_800 = true := by
  decide +kernel

end Erdos811.C7m10
