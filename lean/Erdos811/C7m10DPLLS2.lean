import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_807_0_1_ok :
    checkCutSlice (getClassList 807) apAnc_807 0 ((specs_807.drop 0).take 1) = true := by
  decide +kernel

end Erdos811.C7m10
