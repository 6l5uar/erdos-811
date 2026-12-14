import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_807_2_1_ok :
    checkCutSlice (getClassList 807) apAnc_807 2 ((specs_807.drop 2).take 1) = true := by
  decide +kernel

end Erdos811.C7m10
