import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_13_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 13 ((specs_811.drop 13).take 1) = true := by
  decide +kernel

end Erdos811.C7m10
