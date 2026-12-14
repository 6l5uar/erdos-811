import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_809_2_1_ok :
    checkCutSlice (getClassList 809) apAnc_809 2 ((specs_809.drop 2).take 1) = true := by
  decide +kernel

end Erdos811.C7m10
