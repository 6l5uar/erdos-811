import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_5_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 5 ((specs_811.drop 5).take 1) = true := by
  decide +kernel

private def specs_58 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_58 : GTree := .leaf

private theorem class_58_ok :
    checkClassRefuted (getClassList 58) specs_58 gt_58 = true := by
  decide +kernel

theorem class_58_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 58)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 58 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 58).length := by
    cases h : getClassList 58
    · simp [h] at hm
    · simp
  have hle : (getClassList 58).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 58) hpos hle specs_58 gt_58 class_58_ok

end Erdos811.C7m10
