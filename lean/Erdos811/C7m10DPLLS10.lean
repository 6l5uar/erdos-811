import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_6_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 6 ((specs_811.drop 6).take 1) = true := by
  decide +kernel

private def specs_49 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_49 : GTree := .leaf

private theorem class_49_ok :
    checkClassRefuted (getClassList 49) specs_49 gt_49 = true := by
  decide +kernel

theorem class_49_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 49)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 49 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 49).length := by
    cases h : getClassList 49
    · simp [h] at hm
    · simp
  have hle : (getClassList 49).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 49) hpos hle specs_49 gt_49 class_49_ok

end Erdos811.C7m10
