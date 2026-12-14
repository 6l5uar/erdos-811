import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_810_2_1_ok :
    checkCutSlice (getClassList 810) apAnc_810 2 ((specs_810.drop 2).take 1) = true := by
  decide +kernel

private def specs_23 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_23 : GTree := .leaf

private theorem class_23_ok :
    checkClassRefuted (getClassList 23) specs_23 gt_23 = true := by
  decide +kernel

theorem class_23_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 23)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 23 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 23).length := by
    cases h : getClassList 23
    · simp [h] at hm
    · simp
  have hle : (getClassList 23).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 23) hpos hle specs_23 gt_23 class_23_ok

end Erdos811.C7m10
