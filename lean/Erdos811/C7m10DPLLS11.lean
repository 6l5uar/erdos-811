import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_807_3_1_ok :
    checkCutSlice (getClassList 807) apAnc_807 3 ((specs_807.drop 3).take 1) = true := by
  decide +kernel

private def specs_26 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_26 : GTree := .leaf

private theorem class_26_ok :
    checkClassRefuted (getClassList 26) specs_26 gt_26 = true := by
  decide +kernel

theorem class_26_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 26)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 26 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 26).length := by
    cases h : getClassList 26
    · simp [h] at hm
    · simp
  have hle : (getClassList 26).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 26) hpos hle specs_26 gt_26 class_26_ok

end Erdos811.C7m10
