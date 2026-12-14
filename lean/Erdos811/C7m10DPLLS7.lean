import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_14_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 14 ((specs_811.drop 14).take 1) = true := by
  decide +kernel

private def specs_68 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_68 : GTree := .leaf

private theorem class_68_ok :
    checkClassRefuted (getClassList 68) specs_68 gt_68 = true := by
  decide +kernel

theorem class_68_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 68)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 68 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 68).length := by
    cases h : getClassList 68
    · simp [h] at hm
    · simp
  have hle : (getClassList 68).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 68) hpos hle specs_68 gt_68 class_68_ok

end Erdos811.C7m10
