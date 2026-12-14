import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_809_0_1_ok :
    checkCutSlice (getClassList 809) apAnc_809 0 ((specs_809.drop 0).take 1) = true := by
  decide +kernel

private def specs_51 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_51 : GTree := .leaf

private theorem class_51_ok :
    checkClassRefuted (getClassList 51) specs_51 gt_51 = true := by
  decide +kernel

theorem class_51_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 51)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 51 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 51).length := by
    cases h : getClassList 51
    · simp [h] at hm
    · simp
  have hle : (getClassList 51).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 51) hpos hle specs_51 gt_51 class_51_ok

end Erdos811.C7m10
