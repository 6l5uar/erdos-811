import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_809_1_1_ok :
    checkCutSlice (getClassList 809) apAnc_809 1 ((specs_809.drop 1).take 1) = true := by
  decide +kernel

private def specs_245 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_245 : GTree := (.pus 14 .leaf)

private theorem class_245_ok :
    checkClassRefuted (getClassList 245) specs_245 gt_245 = true := by
  decide +kernel

theorem class_245_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 245)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 245 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 245).length := by
    cases h : getClassList 245
    · simp [h] at hm
    · simp
  have hle : (getClassList 245).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 245) hpos hle specs_245 gt_245 class_245_ok

end Erdos811.C7m10
