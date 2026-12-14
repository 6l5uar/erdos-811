import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem root_789_ok :
    checkRootOnly (getClassList 789) apAnc_789 gt_789 = true := by
  decide +kernel

private def specs_231 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_231 : GTree := (.pus 5 .leaf)

private theorem class_231_ok :
    checkClassRefuted (getClassList 231) specs_231 gt_231 = true := by
  decide +kernel

theorem class_231_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 231)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 231 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 231).length := by
    cases h : getClassList 231
    · simp [h] at hm
    · simp
  have hle : (getClassList 231).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 231) hpos hle specs_231 gt_231 class_231_ok

end Erdos811.C7m10
