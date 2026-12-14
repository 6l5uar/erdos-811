import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem root_803_ok :
    checkRootOnly (getClassList 803) apAnc_803 gt_803 = true := by
  decide +kernel

private def specs_237 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_237 : GTree := (.pus 5 .leaf)

private theorem class_237_ok :
    checkClassRefuted (getClassList 237) specs_237 gt_237 = true := by
  decide +kernel

theorem class_237_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 237)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 237 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 237).length := by
    cases h : getClassList 237
    · simp [h] at hm
    · simp
  have hle : (getClassList 237).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 237) hpos hle specs_237 gt_237 class_237_ok

end Erdos811.C7m10
