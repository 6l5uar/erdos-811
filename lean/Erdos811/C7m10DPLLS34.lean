import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem root_804_ok :
    checkRootOnly (getClassList 804) apAnc_804 gt_804 = true := by
  decide +kernel

private def specs_356 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_356 : GTree := (.pus 6 (.pus 8 (.pus 9 .leaf)))

private theorem class_356_ok :
    checkClassRefuted (getClassList 356) specs_356 gt_356 = true := by
  decide +kernel

theorem class_356_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 356)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 356 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 356).length := by
    cases h : getClassList 356
    · simp [h] at hm
    · simp
  have hle : (getClassList 356).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 356) hpos hle specs_356 gt_356 class_356_ok

private def specs_0 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_0 : GTree := .leaf

private theorem class_0_ok :
    checkClassRefuted (getClassList 0) specs_0 gt_0 = true := by
  decide +kernel

theorem class_0_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 0)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 0 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 0).length := by
    cases h : getClassList 0
    · simp [h] at hm
    · simp
  have hle : (getClassList 0).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 0) hpos hle specs_0 gt_0 class_0_ok

end Erdos811.C7m10
