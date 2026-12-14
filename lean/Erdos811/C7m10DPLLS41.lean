import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem root_810_ok :
    checkRootOnly (getClassList 810) apAnc_810 gt_810 = true := by
  decide +kernel

private def specs_392 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_392 : GTree := (.pus 22 (.bc 0 [17, 18, 19, 20, 21, 23, 10, 11, 12, 13, 14, 15, 16] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_392_ok :
    checkClassRefuted (getClassList 392) specs_392 gt_392 = true := by
  decide +kernel

theorem class_392_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 392)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 392 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 392).length := by
    cases h : getClassList 392
    · simp [h] at hm
    · simp
  have hle : (getClassList 392).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 392) hpos hle specs_392 gt_392 class_392_ok

private def specs_44 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_44 : GTree := .leaf

private theorem class_44_ok :
    checkClassRefuted (getClassList 44) specs_44 gt_44 = true := by
  decide +kernel

theorem class_44_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 44)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 44 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 44).length := by
    cases h : getClassList 44
    · simp [h] at hm
    · simp
  have hle : (getClassList 44).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 44) hpos hle specs_44 gt_44 class_44_ok

end Erdos811.C7m10
