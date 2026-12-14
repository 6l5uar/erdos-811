import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem root_782_ok :
    checkRootOnly (getClassList 782) apAnc_782 gt_782 = true := by
  decide +kernel

private def specs_515 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_515 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 25, 5, 6, 7, 14, 15, 16, 17] (.cons (.pus 3 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_515_ok :
    checkClassRefuted (getClassList 515) specs_515 gt_515 = true := by
  decide +kernel

theorem class_515_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 515)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 515 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 515).length := by
    cases h : getClassList 515
    · simp [h] at hm
    · simp
  have hle : (getClassList 515).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 515) hpos hle specs_515 gt_515 class_515_ok

private def specs_371 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_371 : GTree := (.pus 18 (.bc 0 [17, 19, 20, 21, 22, 23, 10, 11, 12, 13, 14, 15, 16] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_371_ok :
    checkClassRefuted (getClassList 371) specs_371 gt_371 = true := by
  decide +kernel

theorem class_371_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 371)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 371 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 371).length := by
    cases h : getClassList 371
    · simp [h] at hm
    · simp
  have hle : (getClassList 371).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 371) hpos hle specs_371 gt_371 class_371_ok

private def specs_47 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_47 : GTree := .leaf

private theorem class_47_ok :
    checkClassRefuted (getClassList 47) specs_47 gt_47 = true := by
  decide +kernel

theorem class_47_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 47)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 47 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 47).length := by
    cases h : getClassList 47
    · simp [h] at hm
    · simp
  have hle : (getClassList 47).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 47) hpos hle specs_47 gt_47 class_47_ok

end Erdos811.C7m10
