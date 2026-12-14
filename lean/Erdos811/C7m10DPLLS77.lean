import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem root_806_ok :
    checkRootOnly (getClassList 806) apAnc_806 gt_806 = true := by
  decide +kernel

private def specs_365 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_365 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 23, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_365_ok :
    checkClassRefuted (getClassList 365) specs_365 gt_365 = true := by
  decide +kernel

theorem class_365_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 365)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 365 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 365).length := by
    cases h : getClassList 365
    · simp [h] at hm
    · simp
  have hle : (getClassList 365).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 365) hpos hle specs_365 gt_365 class_365_ok

private def specs_449 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_449 : GTree := (.pus 12 (.pus 15 (.pus 16 (.pus 18 .leaf))))

private theorem class_449_ok :
    checkClassRefuted (getClassList 449) specs_449 gt_449 = true := by
  decide +kernel

theorem class_449_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 449)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 449 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 449).length := by
    cases h : getClassList 449
    · simp [h] at hm
    · simp
  have hle : (getClassList 449).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 449) hpos hle specs_449 gt_449 class_449_ok

private def specs_33 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_33 : GTree := .leaf

private theorem class_33_ok :
    checkClassRefuted (getClassList 33) specs_33 gt_33 = true := by
  decide +kernel

theorem class_33_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 33)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 33 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 33).length := by
    cases h : getClassList 33
    · simp [h] at hm
    · simp
  have hle : (getClassList 33).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 33) hpos hle specs_33 gt_33 class_33_ok

end Erdos811.C7m10
