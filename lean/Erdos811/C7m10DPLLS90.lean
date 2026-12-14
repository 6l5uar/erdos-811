import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem root_798_ok :
    checkRootOnly (getClassList 798) apAnc_798 gt_798 = true := by
  decide +kernel

private def specs_540 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_540 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 6 (.pus 7 .leaf)) (.cons (.pus 2 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_540_ok :
    checkClassRefuted (getClassList 540) specs_540 gt_540 = true := by
  decide +kernel

theorem class_540_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 540)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 540 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 540).length := by
    cases h : getClassList 540
    · simp [h] at hm
    · simp
  have hle : (getClassList 540).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 540) hpos hle specs_540 gt_540 class_540_ok

private def specs_446 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_446 : GTree := (.bc 1 [17, 18, 19, 20, 21, 22, 23, 24, 5, 6, 7, 13, 14, 15, 16] (.cons .leaf (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_446_ok :
    checkClassRefuted (getClassList 446) specs_446 gt_446 = true := by
  decide +kernel

theorem class_446_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 446)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 446 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 446).length := by
    cases h : getClassList 446
    · simp [h] at hm
    · simp
  have hle : (getClassList 446).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 446) hpos hle specs_446 gt_446 class_446_ok

private def specs_206 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_206 : GTree := (.pus 5 .leaf)

private theorem class_206_ok :
    checkClassRefuted (getClassList 206) specs_206 gt_206 = true := by
  decide +kernel

theorem class_206_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 206)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 206 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 206).length := by
    cases h : getClassList 206
    · simp [h] at hm
    · simp
  have hle : (getClassList 206).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 206) hpos hle specs_206 gt_206 class_206_ok

end Erdos811.C7m10
