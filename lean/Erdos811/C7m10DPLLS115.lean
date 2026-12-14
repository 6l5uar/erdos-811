import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem root_784_ok :
    checkRootOnly (getClassList 784) apAnc_784 gt_784 = true := by
  decide +kernel

private def specs_598 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_598 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 4 (.pus 5 (.pus 7 (.pus 8 (.pus 9 (.pus 10 .leaf)))))) (.cons (.pus 1 (.pus 5 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 4 (.pus 5 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 1 .leaf) (.cons (.pus 3 (.pus 5 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_598_ok :
    checkClassRefuted (getClassList 598) specs_598 gt_598 = true := by
  decide +kernel

theorem class_598_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 598)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 598 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 598).length := by
    cases h : getClassList 598
    · simp [h] at hm
    · simp
  have hle : (getClassList 598).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 598) hpos hle specs_598 gt_598 class_598_ok

private def specs_453 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_453 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 24, 8, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 2 (.pus 3 (.pus 6 .leaf))) (.cons .leaf (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_453_ok :
    checkClassRefuted (getClassList 453) specs_453 gt_453 = true := by
  decide +kernel

theorem class_453_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 453)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 453 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 453).length := by
    cases h : getClassList 453
    · simp [h] at hm
    · simp
  have hle : (getClassList 453).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 453) hpos hle specs_453 gt_453 class_453_ok

private def specs_256 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_256 : GTree := (.pus 6 (.pus 7 .leaf))

private theorem class_256_ok :
    checkClassRefuted (getClassList 256) specs_256 gt_256 = true := by
  decide +kernel

theorem class_256_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 256)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 256 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 256).length := by
    cases h : getClassList 256
    · simp [h] at hm
    · simp
  have hle : (getClassList 256).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 256) hpos hle specs_256 gt_256 class_256_ok

private def specs_1 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_1 : GTree := .leaf

private theorem class_1_ok :
    checkClassRefuted (getClassList 1) specs_1 gt_1 = true := by
  decide +kernel

theorem class_1_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 1)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 1 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 1).length := by
    cases h : getClassList 1
    · simp [h] at hm
    · simp
  have hle : (getClassList 1).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 1) hpos hle specs_1 gt_1 class_1_ok

end Erdos811.C7m10
