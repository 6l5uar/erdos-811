import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem root_796_ok :
    checkRootOnly (getClassList 796) apAnc_796 gt_796 = true := by
  decide +kernel

private def specs_596 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_596 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 1 (.pus 6 (.pus 7 (.pus 10 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_596_ok :
    checkClassRefuted (getClassList 596) specs_596 gt_596 = true := by
  decide +kernel

theorem class_596_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 596)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 596 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 596).length := by
    cases h : getClassList 596
    · simp [h] at hm
    · simp
  have hle : (getClassList 596).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 596) hpos hle specs_596 gt_596 class_596_ok

private def specs_367 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_367 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 11, 12, 13, 14, 15] (.cons (.pus 3 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))

private theorem class_367_ok :
    checkClassRefuted (getClassList 367) specs_367 gt_367 = true := by
  decide +kernel

theorem class_367_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 367)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 367 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 367).length := by
    cases h : getClassList 367
    · simp [h] at hm
    · simp
  have hle : (getClassList 367).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 367) hpos hle specs_367 gt_367 class_367_ok

private def specs_133 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_133 : GTree := (.pus 5 .leaf)

private theorem class_133_ok :
    checkClassRefuted (getClassList 133) specs_133 gt_133 = true := by
  decide +kernel

theorem class_133_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 133)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 133 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 133).length := by
    cases h : getClassList 133
    · simp [h] at hm
    · simp
  have hle : (getClassList 133).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 133) hpos hle specs_133 gt_133 class_133_ok

private def specs_61 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_61 : GTree := .leaf

private theorem class_61_ok :
    checkClassRefuted (getClassList 61) specs_61 gt_61 = true := by
  decide +kernel

theorem class_61_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 61)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 61 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 61).length := by
    cases h : getClassList 61
    · simp [h] at hm
    · simp
  have hle : (getClassList 61).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 61) hpos hle specs_61 gt_61 class_61_ok

end Erdos811.C7m10
