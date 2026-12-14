import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_27_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 27 ((specs_811.drop 27).take 1) = true := by
  decide +kernel

private def specs_664 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_664 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 2 (.pus 5 (.pus 6 (.pus 8 (.pus 9 (.pus 10 .leaf)))))) (.cons (.pus 3 (.pus 4 (.pus 7 .leaf))) (.cons (.pus 2 (.pus 4 (.pus 5 (.pus 6 (.pus 8 .leaf))))) (.cons (.pus 1 .leaf) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_664_ok :
    checkClassRefuted (getClassList 664) specs_664 gt_664 = true := by
  decide +kernel

theorem class_664_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 664)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 664 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 664).length := by
    cases h : getClassList 664
    · simp [h] at hm
    · simp
  have hle : (getClassList 664).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 664) hpos hle specs_664 gt_664 class_664_ok

private def specs_511 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_511 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 25, 5, 6, 7, 8, 14, 15, 16, 17] (.cons (.pus 3 (.pus 4 (.pus 6 .leaf))) (.cons .leaf (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_511_ok :
    checkClassRefuted (getClassList 511) specs_511 gt_511 = true := by
  decide +kernel

theorem class_511_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 511)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 511 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 511).length := by
    cases h : getClassList 511
    · simp [h] at hm
    · simp
  have hle : (getClassList 511).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 511) hpos hle specs_511 gt_511 class_511_ok

private def specs_486 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_486 : GTree := (.pus 24 (.pus 11 (.pus 12 (.pus 15 .leaf))))

private theorem class_486_ok :
    checkClassRefuted (getClassList 486) specs_486 gt_486 = true := by
  decide +kernel

theorem class_486_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 486)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 486 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 486).length := by
    cases h : getClassList 486
    · simp [h] at hm
    · simp
  have hle : (getClassList 486).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 486) hpos hle specs_486 gt_486 class_486_ok

private def specs_36 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_36 : GTree := .leaf

private theorem class_36_ok :
    checkClassRefuted (getClassList 36) specs_36 gt_36 = true := by
  decide +kernel

theorem class_36_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 36)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 36 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 36).length := by
    cases h : getClassList 36
    · simp [h] at hm
    · simp
  have hle : (getClassList 36).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 36) hpos hle specs_36 gt_36 class_36_ok

end Erdos811.C7m10
