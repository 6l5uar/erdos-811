import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_810_10_1_ok :
    checkCutSlice (getClassList 810) apAnc_810 10 ((specs_810.drop 10).take 1) = true := by
  decide +kernel

private def specs_722 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_722 : GTree := (.bc 0 [23, 24, 25, 26, 27, 28, 29, 30, 31, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] (.cons (.pus 8 (.pus 9 (.pus 12 (.pus 13 (.pus 14 (.pus 17 (.pus 18 .leaf))))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 8 (.pus 9 (.pus 11 (.pus 13 .leaf)))))))) (.cons (.pus 8 (.pus 9 (.pus 13 (.pus 14 (.pus 17 (.pus 18 (.pus 20 .leaf))))))) (.cons (.pus 2 (.pus 4 (.pus 5 (.pus 7 (.pus 9 (.pus 10 .leaf)))))) (.cons (.pus 4 (.pus 9 (.pus 12 (.pus 13 (.pus 14 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_722_ok :
    checkClassRefuted (getClassList 722) specs_722 gt_722 = true := by
  decide +kernel

theorem class_722_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 722)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 722 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 722).length := by
    cases h : getClassList 722
    · simp [h] at hm
    · simp
  have hle : (getClassList 722).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 722) hpos hle specs_722 gt_722 class_722_ok

private def specs_599 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_599 : GTree := (.bc 1 [20, 21, 22, 23, 24, 25, 26, 27, 6, 7, 8, 9, 16, 17, 18, 19] (.cons (.pus 4 (.pus 5 (.pus 7 (.pus 8 (.pus 9 (.pus 10 .leaf)))))) (.cons (.pus 1 (.pus 5 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 4 (.pus 5 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_599_ok :
    checkClassRefuted (getClassList 599) specs_599 gt_599 = true := by
  decide +kernel

theorem class_599_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 599)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 599 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 599).length := by
    cases h : getClassList 599
    · simp [h] at hm
    · simp
  have hle : (getClassList 599).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 599) hpos hle specs_599 gt_599 class_599_ok

private def specs_491 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_491 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 1 (.pus 2 (.pus 4 .leaf))) (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_491_ok :
    checkClassRefuted (getClassList 491) specs_491 gt_491 = true := by
  decide +kernel

theorem class_491_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 491)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 491 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 491).length := by
    cases h : getClassList 491
    · simp [h] at hm
    · simp
  have hle : (getClassList 491).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 491) hpos hle specs_491 gt_491 class_491_ok

private def specs_283 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_283 : GTree := (.pus 6 (.pus 7 .leaf))

private theorem class_283_ok :
    checkClassRefuted (getClassList 283) specs_283 gt_283 = true := by
  decide +kernel

theorem class_283_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 283)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 283 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 283).length := by
    cases h : getClassList 283
    · simp [h] at hm
    · simp
  have hle : (getClassList 283).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 283) hpos hle specs_283 gt_283 class_283_ok

private def specs_13 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_13 : GTree := .leaf

private theorem class_13_ok :
    checkClassRefuted (getClassList 13) specs_13 gt_13 = true := by
  decide +kernel

theorem class_13_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 13)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 13 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 13).length := by
    cases h : getClassList 13
    · simp [h] at hm
    · simp
  have hle : (getClassList 13).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 13) hpos hle specs_13 gt_13 class_13_ok

end Erdos811.C7m10
