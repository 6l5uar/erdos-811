import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_800_0_2_ok :
    checkCutSlice (getClassList 800) apAnc_800 0 ((specs_800.drop 0).take 2) = true := by
  decide +kernel

private def specs_712 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_712 : GTree := (.bc 0 [22, 23, 24, 25, 26, 27, 28, 29, 30, 13, 14, 15, 16, 17, 18, 19, 20, 21] (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 (.pus 9 (.pus 10 (.pus 11 (.pus 12 .leaf)))))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 8 (.pus 9 (.pus 10 (.pus 11 .leaf))))))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 8 (.pus 10 .leaf))))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 7 (.pus 9 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 (.pus 7 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_712_ok :
    checkClassRefuted (getClassList 712) specs_712 gt_712 = true := by
  decide +kernel

theorem class_712_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 712)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 712 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 712).length := by
    cases h : getClassList 712
    · simp [h] at hm
    · simp
  have hle : (getClassList 712).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 712) hpos hle specs_712 gt_712 class_712_ok

private def specs_494 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_494 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 25, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 5 (.pus 6 (.pus 8 (.pus 9 (.pus 10 .leaf))))) (.cons (.pus 4 (.pus 5 (.pus 6 (.pus 8 .leaf)))) (.cons (.pus 4 (.pus 6 (.pus 7 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_494_ok :
    checkClassRefuted (getClassList 494) specs_494 gt_494 = true := by
  decide +kernel

theorem class_494_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 494)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 494 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 494).length := by
    cases h : getClassList 494
    · simp [h] at hm
    · simp
  have hle : (getClassList 494).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 494) hpos hle specs_494 gt_494 class_494_ok

private def specs_490 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_490 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 5 .leaf) (.cons (.pus 3 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_490_ok :
    checkClassRefuted (getClassList 490) specs_490 gt_490 = true := by
  decide +kernel

theorem class_490_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 490)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 490 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 490).length := by
    cases h : getClassList 490
    · simp [h] at hm
    · simp
  have hle : (getClassList 490).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 490) hpos hle specs_490 gt_490 class_490_ok

private def specs_324 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_324 : GTree := (.pus 17 (.pus 18 .leaf))

private theorem class_324_ok :
    checkClassRefuted (getClassList 324) specs_324 gt_324 = true := by
  decide +kernel

theorem class_324_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 324)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 324 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 324).length := by
    cases h : getClassList 324
    · simp [h] at hm
    · simp
  have hle : (getClassList 324).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 324) hpos hle specs_324 gt_324 class_324_ok

private def specs_90 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_90 : GTree := .leaf

private theorem class_90_ok :
    checkClassRefuted (getClassList 90) specs_90 gt_90 = true := by
  decide +kernel

theorem class_90_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 90)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 90 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 90).length := by
    cases h : getClassList 90
    · simp [h] at hm
    · simp
  have hle : (getClassList 90).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 90) hpos hle specs_90 gt_90 class_90_ok

end Erdos811.C7m10
