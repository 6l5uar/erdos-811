import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_808_16_2_ok :
    checkCutSlice (getClassList 808) apAnc_808 16 ((specs_808.drop 16).take 2) = true := by
  decide +kernel

private def specs_613 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_613 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 6 (.pus 7 .leaf)) (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_613_ok :
    checkClassRefuted (getClassList 613) specs_613 gt_613 = true := by
  decide +kernel

theorem class_613_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 613)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 613 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 613).length := by
    cases h : getClassList 613
    · simp [h] at hm
    · simp
  have hle : (getClassList 613).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 613) hpos hle specs_613 gt_613 class_613_ok

private def specs_415 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_415 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 23, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 4 (.pus 6 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_415_ok :
    checkClassRefuted (getClassList 415) specs_415 gt_415 = true := by
  decide +kernel

theorem class_415_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 415)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 415 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 415).length := by
    cases h : getClassList 415
    · simp [h] at hm
    · simp
  have hle : (getClassList 415).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 415) hpos hle specs_415 gt_415 class_415_ok

private def specs_261 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_261 : GTree := (.pus 10 (.pus 11 .leaf))

private theorem class_261_ok :
    checkClassRefuted (getClassList 261) specs_261 gt_261 = true := by
  decide +kernel

theorem class_261_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 261)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 261 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 261).length := by
    cases h : getClassList 261
    · simp [h] at hm
    · simp
  have hle : (getClassList 261).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 261) hpos hle specs_261 gt_261 class_261_ok

private def specs_7 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_7 : GTree := .leaf

private theorem class_7_ok :
    checkClassRefuted (getClassList 7) specs_7 gt_7 = true := by
  decide +kernel

theorem class_7_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 7)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 7 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 7).length := by
    cases h : getClassList 7
    · simp [h] at hm
    · simp
  have hle : (getClassList 7).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 7) hpos hle specs_7 gt_7 class_7_ok

end Erdos811.C7m10
