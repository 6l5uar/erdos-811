import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_810_9_1_ok :
    checkCutSlice (getClassList 810) apAnc_810 9 ((specs_810.drop 9).take 1) = true := by
  decide +kernel

private def specs_725 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_725 : GTree := (.bc 0 [23, 24, 25, 26, 27, 28, 29, 30, 31, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 8 (.pus 10 (.pus 11 (.pus 12 (.pus 14 .leaf)))))))) (.cons (.pus 3 (.pus 4 (.pus 9 (.pus 11 (.pus 12 (.pus 15 .leaf)))))) (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 9 (.pus 10 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 (.pus 6 (.pus 7 (.pus 9 .leaf))))))) (.cons (.pus 3 (.pus 4 (.pus 7 .leaf))) (.cons .leaf (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 5 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_725_ok :
    checkClassRefuted (getClassList 725) specs_725 gt_725 = true := by
  decide +kernel

theorem class_725_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 725)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 725 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 725).length := by
    cases h : getClassList 725
    · simp [h] at hm
    · simp
  have hle : (getClassList 725).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 725) hpos hle specs_725 gt_725 class_725_ok

private def specs_501 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_501 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 25, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 (.pus 7 .leaf))))) (.cons (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 4 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_501_ok :
    checkClassRefuted (getClassList 501) specs_501 gt_501 = true := by
  decide +kernel

theorem class_501_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 501)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 501 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 501).length := by
    cases h : getClassList 501
    · simp [h] at hm
    · simp
  have hle : (getClassList 501).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 501) hpos hle specs_501 gt_501 class_501_ok

private def specs_475 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_475 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 11, 12, 13, 14, 15, 16] (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_475_ok :
    checkClassRefuted (getClassList 475) specs_475 gt_475 = true := by
  decide +kernel

theorem class_475_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 475)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 475 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 475).length := by
    cases h : getClassList 475
    · simp [h] at hm
    · simp
  have hle : (getClassList 475).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 475) hpos hle specs_475 gt_475 class_475_ok

private def specs_319 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_319 : GTree := (.pus 18 (.pus 19 .leaf))

private theorem class_319_ok :
    checkClassRefuted (getClassList 319) specs_319 gt_319 = true := by
  decide +kernel

theorem class_319_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 319)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 319 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 319).length := by
    cases h : getClassList 319
    · simp [h] at hm
    · simp
  have hle : (getClassList 319).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 319) hpos hle specs_319 gt_319 class_319_ok

private def specs_85 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_85 : GTree := .leaf

private theorem class_85_ok :
    checkClassRefuted (getClassList 85) specs_85 gt_85 = true := by
  decide +kernel

theorem class_85_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 85)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 85 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 85).length := by
    cases h : getClassList 85
    · simp [h] at hm
    · simp
  have hle : (getClassList 85).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 85) hpos hle specs_85 gt_85 class_85_ok

end Erdos811.C7m10
