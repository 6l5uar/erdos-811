import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem root_808_ok :
    checkRootOnly (getClassList 808) apAnc_808 gt_808 = true := by
  decide +kernel

private def specs_541 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_541 : GTree := (.bc 3 [17, 18, 19, 20, 21, 22, 23, 24, 25, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2] (.cons (.pus 2 (.pus 9 (.pus 10 (.pus 13 .leaf)))) (.cons (.pus 4 (.pus 6 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_541_ok :
    checkClassRefuted (getClassList 541) specs_541 gt_541 = true := by
  decide +kernel

theorem class_541_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 541)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 541 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 541).length := by
    cases h : getClassList 541
    · simp [h] at hm
    · simp
  have hle : (getClassList 541).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 541) hpos hle specs_541 gt_541 class_541_ok

private def specs_264 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_264 : GTree := (.bc 1 [15, 16, 17, 18, 19, 20, 21, 22, 3, 4, 5, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_264_ok :
    checkClassRefuted (getClassList 264) specs_264 gt_264 = true := by
  decide +kernel

theorem class_264_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 264)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 264 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 264).length := by
    cases h : getClassList 264
    · simp [h] at hm
    · simp
  have hle : (getClassList 264).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 264) hpos hle specs_264 gt_264 class_264_ok

private def specs_146 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_146 : GTree := (.pus 4 .leaf)

private theorem class_146_ok :
    checkClassRefuted (getClassList 146) specs_146 gt_146 = true := by
  decide +kernel

theorem class_146_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 146)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 146 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 146).length := by
    cases h : getClassList 146
    · simp [h] at hm
    · simp
  have hle : (getClassList 146).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 146) hpos hle specs_146 gt_146 class_146_ok

private def specs_82 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_82 : GTree := .leaf

private theorem class_82_ok :
    checkClassRefuted (getClassList 82) specs_82 gt_82 = true := by
  decide +kernel

theorem class_82_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 82)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 82 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 82).length := by
    cases h : getClassList 82
    · simp [h] at hm
    · simp
  have hle : (getClassList 82).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 82) hpos hle specs_82 gt_82 class_82_ok

end Erdos811.C7m10
