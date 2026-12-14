import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_810_13_2_ok :
    checkCutSlice (getClassList 810) apAnc_810 13 ((specs_810.drop 13).take 2) = true := by
  decide +kernel

private def specs_644 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_644 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 8 (.pus 10 (.pus 13 .leaf)))))) (.cons (.pus 6 (.pus 8 (.pus 9 .leaf))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_644_ok :
    checkClassRefuted (getClassList 644) specs_644 gt_644 = true := by
  decide +kernel

theorem class_644_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 644)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 644 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 644).length := by
    cases h : getClassList 644
    · simp [h] at hm
    · simp
  have hle : (getClassList 644).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 644) hpos hle specs_644 gt_644 class_644_ok

private def specs_568 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_568 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 7 (.pus 8 .leaf)) (.cons (.pus 2 (.pus 6 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_568_ok :
    checkClassRefuted (getClassList 568) specs_568 gt_568 = true := by
  decide +kernel

theorem class_568_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 568)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 568 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 568).length := by
    cases h : getClassList 568
    · simp [h] at hm
    · simp
  have hle : (getClassList 568).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 568) hpos hle specs_568 gt_568 class_568_ok

private def specs_370 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_370 : GTree := (.pus 18 (.bc 0 [17, 19, 20, 21, 22, 23, 10, 11, 12, 13, 14, 15, 16] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_370_ok :
    checkClassRefuted (getClassList 370) specs_370 gt_370 = true := by
  decide +kernel

theorem class_370_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 370)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 370 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 370).length := by
    cases h : getClassList 370
    · simp [h] at hm
    · simp
  have hle : (getClassList 370).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 370) hpos hle specs_370 gt_370 class_370_ok

private def specs_41 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_41 : GTree := .leaf

private theorem class_41_ok :
    checkClassRefuted (getClassList 41) specs_41 gt_41 = true := by
  decide +kernel

theorem class_41_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 41)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 41 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 41).length := by
    cases h : getClassList 41
    · simp [h] at hm
    · simp
  have hle : (getClassList 41).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 41) hpos hle specs_41 gt_41 class_41_ok

end Erdos811.C7m10
