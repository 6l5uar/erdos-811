import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_807_8_1_ok :
    checkCutSlice (getClassList 807) apAnc_807 8 ((specs_807.drop 8).take 1) = true := by
  decide +kernel

private def specs_690 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_690 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 3 (.pus 4 (.pus 8 (.pus 9 (.pus 10 (.pus 13 (.pus 14 .leaf))))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 (.pus 9 (.pus 10 .leaf)))))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf)))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 .leaf)))) (.cons .leaf (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_690_ok :
    checkClassRefuted (getClassList 690) specs_690 gt_690 = true := by
  decide +kernel

theorem class_690_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 690)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 690 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 690).length := by
    cases h : getClassList 690
    · simp [h] at hm
    · simp
  have hle : (getClassList 690).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 690) hpos hle specs_690 gt_690 class_690_ok

private def specs_539 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_539 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 2 (.pus 5 (.pus 6 (.pus 9 .leaf)))) (.cons (.pus 4 (.pus 6 .leaf)) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_539_ok :
    checkClassRefuted (getClassList 539) specs_539 gt_539 = true := by
  decide +kernel

theorem class_539_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 539)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 539 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 539).length := by
    cases h : getClassList 539
    · simp [h] at hm
    · simp
  have hle : (getClassList 539).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 539) hpos hle specs_539 gt_539 class_539_ok

private def specs_281 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_281 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_281_ok :
    checkClassRefuted (getClassList 281) specs_281 gt_281 = true := by
  decide +kernel

theorem class_281_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 281)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 281 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 281).length := by
    cases h : getClassList 281
    · simp [h] at hm
    · simp
  have hle : (getClassList 281).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 281) hpos hle specs_281 gt_281 class_281_ok

private def specs_157 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_157 : GTree := (.pus 5 .leaf)

private theorem class_157_ok :
    checkClassRefuted (getClassList 157) specs_157 gt_157 = true := by
  decide +kernel

theorem class_157_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 157)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 157 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 157).length := by
    cases h : getClassList 157
    · simp [h] at hm
    · simp
  have hle : (getClassList 157).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 157) hpos hle specs_157 gt_157 class_157_ok

private def specs_109 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_109 : GTree := .leaf

private theorem class_109_ok :
    checkClassRefuted (getClassList 109) specs_109 gt_109 = true := by
  decide +kernel

theorem class_109_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 109)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 109 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 109).length := by
    cases h : getClassList 109
    · simp [h] at hm
    · simp
  have hle : (getClassList 109).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 109) hpos hle specs_109 gt_109 class_109_ok

end Erdos811.C7m10
