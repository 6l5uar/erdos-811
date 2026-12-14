import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_801_1_1_ok :
    checkCutSlice (getClassList 801) apAnc_801 1 ((specs_801.drop 1).take 1) = true := by
  decide +kernel

private def specs_713 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_713 : GTree := (.bc 0 [22, 23, 24, 25, 26, 27, 28, 29, 30, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (.cons (.pus 2 (.pus 13 (.pus 14 (.pus 27 (.pus 29 (.pus 30 (.pus 5 (.pus 7 .leaf)))))))) (.cons (.pus 7 (.pus 12 (.pus 14 (.pus 18 (.pus 21 (.pus 25 (.pus 28 .leaf))))))) (.cons (.pus 2 (.pus 3 (.pus 8 (.pus 12 (.pus 13 (.pus 14 (.pus 16 .leaf))))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 8 (.pus 9 (.pus 10 .leaf)))))) (.cons (.pus 1 (.pus 3 (.pus 7 (.pus 11 (.pus 12 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_713_ok :
    checkClassRefuted (getClassList 713) specs_713 gt_713 = true := by
  decide +kernel

theorem class_713_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 713)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 713 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 713).length := by
    cases h : getClassList 713
    · simp [h] at hm
    · simp
  have hle : (getClassList 713).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 713) hpos hle specs_713 gt_713 class_713_ok

private def specs_594 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_594 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 26, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 2 (.pus 5 (.pus 7 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 1 (.pus 7 (.pus 8 .leaf))) (.cons (.pus 2 (.pus 5 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_594_ok :
    checkClassRefuted (getClassList 594) specs_594 gt_594 = true := by
  decide +kernel

theorem class_594_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 594)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 594 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 594).length := by
    cases h : getClassList 594
    · simp [h] at hm
    · simp
  have hle : (getClassList 594).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 594) hpos hle specs_594 gt_594 class_594_ok

private def specs_471 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_471 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 3 (.pus 6 .leaf)) (.cons (.pus 3 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_471_ok :
    checkClassRefuted (getClassList 471) specs_471 gt_471 = true := by
  decide +kernel

theorem class_471_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 471)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 471 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 471).length := by
    cases h : getClassList 471
    · simp [h] at hm
    · simp
  have hle : (getClassList 471).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 471) hpos hle specs_471 gt_471 class_471_ok

private def specs_292 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_292 : GTree := (.pus 16 (.pus 17 .leaf))

private theorem class_292_ok :
    checkClassRefuted (getClassList 292) specs_292 gt_292 = true := by
  decide +kernel

theorem class_292_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 292)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 292 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 292).length := by
    cases h : getClassList 292
    · simp [h] at hm
    · simp
  have hle : (getClassList 292).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 292) hpos hle specs_292 gt_292 class_292_ok

private def specs_19 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_19 : GTree := .leaf

private theorem class_19_ok :
    checkClassRefuted (getClassList 19) specs_19 gt_19 = true := by
  decide +kernel

theorem class_19_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 19)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 19 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 19).length := by
    cases h : getClassList 19
    · simp [h] at hm
    · simp
  have hle : (getClassList 19).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 19) hpos hle specs_19 gt_19 class_19_ok

end Erdos811.C7m10
