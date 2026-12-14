import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_807_10_1_ok :
    checkCutSlice (getClassList 807) apAnc_807 10 ((specs_807.drop 10).take 1) = true := by
  decide +kernel

private def specs_732 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_732 : GTree := (.bc 0 [23, 24, 25, 26, 27, 28, 29, 30, 31, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] (.cons (.pus 8 (.pus 9 (.pus 10 (.pus 11 (.pus 13 (.pus 14 (.pus 17 (.pus 18 (.pus 21 (.pus 22 .leaf)))))))))) (.cons (.pus 2 (.pus 3 (.pus 5 (.pus 8 (.pus 9 (.pus 10 (.pus 11 (.pus 13 .leaf)))))))) (.cons (.pus 2 (.pus 3 (.pus 5 (.pus 7 (.pus 8 (.pus 9 (.pus 10 (.pus 11 .leaf)))))))) (.cons (.pus 2 (.pus 3 (.pus 5 (.pus 8 (.pus 9 (.pus 10 .leaf)))))) (.cons (.pus 1 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 4 .leaf) (.cons .leaf (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_732_ok :
    checkClassRefuted (getClassList 732) specs_732 gt_732 = true := by
  decide +kernel

theorem class_732_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 732)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 732 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 732).length := by
    cases h : getClassList 732
    · simp [h] at hm
    · simp
  have hle : (getClassList 732).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 732) hpos hle specs_732 gt_732 class_732_ok

private def specs_614 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_614 : GTree := (.bc 1 [20, 21, 22, 23, 24, 25, 26, 27, 5, 6, 7, 8, 9, 16, 17, 18, 19] (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 (.pus 9 .leaf))))) (.cons (.pus 7 (.pus 8 .leaf)) (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_614_ok :
    checkClassRefuted (getClassList 614) specs_614 gt_614 = true := by
  decide +kernel

theorem class_614_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 614)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 614 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 614).length := by
    cases h : getClassList 614
    · simp [h] at hm
    · simp
  have hle : (getClassList 614).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 614) hpos hle specs_614 gt_614 class_614_ok

private def specs_447 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_447 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_447_ok :
    checkClassRefuted (getClassList 447) specs_447 gt_447 = true := by
  decide +kernel

theorem class_447_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 447)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 447 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 447).length := by
    cases h : getClassList 447
    · simp [h] at hm
    · simp
  have hle : (getClassList 447).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 447) hpos hle specs_447 gt_447 class_447_ok

private def specs_287 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_287 : GTree := (.pus 4 (.pus 8 .leaf))

private theorem class_287_ok :
    checkClassRefuted (getClassList 287) specs_287 gt_287 = true := by
  decide +kernel

theorem class_287_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 287)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 287 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 287).length := by
    cases h : getClassList 287
    · simp [h] at hm
    · simp
  have hle : (getClassList 287).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 287) hpos hle specs_287 gt_287 class_287_ok

private def specs_14 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_14 : GTree := .leaf

private theorem class_14_ok :
    checkClassRefuted (getClassList 14) specs_14 gt_14 = true := by
  decide +kernel

theorem class_14_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 14)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 14 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 14).length := by
    cases h : getClassList 14
    · simp [h] at hm
    · simp
  have hle : (getClassList 14).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 14) hpos hle specs_14 gt_14 class_14_ok

end Erdos811.C7m10
