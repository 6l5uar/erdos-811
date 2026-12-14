import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

private def specs_787 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_787 : GTree := (.bc 0 [29, 30, 31, 32, 33, 34, 35, 36, 37, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (.cons (.pus 16 (.pus 13 (.sp 30 (.pus 2 (.pus 4 (.pus 6 (.pus 8 (.pua 10 29 (.pua 11 30 (.pus 12 (.pus 14 (.pua 15 29 (.pus 17 .leaf)))))))))) (.pus 2 (.pus 4 (.pus 6 (.pus 8 (.pus 12 (.pus 14 (.pus 15 (.pus 19 (.pus 20 (.pus 23 .leaf))))))))))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 8 (.pus 12 (.pus 13 (.pus 14 (.pus 15 (.pus 16 (.pus 19 (.pus 20 (.pus 22 .leaf)))))))))))) (.cons (.pus 10 (.pus 11 (.pus 15 (.pus 16 (.pus 18 (.pus 20 (.pus 22 .leaf))))))) (.cons (.pus 13 (.pus 14 (.pus 15 (.pus 16 (.pus 19 (.pus 20 (.pus 23 (.pus 24 (.pus 27 (.pus 28 (.pus 34 .leaf))))))))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 8 (.pus 9 (.pus 13 (.pus 14 (.pus 15 (.pus 16 .leaf))))))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 7 (.pus 9 (.pus 10 (.pus 11 (.pus 12 .leaf)))))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 7 (.pus 9 (.pus 10 (.pus 11 .leaf))))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 7 (.pus 9 (.pus 10 .leaf)))))) (.cons (.pus 9 (.pus 10 (.pus 11 (.pus 12 (.pus 13 (.pus 14 .leaf)))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 8 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_787_ok :
    checkClassRefuted (getClassList 787) specs_787 gt_787 = true := by
  decide +kernel

theorem class_787_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 787)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 787 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 787).length := by
    cases h : getClassList 787
    · simp [h] at hm
    · simp
  have hle : (getClassList 787).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 787) hpos hle specs_787 gt_787 class_787_ok

theorem cutslice_809_20_1_ok :
    checkCutSlice (getClassList 809) apAnc_809 20 ((specs_809.drop 20).take 1) = true := by
  decide +kernel

private def specs_658 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_658 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 8 (.pus 11 (.pus 12 (.pus 13 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 2 (.pus 5 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 3 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_658_ok :
    checkClassRefuted (getClassList 658) specs_658 gt_658 = true := by
  decide +kernel

theorem class_658_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 658)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 658 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 658).length := by
    cases h : getClassList 658
    · simp [h] at hm
    · simp
  have hle : (getClassList 658).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 658) hpos hle specs_658 gt_658 class_658_ok

private def specs_496 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_496 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 1 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 (.pus 4 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_496_ok :
    checkClassRefuted (getClassList 496) specs_496 gt_496 = true := by
  decide +kernel

theorem class_496_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 496)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 496 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 496).length := by
    cases h : getClassList 496
    · simp [h] at hm
    · simp
  have hle : (getClassList 496).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 496) hpos hle specs_496 gt_496 class_496_ok

private def specs_303 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_303 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 10, 11, 12, 13, 14, 15] (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))

private theorem class_303_ok :
    checkClassRefuted (getClassList 303) specs_303 gt_303 = true := by
  decide +kernel

theorem class_303_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 303)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 303 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 303).length := by
    cases h : getClassList 303
    · simp [h] at hm
    · simp
  have hle : (getClassList 303).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 303) hpos hle specs_303 gt_303 class_303_ok

private def specs_116 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_116 : GTree := .leaf

private theorem class_116_ok :
    checkClassRefuted (getClassList 116) specs_116 gt_116 = true := by
  decide +kernel

theorem class_116_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 116)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 116 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 116).length := by
    cases h : getClassList 116
    · simp [h] at hm
    · simp
  have hle : (getClassList 116).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 116) hpos hle specs_116 gt_116 class_116_ok

end Erdos811.C7m10
