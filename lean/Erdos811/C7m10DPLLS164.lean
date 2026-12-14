import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_772 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_772 : GTree := (.bc 2 [26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 6, 7, 8, 9, 10, 11, 12, 13, 22, 23, 24, 25, 3, 4, 5] (.cons (.sp 27 (.pua 7 26 (.pua 8 27 (.pua 11 26 (.pua 12 27 (.pus 13 (.pua 15 26 (.pua 16 27 (.pua 17 26 (.pus 18 (.pua 19 26 (.pua 20 27 (.pus 21 .leaf)))))))))))) (.pus 21 (.pus 20 (.sp 28 (.pus 4 (.pua 7 26 (.pua 8 28 (.pus 9 (.pua 11 26 (.pua 12 28 (.pus 13 (.pua 15 26 (.pus 16 (.pua 17 26 .leaf)))))))))) (.sp 29 (.pua 6 26 (.pus 8 (.pua 9 29 (.pua 10 26 (.pus 12 (.pua 13 29 (.pua 14 26 (.pua 16 26 (.pua 17 29 .leaf))))))))) (.sp 30 (.pus 4 (.pua 6 26 (.pus 8 (.pua 9 30 (.pua 10 26 (.pus 12 (.pua 13 30 (.pua 14 26 (.pus 15 .leaf))))))))) (.sp 31 (.pus 1 (.pus 2 (.pus 4 .leaf))) (.sp 32 (.pus 1 (.pus 2 (.pus 4 .leaf))) (.sp 33 (.pus 1 (.pus 2 .leaf)) (.pus 1 (.pus 4 (.pus 8 (.pus 9 (.pus 12 .leaf)))))))))))))) (.cons (.pus 19 (.pus 21 (.pus 9 (.pus 13 (.pus 20 (.pus 25 (.pus 30 (.pus 32 (.pus 34 (.pus 35 (.pus 1 (.pus 5 .leaf)))))))))))) (.cons (.pus 21 (.pus 17 (.pus 9 (.pus 13 (.pus 25 (.pus 34 (.pus 4 (.pus 15 (.pus 16 (.pus 19 (.pus 20 (.pus 23 .leaf)))))))))))) (.cons (.pus 18 (.pus 20 (.pus 21 (.pus 24 (.pus 8 (.pus 9 (.pus 12 (.pus 13 (.pus 14 (.pus 15 .leaf)))))))))) (.cons (.pus 20 (.pus 16 (.pus 4 (.pus 8 (.pus 12 (.pus 17 (.pus 18 (.pus 21 (.pus 24 (.pus 25 .leaf)))))))))) (.cons (.pus 19 (.pus 4 (.pus 15 (.pus 17 (.pus 18 (.pus 21 (.pus 23 (.pus 25 (.pus 34 .leaf))))))))) (.cons (.pus 4 (.pus 14 (.pus 15 (.pus 18 (.pus 19 (.pus 20 (.pus 22 (.pus 23 .leaf)))))))) (.cons (.pus 15 (.pus 17 (.pus 19 (.pus 21 (.pus 23 (.pus 25 .leaf)))))) (.cons (.pus 14 (.pus 15 (.pus 16 (.pus 17 (.pus 18 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 14 (.pus 15 (.pus 16 .leaf))))) (.cons (.pus 9 (.pus 11 (.pus 12 .leaf))) (.cons (.pus 4 (.pus 5 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))))))

private theorem class_772_ok :
    checkClassRefuted (getClassList 772) specs_772 gt_772 = true := by
  decide +kernel

theorem class_772_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 772)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 772 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 772).length := by
    cases h : getClassList 772
    · simp [h] at hm
    · simp
  have hle : (getClassList 772).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 772) hpos hle specs_772 gt_772 class_772_ok

private def specs_686 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_686 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 16 (.pus 27 (.pus 29 (.pus 5 (.pus 6 (.pus 9 (.pus 10 .leaf))))))) (.cons (.pus 15 (.pus 16 (.pus 18 (.pus 20 (.pus 25 (.pus 27 .leaf)))))) (.cons (.pus 13 (.pus 14 (.pus 16 (.pus 18 (.pus 19 .leaf))))) (.cons (.pus 2 (.pus 6 (.pus 10 (.pus 11 (.pus 13 .leaf))))) (.cons (.pus 2 (.pus 5 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))))

private theorem class_686_ok :
    checkClassRefuted (getClassList 686) specs_686 gt_686 = true := by
  decide +kernel

theorem class_686_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 686)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 686 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 686).length := by
    cases h : getClassList 686
    · simp [h] at hm
    · simp
  have hle : (getClassList 686).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 686) hpos hle specs_686 gt_686 class_686_ok

private def specs_565 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_565 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 (.pus 7 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_565_ok :
    checkClassRefuted (getClassList 565) specs_565 gt_565 = true := by
  decide +kernel

theorem class_565_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 565)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 565 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 565).length := by
    cases h : getClassList 565
    · simp [h] at hm
    · simp
  have hle : (getClassList 565).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 565) hpos hle specs_565 gt_565 class_565_ok

private def specs_473 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_473 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_473_ok :
    checkClassRefuted (getClassList 473) specs_473 gt_473 = true := by
  decide +kernel

theorem class_473_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 473)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 473 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 473).length := by
    cases h : getClassList 473
    · simp [h] at hm
    · simp
  have hle : (getClassList 473).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 473) hpos hle specs_473 gt_473 class_473_ok

private def specs_138 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_138 : GTree := (.pus 5 .leaf)

private theorem class_138_ok :
    checkClassRefuted (getClassList 138) specs_138 gt_138 = true := by
  decide +kernel

theorem class_138_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 138)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 138 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 138).length := by
    cases h : getClassList 138
    · simp [h] at hm
    · simp
  have hle : (getClassList 138).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 138) hpos hle specs_138 gt_138 class_138_ok

private def specs_66 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_66 : GTree := .leaf

private theorem class_66_ok :
    checkClassRefuted (getClassList 66) specs_66 gt_66 = true := by
  decide +kernel

theorem class_66_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 66)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 66 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 66).length := by
    cases h : getClassList 66
    · simp [h] at hm
    · simp
  have hle : (getClassList 66).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 66) hpos hle specs_66 gt_66 class_66_ok

end Erdos811.C7m10
