import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_755 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_755 : GTree := (.bc 0 [25, 26, 27, 28, 29, 30, 31, 32, 33, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (.cons (.pus 3 (.pus 4 (.sp 26 (.pua 6 25 (.pua 7 26 (.pua 8 25 (.pua 9 26 (.pua 10 25 (.pus 11 .leaf)))))) (.sp 27 (.pua 6 25 (.pus 7 (.pua 8 25 (.pus 9 (.pua 10 25 (.pus 11 (.pua 12 25 .leaf))))))) (.pus 7 (.pus 8 (.pus 9 (.pus 10 (.pus 14 (.pus 15 (.pus 16 .leaf))))))))))) (.cons (.pus 2 (.pus 4 (.sp 27 (.pus 6 (.pua 7 26 (.pua 8 26 (.pua 9 26 (.pua 10 26 (.pus 11 (.pus 12 .leaf))))))) (.pus 6 (.pus 8 (.pus 10 (.pus 12 (.pus 13 (.pus 15 (.pus 16 .leaf)))))))))) (.cons (.pus 8 (.pus 10 (.pus 15 (.pus 16 (.pus 20 (.pus 24 (.pus 28 (.pus 30 (.pus 31 (.pus 33 .leaf)))))))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 7 (.pus 9 (.pus 11 (.pus 13 (.pus 14 .leaf)))))))) (.cons (.pus 3 (.pus 7 (.pus 9 (.pus 14 (.pus 15 (.pus 16 (.pus 17 (.pus 19 .leaf)))))))) (.cons (.pus 5 (.pus 6 (.pus 9 (.pus 10 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 (.pus 7 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 5 (.pus 6 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 3 (.pus 5 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))))

private theorem class_755_ok :
    checkClassRefuted (getClassList 755) specs_755 gt_755 = true := by
  decide +kernel

theorem class_755_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 755)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 755 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 755).length := by
    cases h : getClassList 755
    · simp [h] at hm
    · simp
  have hle : (getClassList 755).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 755) hpos hle specs_755 gt_755 class_755_ok

private def specs_738 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_738 : GTree := (.bc 1 [24, 25, 26, 27, 28, 29, 30, 31, 32, 5, 6, 7, 8, 9, 16, 17, 18, 19, 20, 21, 22, 23] (.cons (.pus 3 (.pus 4 (.pus 13 (.pus 14 (.pus 15 (.pus 18 (.pus 19 (.pus 22 (.pus 23 (.pus 25 .leaf)))))))))) (.cons (.pus 11 (.pus 12 (.pus 14 (.pus 15 (.pus 17 (.pus 19 (.pus 21 .leaf))))))) (.cons (.pus 9 (.pus 14 (.pus 15 (.pus 19 (.pus 22 (.pus 23 (.pus 27 (.pus 29 .leaf)))))))) (.cons (.pus 2 (.pus 4 (.pus 5 (.pus 7 (.pus 8 (.pus 10 (.pus 12 .leaf))))))) (.cons (.pus 4 (.pus 7 (.pus 8 (.pus 10 (.pus 13 (.pus 14 (.pus 15 .leaf))))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 (.pus 8 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 (.pus 4 .leaf))) (.cons (.pus 3 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_738_ok :
    checkClassRefuted (getClassList 738) specs_738 gt_738 = true := by
  decide +kernel

theorem class_738_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 738)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 738 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 738).length := by
    cases h : getClassList 738
    · simp [h] at hm
    · simp
  have hle : (getClassList 738).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 738) hpos hle specs_738 gt_738 class_738_ok

private def specs_665 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_665 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 2 (.pus 3 (.pus 6 (.pus 7 (.pus 9 (.pus 10 .leaf)))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 3 (.pus 6 (.pus 7 .leaf))) (.cons (.pus 2 (.pus 5 .leaf)) (.cons (.pus 1 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_665_ok :
    checkClassRefuted (getClassList 665) specs_665 gt_665 = true := by
  decide +kernel

theorem class_665_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 665)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 665 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 665).length := by
    cases h : getClassList 665
    · simp [h] at hm
    · simp
  have hle : (getClassList 665).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 665) hpos hle specs_665 gt_665 class_665_ok

private def specs_545 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_545 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 1 (.pus 6 (.pus 7 .leaf))) (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_545_ok :
    checkClassRefuted (getClassList 545) specs_545 gt_545 = true := by
  decide +kernel

theorem class_545_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 545)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 545 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 545).length := by
    cases h : getClassList 545
    · simp [h] at hm
    · simp
  have hle : (getClassList 545).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 545) hpos hle specs_545 gt_545 class_545_ok

private def specs_345 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_345 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_345_ok :
    checkClassRefuted (getClassList 345) specs_345 gt_345 = true := by
  decide +kernel

theorem class_345_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 345)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 345 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 345).length := by
    cases h : getClassList 345
    · simp [h] at hm
    · simp
  have hle : (getClassList 345).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 345) hpos hle specs_345 gt_345 class_345_ok

private def specs_170 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_170 : GTree := (.pus 5 .leaf)

private theorem class_170_ok :
    checkClassRefuted (getClassList 170) specs_170 gt_170 = true := by
  decide +kernel

theorem class_170_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 170)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 170 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 170).length := by
    cases h : getClassList 170
    · simp [h] at hm
    · simp
  have hle : (getClassList 170).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 170) hpos hle specs_170 gt_170 class_170_ok

private def specs_122 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_122 : GTree := .leaf

private theorem class_122_ok :
    checkClassRefuted (getClassList 122) specs_122 gt_122 = true := by
  decide +kernel

theorem class_122_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 122)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 122 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 122).length := by
    cases h : getClassList 122
    · simp [h] at hm
    · simp
  have hle : (getClassList 122).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 122) hpos hle specs_122 gt_122 class_122_ok

end Erdos811.C7m10
