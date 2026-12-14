import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_762 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_762 : GTree := (.bc 0 [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (.cons (.sp 26 (.pua 5 25 (.pua 6 26 (.pua 7 26 (.pua 8 25 (.pua 9 25 (.pua 10 26 (.pua 11 26 (.pua 12 25 (.pua 13 25 (.pua 14 25 .leaf)))))))))) (.pus 18 (.sp 27 (.pus 4 (.pua 5 25 (.pua 6 25 (.pua 7 27 (.pua 8 25 (.pua 9 25 (.pua 10 25 (.pua 11 27 (.pua 12 25 (.pua 13 25 (.pua 14 27 .leaf))))))))))) (.sp 28 (.pus 2 (.pus 4 (.pua 5 25 (.pus 6 .leaf)))) (.sp 29 (.pus 4 (.pua 6 25 (.pus 8 (.pua 10 25 (.pus 11 (.pus 12 (.pua 14 29 (.pua 15 25 (.pus 16 (.pus 17 .leaf)))))))))) (.sp 30 (.pus 3 (.pua 6 25 (.pus 7 (.pua 8 30 (.pua 10 25 (.pus 11 (.pua 12 30 .leaf))))))) (.pus 16 (.pus 23 (.pus 4 (.pus 7 (.pus 8 (.pus 10 (.pus 11 (.pus 12 .leaf)))))))))))))) (.cons (.pus 18 (.sp 27 (.pus 1 (.pus 2 (.pus 5 .leaf))) (.sp 28 (.pua 5 26 (.pua 6 26 (.pua 7 28 (.pua 8 26 (.pua 9 26 (.pua 10 26 (.pua 11 28 (.pua 12 26 .leaf)))))))) (.sp 29 (.pus 1 (.pus 2 (.pus 5 .leaf))) (.sp 30 (.pua 5 30 (.pua 6 26 (.pua 7 26 (.pua 8 30 (.pua 9 30 (.pua 10 26 .leaf)))))) (.sp 31 (.pus 1 (.pus 2 (.pua 5 26 (.pus 6 (.pua 7 31 (.pus 8 .leaf)))))) (.pus 1 (.pus 8 (.pus 12 (.pus 13 (.pus 14 .leaf))))))))))) (.cons (.pus 17 (.pus 22 (.pus 6 (.pus 8 (.pus 10 (.pus 12 (.pus 15 (.pus 16 (.pus 18 (.pus 19 (.pus 23 (.pus 24 .leaf)))))))))))) (.cons (.pus 8 (.pus 12 (.pus 17 (.pus 24 (.pus 13 (.pus 18 (.pus 21 (.pus 22 (.pus 29 (.pus 30 .leaf)))))))))) (.cons (.pus 15 (.pus 22 (.pus 6 (.pus 10 (.pus 11 (.pus 12 (.pus 16 (.pus 17 (.pus 18 (.pus 19 .leaf)))))))))) (.cons (.pus 16 (.pus 23 (.pus 7 (.pus 11 (.pus 14 (.pus 15 (.pus 17 (.pus 18 .leaf)))))))) (.cons (.pus 8 (.pus 12 (.pus 13 (.pus 14 (.pus 17 (.pus 18 .leaf)))))) (.cons (.pus 2 (.pus 14 (.pus 16 (.pus 18 (.pus 19 .leaf))))) (.cons (.pus 4 (.pus 8 (.pus 9 (.pus 10 (.pus 12 .leaf))))) (.cons (.pus 3 (.pus 6 (.pus 9 (.pus 10 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))))))

private theorem class_762_ok :
    checkClassRefuted (getClassList 762) specs_762 gt_762 = true := by
  decide +kernel

theorem class_762_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 762)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 762 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 762).length := by
    cases h : getClassList 762
    · simp [h] at hm
    · simp
  have hle : (getClassList 762).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 762) hpos hle specs_762 gt_762 class_762_ok

private def specs_675 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_675 : GTree := (.bc 1 [21, 22, 23, 24, 25, 26, 27, 28, 29, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20] (.cons (.pus 17 (.pus 18 (.pus 26 (.pus 27 (.pus 28 (.pus 29 (.pus 1 .leaf))))))) (.cons (.pus 4 (.pus 13 (.pus 14 (.pus 17 (.pus 18 (.pus 25 (.pus 26 .leaf))))))) (.cons (.pus 4 (.pus 7 (.pus 8 (.pus 10 (.pus 11 (.pus 12 .leaf)))))) (.cons (.pus 3 (.pus 7 (.pus 9 (.pus 11 (.pus 12 .leaf))))) (.cons (.pus 3 (.pus 7 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_675_ok :
    checkClassRefuted (getClassList 675) specs_675 gt_675 = true := by
  decide +kernel

theorem class_675_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 675)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 675 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 675).length := by
    cases h : getClassList 675
    · simp [h] at hm
    · simp
  have hle : (getClassList 675).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 675) hpos hle specs_675 gt_675 class_675_ok

private def specs_571 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_571 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 26, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 .leaf)))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_571_ok :
    checkClassRefuted (getClassList 571) specs_571 gt_571 = true := by
  decide +kernel

theorem class_571_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 571)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 571 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 571).length := by
    cases h : getClassList 571
    · simp [h] at hm
    · simp
  have hle : (getClassList 571).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 571) hpos hle specs_571 gt_571 class_571_ok

private def specs_258 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_258 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_258_ok :
    checkClassRefuted (getClassList 258) specs_258 gt_258 = true := by
  decide +kernel

theorem class_258_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 258)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 258 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 258).length := by
    cases h : getClassList 258
    · simp [h] at hm
    · simp
  have hle : (getClassList 258).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 258) hpos hle specs_258 gt_258 class_258_ok

private def specs_141 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_141 : GTree := (.pus 3 .leaf)

private theorem class_141_ok :
    checkClassRefuted (getClassList 141) specs_141 gt_141 = true := by
  decide +kernel

theorem class_141_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 141)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 141 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 141).length := by
    cases h : getClassList 141
    · simp [h] at hm
    · simp
  have hle : (getClassList 141).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 141) hpos hle specs_141 gt_141 class_141_ok

private def specs_72 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_72 : GTree := .leaf

private theorem class_72_ok :
    checkClassRefuted (getClassList 72) specs_72 gt_72 = true := by
  decide +kernel

theorem class_72_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 72)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 72 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 72).length := by
    cases h : getClassList 72
    · simp [h] at hm
    · simp
  have hle : (getClassList 72).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 72) hpos hle specs_72 gt_72 class_72_ok

end Erdos811.C7m10
