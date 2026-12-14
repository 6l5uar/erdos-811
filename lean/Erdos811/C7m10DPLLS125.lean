import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_773 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_773 : GTree := (.bc 2 [26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 6, 7, 8, 9, 10, 11, 12, 13, 22, 23, 24, 25, 3, 4, 5] (.cons (.pus 20 (.pus 21 (.sp 27 (.pua 7 26 (.pua 8 27 (.pua 9 26 (.pua 11 26 (.pua 12 27 (.pua 13 26 (.pus 14 (.pua 15 26 .leaf)))))))) (.sp 28 (.pus 1 (.pua 7 26 (.pus 8 (.pua 9 26 (.pua 11 26 (.pus 12 (.pua 13 26 .leaf))))))) (.sp 29 (.pus 2 (.pua 6 26 (.pua 8 26 (.pus 9 (.pua 10 26 (.pua 12 26 (.pus 13 .leaf))))))) (.sp 30 (.pus 2 (.pua 6 26 (.pua 8 26 (.pua 9 30 (.pua 10 26 (.pus 11 .leaf)))))) (.sp 31 (.pua 6 26 (.pua 7 26 (.pua 8 31 (.pua 9 26 (.pua 10 26 (.pua 11 26 .leaf)))))) (.pus 18 (.pus 19 (.pus 9 (.pus 12 (.pus 13 .leaf)))))))))))) (.cons (.sp 28 (.pus 5 (.pus 7 (.pua 8 27 (.pua 9 28 (.pus 11 (.pua 12 27 (.pua 13 28 (.pus 15 (.pua 16 27 (.pua 17 27 (.pua 18 28 (.pua 19 28 .leaf)))))))))))) (.pus 21 (.pus 19 (.sp 29 (.pus 5 (.pua 6 27 (.pua 7 29 (.pua 8 27 (.pua 9 29 (.pua 10 27 (.pua 11 29 (.pua 12 27 .leaf)))))))) (.sp 30 (.pus 1 (.pus 2 (.pus 5 .leaf))) (.pus 5 (.sp 31 (.pus 4 (.pua 6 27 (.pua 7 27 (.pus 9 (.pua 10 27 (.pua 11 27 (.pus 12 .leaf))))))) (.pus 9 (.pus 13 (.pus 15 (.pus 17 (.pus 18 (.pus 20 .leaf))))))))))))) (.cons (.pus 21 (.pus 17 (.pus 5 (.sp 29 (.pus 1 (.pus 2 .leaf)) (.pus 4 (.sp 30 (.pua 6 28 (.pua 7 30 (.pua 8 28 (.pua 9 30 (.pua 10 28 (.pua 11 30 .leaf)))))) (.sp 31 (.pus 1 (.pus 2 .leaf)) (.pus 2 (.pus 15 (.pus 16 (.pus 19 (.pus 20 .leaf)))))))))))) (.cons (.sp 30 (.pus 5 (.pus 6 (.pua 8 29 (.pua 9 30 (.pus 10 (.pua 12 29 (.pua 13 30 (.pus 14 (.pus 15 (.pua 16 29 .leaf)))))))))) (.pus 5 (.pus 18 (.pus 20 (.pus 3 (.sp 31 (.pua 6 29 (.pua 7 29 (.pua 8 31 (.pua 9 29 (.pua 10 29 (.pua 11 29 .leaf)))))) (.pus 1 (.pus 19 (.pus 21 (.pus 22 (.pus 25 .leaf))))))))))) (.cons (.pus 20 (.pus 16 (.pus 5 (.sp 31 (.pus 1 (.pus 2 .leaf)) (.pus 14 (.pus 21 (.pus 24 (.pus 32 (.pus 1 (.pus 2 .leaf)))))))))) (.cons (.pus 18 (.pus 19 (.pus 20 (.pus 21 (.pus 25 (.pus 33 (.pus 34 (.pus 1 .leaf)))))))) (.cons (.pus 15 (.pus 19 (.pus 5 (.pus 7 (.pus 9 (.pus 11 (.pus 13 (.pus 14 .leaf)))))))) (.cons (.pus 16 (.pus 17 (.pus 20 (.pus 21 (.pus 22 (.pus 24 .leaf)))))) (.cons (.pus 5 (.pus 14 (.pus 15 (.pus 16 (.pus 17 (.pus 18 .leaf)))))) (.cons (.pus 14 (.pus 15 (.pus 16 (.pus 17 (.pus 18 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))))))

private theorem class_773_ok :
    checkClassRefuted (getClassList 773) specs_773 gt_773 = true := by
  decide +kernel

theorem class_773_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 773)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 773 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 773).length := by
    cases h : getClassList 773
    · simp [h] at hm
    · simp
  have hle : (getClassList 773).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 773) hpos hle specs_773 gt_773 class_773_ok

private def specs_605 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_605 : GTree := (.bc 2 [19, 20, 21, 22, 23, 24, 25, 26, 27, 5, 6, 7, 8, 15, 16, 17, 18, 3, 4] (.cons (.pus 6 (.pus 8 (.pus 10 (.pus 11 (.pus 12 .leaf))))) (.cons (.pus 1 (.pus 4 (.pus 11 (.pus 12 (.pus 13 .leaf))))) (.cons (.pus 4 (.pus 6 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 .leaf)))) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_605_ok :
    checkClassRefuted (getClassList 605) specs_605 gt_605 = true := by
  decide +kernel

theorem class_605_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 605)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 605 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 605).length := by
    cases h : getClassList 605
    · simp [h] at hm
    · simp
  have hle : (getClassList 605).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 605) hpos hle specs_605 gt_605 class_605_ok

private def specs_543 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_543 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 1 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_543_ok :
    checkClassRefuted (getClassList 543) specs_543 gt_543 = true := by
  decide +kernel

theorem class_543_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 543)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 543 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 543).length := by
    cases h : getClassList 543
    · simp [h] at hm
    · simp
  have hle : (getClassList 543).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 543) hpos hle specs_543 gt_543 class_543_ok

private def specs_336 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_336 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_336_ok :
    checkClassRefuted (getClassList 336) specs_336 gt_336 = true := by
  decide +kernel

theorem class_336_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 336)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 336 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 336).length := by
    cases h : getClassList 336
    · simp [h] at hm
    · simp
  have hle : (getClassList 336).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 336) hpos hle specs_336 gt_336 class_336_ok

private def specs_42 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_42 : GTree := .leaf

private theorem class_42_ok :
    checkClassRefuted (getClassList 42) specs_42 gt_42 = true := by
  decide +kernel

theorem class_42_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 42)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 42 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 42).length := by
    cases h : getClassList 42
    · simp [h] at hm
    · simp
  have hle : (getClassList 42).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 42) hpos hle specs_42 gt_42 class_42_ok

end Erdos811.C7m10
