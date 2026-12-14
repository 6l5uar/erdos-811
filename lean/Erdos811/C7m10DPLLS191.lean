import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_766 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_766 : GTree := (.bc 0 [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (.cons (.sp 26 (.pua 6 25 (.pus 7 (.pua 8 25 (.pua 9 26 (.pua 10 25 (.pua 11 26 (.pus 12 (.pua 14 25 (.pua 15 26 (.pua 16 25 .leaf)))))))))) (.pus 12 (.pus 11 (.sp 27 (.pus 3 (.pus 4 (.pua 6 25 (.pua 7 27 (.pua 8 25 (.pus 9 (.pua 10 25 .leaf))))))) (.pus 3 (.pus 4 (.pus 2 (.sp 28 (.pua 5 25 (.pua 7 25 (.pus 8 (.pua 9 25 (.pua 10 28 .leaf))))) (.pus 7 (.pus 8 (.pus 9 (.pus 10 (.pus 15 .leaf))))))))))))) (.cons (.pus 8 (.pus 12 (.sp 27 (.pus 4 (.pus 6 (.pua 7 27 (.pua 9 26 (.pua 10 26 (.pua 11 26 (.pus 13 .leaf))))))) (.sp 28 (.pus 4 (.pua 5 26 (.pua 6 28 (.pua 7 26 (.pua 9 26 (.pua 10 28 (.pua 11 26 .leaf))))))) (.sp 29 (.pus 4 .leaf) (.pus 4 (.pus 6 (.pus 7 (.pus 10 (.pus 11 (.pus 14 .leaf))))))))))) (.cons (.pus 10 (.pus 12 (.pus 16 (.pus 20 (.pus 24 (.pus 28 (.pus 31 (.pus 33 (.pus 34 (.pus 3 .leaf)))))))))) (.cons (.pus 7 (.pus 11 (.sp 29 (.pus 4 (.pus 5 (.pus 6 (.pua 8 29 (.pua 9 28 .leaf))))) (.pus 4 (.pus 5 (.pus 8 (.pus 9 (.pus 12 (.pus 13 .leaf))))))))) (.cons (.pus 9 (.pus 11 (.pus 15 (.pus 19 (.pus 23 (.pus 24 (.pus 31 (.pus 32 .leaf)))))))) (.cons (.pus 3 (.pus 9 (.pus 10 (.pus 11 (.pus 12 (.pus 15 (.pus 16 (.pus 17 .leaf)))))))) (.cons (.pus 1 (.pus 4 (.pus 7 (.pus 8 (.pus 11 (.pus 12 (.pus 13 .leaf))))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 (.pus 7 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 3 (.pus 5 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_766_ok :
    checkClassRefuted (getClassList 766) specs_766 gt_766 = true := by
  decide +kernel

theorem class_766_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 766)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 766 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 766).length := by
    cases h : getClassList 766
    · simp [h] at hm
    · simp
  have hle : (getClassList 766).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 766) hpos hle specs_766 gt_766 class_766_ok

private def specs_723 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_723 : GTree := (.bc 0 [23, 24, 25, 26, 27, 28, 29, 30, 31, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] (.cons (.pus 3 (.pus 4 (.pus 8 (.pus 9 (.pus 10 (.pus 13 (.pus 14 (.pus 17 (.pus 18 .leaf))))))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 (.pus 9 (.pus 10 (.pus 12 (.pus 13 .leaf)))))))) (.cons (.pus 4 (.pus 9 (.pus 10 (.pus 13 (.pus 14 (.pus 17 (.pus 18 (.pus 20 .leaf)))))))) (.cons (.pus 5 (.pus 7 (.pus 8 (.pus 10 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 8 (.pus 9 (.pus 10 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_723_ok :
    checkClassRefuted (getClassList 723) specs_723 gt_723 = true := by
  decide +kernel

theorem class_723_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 723)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 723 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 723).length := by
    cases h : getClassList 723
    · simp [h] at hm
    · simp
  have hle : (getClassList 723).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 723) hpos hle specs_723 gt_723 class_723_ok

private def specs_612 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_612 : GTree := (.bc 1 [19, 20, 21, 22, 23, 24, 25, 26, 27, 5, 6, 7, 8, 15, 16, 17, 18] (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 8 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 7 .leaf)))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_612_ok :
    checkClassRefuted (getClassList 612) specs_612 gt_612 = true := by
  decide +kernel

theorem class_612_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 612)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 612 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 612).length := by
    cases h : getClassList 612
    · simp [h] at hm
    · simp
  have hle : (getClassList 612).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 612) hpos hle specs_612 gt_612 class_612_ok

private def specs_483 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_483 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 2 (.pus 5 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_483_ok :
    checkClassRefuted (getClassList 483) specs_483 gt_483 = true := by
  decide +kernel

theorem class_483_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 483)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 483 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 483).length := by
    cases h : getClassList 483
    · simp [h] at hm
    · simp
  have hle : (getClassList 483).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 483) hpos hle specs_483 gt_483 class_483_ok

private def specs_295 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_295 : GTree := (.bc 1 [16, 17, 18, 19, 20, 21, 22, 5, 6, 7, 14, 15] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))

private theorem class_295_ok :
    checkClassRefuted (getClassList 295) specs_295 gt_295 = true := by
  decide +kernel

theorem class_295_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 295)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 295 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 295).length := by
    cases h : getClassList 295
    · simp [h] at hm
    · simp
  have hle : (getClassList 295).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 295) hpos hle specs_295 gt_295 class_295_ok

private def specs_79 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_79 : GTree := .leaf

private theorem class_79_ok :
    checkClassRefuted (getClassList 79) specs_79 gt_79 = true := by
  decide +kernel

theorem class_79_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 79)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 79 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 79).length := by
    cases h : getClassList 79
    · simp [h] at hm
    · simp
  have hle : (getClassList 79).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 79) hpos hle specs_79 gt_79 class_79_ok

end Erdos811.C7m10
