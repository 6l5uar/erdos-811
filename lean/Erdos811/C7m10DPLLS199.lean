import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_757 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_757 : GTree := (.bc 0 [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (.cons (.sp 26 (.pua 8 25 (.pua 9 26 (.pua 12 25 (.pua 13 26 (.pus 14 (.pua 16 25 (.pua 17 26 (.pua 18 25 (.pua 19 26 (.pus 20 (.pus 21 .leaf))))))))))) (.sp 27 (.pua 8 25 (.pua 9 27 (.pua 12 25 (.pua 13 27 (.pus 14 (.pua 16 25 (.pus 17 (.pua 18 25 (.pua 19 27 (.pus 20 .leaf)))))))))) (.pus 20 (.sp 28 (.pua 7 25 (.pus 9 (.pua 10 28 (.pua 11 25 (.pus 13 (.pua 14 28 (.pua 15 25 (.pus 16 (.pua 17 25 .leaf))))))))) (.pus 19 (.pus 10 (.pus 13 (.pus 14 (.pus 23 (.pus 24 (.pus 30 (.pus 31 (.pus 32 .leaf))))))))))))) (.cons (.pus 20 (.pus 10 (.pus 14 (.pus 24 (.pus 29 (.pus 31 (.pus 33 (.pus 34 (.pus 1 (.pus 4 (.pus 6 .leaf))))))))))) (.cons (.pus 10 (.pus 14 (.pus 18 (.pus 20 (.pus 24 (.pus 28 (.pus 31 (.pus 33 (.pus 34 (.pus 1 .leaf)))))))))) (.cons (.pus 19 (.pus 4 (.pus 9 (.pus 13 (.pus 14 (.pus 17 (.pus 20 (.pus 23 (.pus 24 .leaf))))))))) (.cons (.pus 9 (.pus 13 (.pus 17 (.pus 18 (.pus 19 (.pus 20 (.pus 23 (.pus 24 .leaf)))))))) (.cons (.pus 5 (.pus 16 (.pus 18 (.pus 20 (.pus 22 (.pus 24 (.pus 33 .leaf))))))) (.cons (.pus 5 (.pus 15 (.pus 16 (.pus 17 (.pus 18 (.pus 19 .leaf)))))) (.cons (.pus 4 (.pus 8 (.pus 10 (.pus 11 (.pus 12 .leaf))))) (.cons (.pus 4 (.pus 7 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 5 (.pus 7 .leaf)))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))))

private theorem class_757_ok :
    checkClassRefuted (getClassList 757) specs_757 gt_757 = true := by
  decide +kernel

theorem class_757_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 757)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 757 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 757).length := by
    cases h : getClassList 757
    · simp [h] at hm
    · simp
  have hle : (getClassList 757).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 757) hpos hle specs_757 gt_757 class_757_ok

private def specs_731 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_731 : GTree := (.bc 0 [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (.cons (.pus 17 (.pus 28 (.pus 30 (.pus 31 (.pus 6 (.pus 7 (.pus 10 (.pus 11 .leaf)))))))) (.cons (.pus 7 (.pus 11 (.pus 16 (.pus 21 (.pus 26 (.pus 29 (.pus 30 (.pus 31 .leaf)))))))) (.cons (.pus 1 (.sp 25 .leaf (.pus 13 (.pus 16 (.pus 17 (.pus 19 (.pus 20 .leaf))))))) (.cons (.pus 3 (.pus 15 (.pus 17 (.pus 18 (.pus 21 (.pus 28 .leaf)))))) (.cons (.pus 6 (.pus 10 (.pus 12 (.pus 14 (.pus 15 .leaf))))) (.cons (.pus 2 (.pus 7 (.pus 11 (.pus 12 (.pus 13 .leaf))))) (.cons (.pus 5 (.pus 7 (.pus 9 (.pus 11 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))))

private theorem class_731_ok :
    checkClassRefuted (getClassList 731) specs_731 gt_731 = true := by
  decide +kernel

theorem class_731_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 731)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 731 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 731).length := by
    cases h : getClassList 731
    · simp [h] at hm
    · simp
  have hle : (getClassList 731).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 731) hpos hle specs_731 gt_731 class_731_ok

private def specs_607 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_607 : GTree := (.bc 1 [19, 20, 21, 22, 23, 24, 25, 26, 27, 5, 6, 7, 8, 15, 16, 17, 18] (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 (.pus 10 (.pus 11 (.pus 12 .leaf))))))) (.cons (.pus 4 (.pus 7 (.pus 8 (.pus 10 (.pus 11 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 1 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_607_ok :
    checkClassRefuted (getClassList 607) specs_607 gt_607 = true := by
  decide +kernel

theorem class_607_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 607)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 607 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 607).length := by
    cases h : getClassList 607
    · simp [h] at hm
    · simp
  have hle : (getClassList 607).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 607) hpos hle specs_607 gt_607 class_607_ok

private def specs_534 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_534 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_534_ok :
    checkClassRefuted (getClassList 534) specs_534 gt_534 = true := by
  decide +kernel

theorem class_534_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 534)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 534 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 534).length := by
    cases h : getClassList 534
    · simp [h] at hm
    · simp
  have hle : (getClassList 534).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 534) hpos hle specs_534 gt_534 class_534_ok

private def specs_322 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_322 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14, 15] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_322_ok :
    checkClassRefuted (getClassList 322) specs_322 gt_322 = true := by
  decide +kernel

theorem class_322_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 322)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 322 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 322).length := by
    cases h : getClassList 322
    · simp [h] at hm
    · simp
  have hle : (getClassList 322).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 322) hpos hle specs_322 gt_322 class_322_ok

private def specs_25 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_25 : GTree := .leaf

private theorem class_25_ok :
    checkClassRefuted (getClassList 25) specs_25 gt_25 = true := by
  decide +kernel

theorem class_25_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 25)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 25 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 25).length := by
    cases h : getClassList 25
    · simp [h] at hm
    · simp
  have hle : (getClassList 25).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 25) hpos hle specs_25 gt_25 class_25_ok

end Erdos811.C7m10
