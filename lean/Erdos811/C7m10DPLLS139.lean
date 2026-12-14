import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_778 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_778 : GTree := (.bc 0 [27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] (.cons (.sp 28 (.pua 8 27 (.pus 9 (.pua 10 27 (.pua 11 28 (.pua 12 27 (.pua 13 28 (.pus 14 (.pua 16 27 (.pua 17 28 (.pus 18 (.pua 20 27 (.pua 21 28 (.pus 22 .leaf))))))))))))) (.sp 29 (.pua 8 27 (.pua 9 29 (.pua 10 27 (.pus 11 (.pua 12 27 (.pua 13 29 (.pus 14 (.pua 16 27 (.pua 17 29 (.pus 18 (.pus 19 (.pua 20 27 .leaf)))))))))))) (.pus 14 (.sp 30 (.pua 7 27 (.pua 9 27 (.pus 10 (.pua 11 27 (.pua 12 30 (.pus 13 (.pua 15 27 (.pus 17 (.pua 18 30 (.pua 19 27 (.pus 20 .leaf))))))))))) (.pus 13 (.sp 31 (.pus 6 (.pua 7 27 (.pua 9 27 (.pua 10 31 (.pua 11 27 (.pus 12 (.pua 15 27 (.pus 17 (.pua 18 31 .leaf))))))))) (.pus 6 (.sp 32 (.pus 1 (.pus 2 (.pus 5 .leaf))) (.sp 33 (.pus 1 (.pus 2 (.pus 5 .leaf))) (.pus 4 (.pus 5 (.pus 9 (.pus 10 (.pus 11 (.pus 12 .leaf))))))))))))))) (.cons (.pus 10 (.pus 14 (.sp 29 (.pus 6 (.pus 8 (.pua 9 29 (.pua 11 28 (.pua 12 28 (.pua 13 28 (.pus 15 (.pus 16 .leaf)))))))) (.pus 18 (.pus 22 (.pus 26 (.pus 33 (.pus 4 (.pus 6 (.pus 8 (.pus 9 (.pus 12 (.pus 13 .leaf))))))))))))) (.cons (.pus 12 (.pus 14 (.pus 18 (.pus 22 (.pus 26 (.pus 35 (.pus 5 (.pus 6 (.pus 8 (.pus 10 (.pus 11 (.pus 13 .leaf)))))))))))) (.cons (.pus 9 (.pus 13 (.pus 4 (.pus 14 (.pus 17 (.pus 21 (.pus 22 (.pus 25 (.pus 26 (.pus 32 (.pus 33 .leaf))))))))))) (.cons (.pus 11 (.pus 13 (.pus 17 (.pus 21 (.pus 25 (.pus 34 (.pus 5 (.pus 6 (.pus 7 (.pus 8 .leaf)))))))))) (.cons (.pus 12 (.pus 5 (.pus 8 (.pus 10 (.pus 11 (.pus 14 (.pus 15 (.pus 16 (.pus 18 .leaf))))))))) (.cons (.pus 5 (.pus 7 (.pus 8 (.pus 9 (.pus 11 (.pus 12 (.pus 13 (.pus 14 .leaf)))))))) (.cons (.pus 4 (.pus 8 (.pus 10 (.pus 12 (.pus 14 (.pus 15 (.pus 16 .leaf))))))) (.cons (.pus 4 (.pus 7 (.pus 8 (.pus 9 (.pus 10 (.pus 11 .leaf)))))) (.cons (.pus 4 (.pus 5 (.pus 7 (.pus 8 (.pus 9 (.pus 10 .leaf)))))) (.cons (.pus 5 (.pus 6 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 4 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_778_ok :
    checkClassRefuted (getClassList 778) specs_778 gt_778 = true := by
  decide +kernel

theorem class_778_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 778)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 778 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 778).length := by
    cases h : getClassList 778
    · simp [h] at hm
    · simp
  have hle : (getClassList 778).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 778) hpos hle specs_778 gt_778 class_778_ok

private def specs_633 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_633 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 5 (.pus 8 (.pus 9 (.pus 10 (.pus 11 (.pus 13 .leaf)))))) (.cons (.pus 2 (.pus 7 (.pus 8 (.pus 10 .leaf)))) (.cons (.pus 5 (.pus 7 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_633_ok :
    checkClassRefuted (getClassList 633) specs_633 gt_633 = true := by
  decide +kernel

theorem class_633_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 633)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 633 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 633).length := by
    cases h : getClassList 633
    · simp [h] at hm
    · simp
  have hle : (getClassList 633).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 633) hpos hle specs_633 gt_633 class_633_ok

private def specs_521 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_521 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 25, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 5 (.pus 8 (.pus 9 .leaf))) (.cons (.pus 4 (.pus 7 .leaf)) (.cons (.pus 4 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_521_ok :
    checkClassRefuted (getClassList 521) specs_521 gt_521 = true := by
  decide +kernel

theorem class_521_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 521)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 521 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 521).length := by
    cases h : getClassList 521
    · simp [h] at hm
    · simp
  have hle : (getClassList 521).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 521) hpos hle specs_521 gt_521 class_521_ok

private def specs_437 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_437 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 5, 6, 7, 8, 14, 15, 16, 17] (.cons .leaf (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_437_ok :
    checkClassRefuted (getClassList 437) specs_437 gt_437 = true := by
  decide +kernel

theorem class_437_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 437)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 437 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 437).length := by
    cases h : getClassList 437
    · simp [h] at hm
    · simp
  have hle : (getClassList 437).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 437) hpos hle specs_437 gt_437 class_437_ok

private def specs_186 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_186 : GTree := (.pus 7 .leaf)

private theorem class_186_ok :
    checkClassRefuted (getClassList 186) specs_186 gt_186 = true := by
  decide +kernel

theorem class_186_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 186)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 186 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 186).length := by
    cases h : getClassList 186
    · simp [h] at hm
    · simp
  have hle : (getClassList 186).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 186) hpos hle specs_186 gt_186 class_186_ok

end Erdos811.C7m10
