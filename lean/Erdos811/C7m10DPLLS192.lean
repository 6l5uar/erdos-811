import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_775 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_775 : GTree := (.bc 0 [26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] (.cons (.pus 4 (.pus 21 (.sp 27 (.pua 7 26 (.pua 8 27 (.pus 9 (.pua 10 27 (.pua 11 26 (.pua 13 26 (.pua 14 27 .leaf))))))) (.sp 28 (.pua 7 26 (.pus 8 (.pua 9 28 (.pus 10 (.pua 11 26 (.pus 12 .leaf)))))) (.sp 29 (.pua 6 26 (.pua 8 29 (.pus 9 (.pua 10 26 (.pus 11 (.pua 12 26 .leaf)))))) (.pus 9 (.sp 30 (.pua 6 26 (.pus 8 (.pua 10 26 (.pua 11 30 .leaf)))) (.pus 8 (.pus 18 (.pus 19 (.pus 20 .leaf))))))))))) (.cons (.pus 11 (.pus 20 (.pus 21 (.pus 25 (.pus 30 (.pus 33 (.pus 34 (.pus 35 (.pus 2 (.pus 6 .leaf)))))))))) (.cons (.pus 19 (.pus 21 (.pus 2 (.pus 4 (.pus 7 (.pus 29 (.pus 31 (.pus 34 (.pus 35 (.pus 8 .leaf)))))))))) (.cons (.sp 30 (.pus 6 (.pus 7 (.pua 8 29 (.pua 9 30 (.pua 10 29 (.pua 11 30 .leaf)))))) (.sp 31 (.pua 6 29 (.pua 7 29 (.pua 8 29 (.pua 9 29 (.pua 10 31 (.pua 11 29 .leaf)))))) (.pus 9 (.pus 20 (.pus 21 (.pus 22 (.pus 25 .leaf))))))) (.cons (.pus 4 (.pus 10 (.pus 18 (.pus 19 (.pus 24 (.pus 31 (.pus 32 .leaf))))))) (.cons (.pus 3 (.pus 9 (.pus 20 (.pus 1 (.pus 5 (.pus 11 (.pus 15 (.pus 16 (.pus 17 .leaf))))))))) (.cons (.pus 3 (.pus 7 (.pus 11 (.pus 13 (.pus 15 (.pus 16 (.pus 17 (.pus 19 .leaf)))))))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 (.pus 8 (.pus 9 (.pus 10 .leaf))))))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 (.pus 6 (.pus 7 .leaf)))))) (.cons (.pus 3 (.pus 17 (.pus 23 (.pus 1 (.pus 4 (.pus 5 .leaf)))))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons .leaf (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))))

private theorem class_775_ok :
    checkClassRefuted (getClassList 775) specs_775 gt_775 = true := by
  decide +kernel

theorem class_775_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 775)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 775 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 775).length := by
    cases h : getClassList 775
    · simp [h] at hm
    · simp
  have hle : (getClassList 775).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 775) hpos hle specs_775 gt_775 class_775_ok

private def specs_733 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_733 : GTree := (.bc 0 [23, 24, 25, 26, 27, 28, 29, 30, 31, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] (.cons (.pus 3 (.pus 13 (.pus 19 (.pus 28 (.pus 30 (.pus 31 (.pus 1 (.pus 7 (.pus 8 .leaf))))))))) (.cons (.pus 8 (.pus 9 (.pus 12 (.pus 13 (.pus 17 (.pus 18 (.pus 19 (.pus 21 .leaf)))))))) (.cons (.pus 1 (.pus 6 (.pus 8 (.pus 9 (.pus 11 (.pus 12 .leaf)))))) (.cons (.pus 3 (.pus 7 (.pus 9 (.pus 12 (.pus 13 (.pus 14 (.pus 16 .leaf))))))) (.cons (.pus 2 (.pus 3 (.pus 5 (.pus 7 (.pus 9 .leaf))))) (.cons (.pus 6 (.pus 8 (.pus 9 (.pus 11 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_733_ok :
    checkClassRefuted (getClassList 733) specs_733 gt_733 = true := by
  decide +kernel

theorem class_733_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 733)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 733 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 733).length := by
    cases h : getClassList 733
    · simp [h] at hm
    · simp
  have hle : (getClassList 733).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 733) hpos hle specs_733 gt_733 class_733_ok

private def specs_600 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_600 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 4 (.pus 9 (.pus 11 (.pus 12 (.pus 13 (.pus 14 .leaf)))))) (.cons (.pus 5 (.pus 7 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 4 (.pus 5 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 3 (.pus 6 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_600_ok :
    checkClassRefuted (getClassList 600) specs_600 gt_600 = true := by
  decide +kernel

theorem class_600_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 600)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 600 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 600).length := by
    cases h : getClassList 600
    · simp [h] at hm
    · simp
  have hle : (getClassList 600).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 600) hpos hle specs_600 gt_600 class_600_ok

private def specs_402 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_402 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 23, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 (.pus 4 .leaf))) (.cons (.pus 3 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_402_ok :
    checkClassRefuted (getClassList 402) specs_402 gt_402 = true := by
  decide +kernel

theorem class_402_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 402)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 402 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 402).length := by
    cases h : getClassList 402
    · simp [h] at hm
    · simp
  have hle : (getClassList 402).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 402) hpos hle specs_402 gt_402 class_402_ok

private def specs_351 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_351 : GTree := (.pus 6 (.pus 7 (.pus 8 .leaf)))

private theorem class_351_ok :
    checkClassRefuted (getClassList 351) specs_351 gt_351 = true := by
  decide +kernel

theorem class_351_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 351)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 351 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 351).length := by
    cases h : getClassList 351
    · simp [h] at hm
    · simp
  have hle : (getClassList 351).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 351) hpos hle specs_351 gt_351 class_351_ok

private def specs_252 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_252 : GTree := (.pus 5 .leaf)

private theorem class_252_ok :
    checkClassRefuted (getClassList 252) specs_252 gt_252 = true := by
  decide +kernel

theorem class_252_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 252)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 252 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 252).length := by
    cases h : getClassList 252
    · simp [h] at hm
    · simp
  have hle : (getClassList 252).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 252) hpos hle specs_252 gt_252 class_252_ok

end Erdos811.C7m10
