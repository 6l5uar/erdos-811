import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_735 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_735 : GTree := (.bc 0 [24, 25, 26, 27, 28, 29, 30, 31, 32, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] (.cons (.sp 25 (.pus 1 (.pus 2 (.pua 7 24 (.pua 8 25 (.pua 9 24 (.pus 10 (.pua 11 24 .leaf))))))) (.sp 26 (.pus 1 (.pus 2 (.pua 7 24 (.pus 8 (.pua 9 24 (.pus 10 .leaf)))))) (.sp 27 (.pus 1 (.pus 2 (.pua 6 24 (.pua 8 24 (.pus 9 (.pua 10 24 .leaf)))))) (.pus 18 (.pus 19 (.pus 1 (.pus 2 (.pus 8 (.pus 9 .leaf))))))))) (.cons (.pus 19 (.pus 9 (.pus 13 (.pus 15 (.pus 23 (.pus 28 (.pus 31 (.pus 32 (.pus 1 .leaf))))))))) (.cons (.pus 5 (.pus 15 (.pus 17 (.pus 7 (.pus 11 (.pus 13 (.pus 14 (.pus 16 .leaf)))))))) (.cons (.pus 4 (.pus 14 (.pus 18 (.pus 19 (.pus 20 (.pus 23 (.pus 30 .leaf))))))) (.cons (.pus 14 (.pus 16 (.pus 22 (.pus 29 (.pus 30 (.pus 1 .leaf)))))) (.cons (.pus 3 (.pus 9 (.pus 11 (.pus 13 (.pus 14 (.pus 15 .leaf)))))) (.cons (.pus 3 (.pus 5 (.pus 7 (.pus 9 (.pus 10 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 3 (.pus 4 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))))

private theorem class_735_ok :
    checkClassRefuted (getClassList 735) specs_735 gt_735 = true := by
  decide +kernel

theorem class_735_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 735)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 735 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 735).length := by
    cases h : getClassList 735
    · simp [h] at hm
    · simp
  have hle : (getClassList 735).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 735) hpos hle specs_735 gt_735 class_735_ok

private def specs_748 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_748 : GTree := (.bc 2 [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 3, 4, 5, 6, 7, 8, 9, 10, 19, 20, 21, 22, 1, 2] (.cons (.pus 17 (.pus 18 (.pus 22 (.pus 28 (.pus 31 (.pus 32 (.pus 6 (.pus 8 (.pus 10 (.pus 13 (.pus 14 .leaf))))))))))) (.cons (.pus 16 (.pus 18 (.pus 22 (.pus 28 (.pus 31 (.pus 32 (.pus 6 (.pus 8 (.pus 9 (.pus 10 .leaf)))))))))) (.cons (.pus 14 (.pus 18 (.pus 22 (.pus 26 (.pus 27 (.pus 28 (.pus 31 (.pus 32 (.pus 4 .leaf))))))))) (.cons (.pus 15 (.pus 17 (.pus 21 (.pus 29 (.pus 30 (.pus 5 (.pus 6 (.pus 7 .leaf)))))))) (.cons (.pus 15 (.pus 16 (.pus 17 (.pus 18 (.pus 21 (.pus 22 (.pus 29 .leaf))))))) (.cons (.pus 11 (.pus 15 (.pus 16 (.pus 17 (.pus 19 (.pus 21 .leaf)))))) (.cons (.pus 13 (.pus 14 (.pus 17 (.pus 18 (.pus 20 .leaf))))) (.cons (.pus 4 (.pus 6 (.pus 8 (.pus 10 .leaf)))) (.cons (.pus 11 (.pus 12 (.pus 13 .leaf))) (.cons (.pus 3 (.pus 5 .leaf)) (.cons (.pus 6 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))))

private theorem class_748_ok :
    checkClassRefuted (getClassList 748) specs_748 gt_748 = true := by
  decide +kernel

theorem class_748_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 748)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 748 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 748).length := by
    cases h : getClassList 748
    · simp [h] at hm
    · simp
  have hle : (getClassList 748).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 748) hpos hle specs_748 gt_748 class_748_ok

private def specs_701 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_701 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 1 (.pus 7 (.pus 8 (.pus 9 (.pus 12 (.pus 13 .leaf)))))) (.cons (.pus 1 (.pus 8 (.pus 9 (.pus 12 (.pus 13 (.pus 15 .leaf)))))) (.cons (.pus 1 (.pus 3 (.pus 6 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 1 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 4 (.pus 5 .leaf)) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_701_ok :
    checkClassRefuted (getClassList 701) specs_701 gt_701 = true := by
  decide +kernel

theorem class_701_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 701)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 701 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 701).length := by
    cases h : getClassList 701
    · simp [h] at hm
    · simp
  have hle : (getClassList 701).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 701) hpos hle specs_701 gt_701 class_701_ok

private def specs_561 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_561 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 7 (.pus 8 .leaf)) (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_561_ok :
    checkClassRefuted (getClassList 561) specs_561 gt_561 = true := by
  decide +kernel

theorem class_561_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 561)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 561 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 561).length := by
    cases h : getClassList 561
    · simp [h] at hm
    · simp
  have hle : (getClassList 561).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 561) hpos hle specs_561 gt_561 class_561_ok

private def specs_441 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_441 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 5, 6, 7, 14, 15, 16, 17] (.cons (.pus 3 (.pus 4 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_441_ok :
    checkClassRefuted (getClassList 441) specs_441 gt_441 = true := by
  decide +kernel

theorem class_441_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 441)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 441 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 441).length := by
    cases h : getClassList 441
    · simp [h] at hm
    · simp
  have hle : (getClassList 441).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 441) hpos hle specs_441 gt_441 class_441_ok

private def specs_198 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_198 : GTree := (.pus 4 .leaf)

private theorem class_198_ok :
    checkClassRefuted (getClassList 198) specs_198 gt_198 = true := by
  decide +kernel

theorem class_198_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 198)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 198 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 198).length := by
    cases h : getClassList 198
    · simp [h] at hm
    · simp
  have hle : (getClassList 198).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 198) hpos hle specs_198 gt_198 class_198_ok

end Erdos811.C7m10
