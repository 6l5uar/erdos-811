import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_767 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_767 : GTree := (.bc 0 [26, 27, 28, 29, 30, 31, 32, 33, 34, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] (.cons (.pus 4 (.pus 11 (.pus 21 (.pus 25 (.pus 32 (.pus 33 (.pus 34 (.pus 2 (.pus 8 (.pus 9 (.pus 10 .leaf))))))))))) (.cons (.sp 28 (.pus 7 (.pua 8 27 (.pua 9 28 (.pua 10 27 (.pua 11 27 (.pus 12 .leaf)))))) (.sp 29 (.pua 6 27 (.pua 7 29 (.pus 9 (.pua 10 27 (.pua 11 27 (.pua 12 27 .leaf)))))) (.pus 9 (.pus 20 (.pus 21 (.pus 25 (.pus 30 (.pus 34 .leaf)))))))) (.cons (.pus 4 (.pus 19 (.pus 2 (.pus 8 (.pus 10 (.pus 14 (.pus 17 (.pus 18 (.pus 21 .leaf))))))))) (.cons (.pus 11 (.pus 15 (.pus 20 (.pus 21 (.pus 24 (.pus 25 (.pus 32 .leaf))))))) (.cons (.pus 10 (.pus 11 (.pus 14 (.pus 15 (.pus 16 (.pus 18 (.pus 19 .leaf))))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 9 (.pus 11 (.pus 12 (.pus 15 .leaf))))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 (.pus 7 (.pus 8 .leaf)))))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 (.pus 6 (.pus 7 .leaf)))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))))

private theorem class_767_ok :
    checkClassRefuted (getClassList 767) specs_767 gt_767 = true := by
  decide +kernel

theorem class_767_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 767)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 767 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 767).length := by
    cases h : getClassList 767
    · simp [h] at hm
    · simp
  have hle : (getClassList 767).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 767) hpos hle specs_767 gt_767 class_767_ok

private def specs_746 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_746 : GTree := (.bc 0 [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] (.cons (.pus 9 (.pus 10 (.pus 14 (.pus 18 (.pus 22 (.pus 28 (.pus 30 (.pus 31 (.pus 32 (.pus 2 .leaf)))))))))) (.cons (.pus 10 (.pus 14 (.pus 18 (.pus 22 (.pus 28 (.pus 29 (.pus 31 (.pus 32 (.pus 3 .leaf))))))))) (.cons (.pus 10 (.pus 14 (.pus 18 (.pus 20 (.pus 22 (.pus 26 (.pus 27 (.pus 28 (.pus 31 .leaf))))))))) (.cons (.pus 8 (.pus 9 (.pus 13 (.pus 17 (.pus 21 (.pus 22 (.pus 29 .leaf))))))) (.cons (.pus 2 (.pus 8 (.pus 9 (.pus 10 (.pus 13 (.pus 14 .leaf)))))) (.cons (.pus 2 (.pus 5 (.pus 8 (.pus 9 (.pus 11 (.pus 13 .leaf)))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_746_ok :
    checkClassRefuted (getClassList 746) specs_746 gt_746 = true := by
  decide +kernel

theorem class_746_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 746)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 746 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 746).length := by
    cases h : getClassList 746
    · simp [h] at hm
    · simp
  have hle : (getClassList 746).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 746) hpos hle specs_746 gt_746 class_746_ok

private def specs_632 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_632 : GTree := (.bc 2 [20, 21, 22, 23, 24, 25, 26, 27, 28, 6, 7, 8, 9, 16, 17, 18, 19, 3, 4, 5] (.cons (.pus 25 (.pus 26 (.pus 27 (.pus 28 (.pus 1 (.pus 2 (.pus 4 .leaf))))))) (.cons (.pus 4 (.pus 11 (.pus 13 (.pus 14 (.pus 15 .leaf))))) (.cons (.pus 5 (.pus 7 (.pus 9 (.pus 10 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_632_ok :
    checkClassRefuted (getClassList 632) specs_632 gt_632 = true := by
  decide +kernel

theorem class_632_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 632)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 632 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 632).length := by
    cases h : getClassList 632
    · simp [h] at hm
    · simp
  have hle : (getClassList 632).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 632) hpos hle specs_632 gt_632 class_632_ok

private def specs_595 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_595 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 1 (.pus 6 (.pus 8 .leaf))) (.cons (.pus 1 (.pus 3 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_595_ok :
    checkClassRefuted (getClassList 595) specs_595 gt_595 = true := by
  decide +kernel

theorem class_595_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 595)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 595 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 595).length := by
    cases h : getClassList 595
    · simp [h] at hm
    · simp
  have hle : (getClassList 595).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 595) hpos hle specs_595 gt_595 class_595_ok

private def specs_426 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_426 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_426_ok :
    checkClassRefuted (getClassList 426) specs_426 gt_426 = true := by
  decide +kernel

theorem class_426_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 426)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 426 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 426).length := by
    cases h : getClassList 426
    · simp [h] at hm
    · simp
  have hle : (getClassList 426).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 426) hpos hle specs_426 gt_426 class_426_ok

private def specs_190 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_190 : GTree := (.pus 5 .leaf)

private theorem class_190_ok :
    checkClassRefuted (getClassList 190) specs_190 gt_190 = true := by
  decide +kernel

theorem class_190_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 190)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 190 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 190).length := by
    cases h : getClassList 190
    · simp [h] at hm
    · simp
  have hle : (getClassList 190).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 190) hpos hle specs_190 gt_190 class_190_ok

end Erdos811.C7m10
