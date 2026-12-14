import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_749 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_749 : GTree := (.bc 2 [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 3, 4, 5, 6, 7, 8, 9, 10, 19, 20, 21, 22, 1, 2] (.cons (.pus 17 (.pus 18 (.sp 24 (.pua 4 23 (.pua 5 24 (.pua 6 23 (.pua 8 23 (.pua 9 24 (.pua 10 23 .leaf)))))) (.sp 25 (.pua 4 23 (.pus 5 (.pua 6 23 (.pus 7 (.pua 8 23 .leaf))))) (.sp 26 (.pua 3 23 (.pua 5 23 (.pus 6 (.pua 7 23 (.pus 8 .leaf))))) (.pus 15 (.pus 16 (.pus 22 (.pus 29 (.pus 31 .leaf)))))))))) (.cons (.pus 16 (.pus 18 (.pus 22 (.pus 27 (.pus 30 (.pus 31 (.pus 1 (.pus 4 (.pus 6 (.pus 8 .leaf)))))))))) (.cons (.pus 14 (.pus 18 (.pus 1 (.sp 26 .leaf (.pus 12 (.pus 16 (.pus 17 (.pus 20 (.pus 21 .leaf))))))))) (.cons (.pus 15 (.pus 17 (.pus 18 (.pus 29 (.pus 30 (.pus 32 (.pus 3 .leaf))))))) (.cons (.pus 13 (.pus 17 (.pus 18 (.pus 21 (.pus 28 (.pus 29 .leaf)))))) (.cons (.pus 15 (.pus 16 (.pus 17 (.pus 18 (.pus 20 (.pus 22 (.pus 30 .leaf))))))) (.cons (.pus 12 (.pus 16 (.pus 18 (.pus 20 (.pus 22 (.pus 30 .leaf)))))) (.cons (.pus 2 (.pus 11 (.pus 12 (.pus 13 .leaf)))) (.cons (.pus 2 (.pus 11 (.pus 12 .leaf))) (.cons (.pus 2 (.pus 4 (.pus 7 .leaf))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))))

private theorem class_749_ok :
    checkClassRefuted (getClassList 749) specs_749 gt_749 = true := by
  decide +kernel

theorem class_749_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 749)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 749 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 749).length := by
    cases h : getClassList 749
    · simp [h] at hm
    · simp
  have hle : (getClassList 749).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 749) hpos hle specs_749 gt_749 class_749_ok

private def specs_769 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_769 : GTree := (.bc 0 [26, 27, 28, 29, 30, 31, 32, 33, 34, 18, 19, 20, 21, 22, 23, 24, 25] (.cons (.pus 2 (.pus 4 (.pus 10 (.pus 12 (.pus 13 (.pus 15 (.pus 16 (.pus 17 .leaf)))))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 8 (.pus 11 (.pus 13 (.pus 14 (.pus 15 (.pus 16 .leaf))))))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 8 (.pus 10 (.pus 11 (.pus 12 (.pus 14 (.pus 15 .leaf))))))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 (.pus 7 (.pus 8 (.pus 9 (.pus 11 (.pus 12 .leaf))))))))) (.cons (.pus 9 (.pus 10 .leaf)) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 5 (.pus 7 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 (.pus 7 (.pus 8 .leaf)))))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_769_ok :
    checkClassRefuted (getClassList 769) specs_769 gt_769 = true := by
  decide +kernel

theorem class_769_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 769)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 769 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 769).length := by
    cases h : getClassList 769
    · simp [h] at hm
    · simp
  have hle : (getClassList 769).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 769) hpos hle specs_769 gt_769 class_769_ok

private def specs_681 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_681 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 3 (.pus 4 (.pus 8 (.pus 9 (.pus 10 (.pus 27 (.pus 28 .leaf))))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 8 (.pus 9 .leaf)))))) (.cons (.pus 6 (.pus 7 (.pus 9 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 5 (.pus 7 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_681_ok :
    checkClassRefuted (getClassList 681) specs_681 gt_681 = true := by
  decide +kernel

theorem class_681_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 681)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 681 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 681).length := by
    cases h : getClassList 681
    · simp [h] at hm
    · simp
  have hle : (getClassList 681).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 681) hpos hle specs_681 gt_681 class_681_ok

private def specs_434 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_434 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 4 (.pus 6 (.pus 7 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_434_ok :
    checkClassRefuted (getClassList 434) specs_434 gt_434 = true := by
  decide +kernel

theorem class_434_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 434)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 434 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 434).length := by
    cases h : getClassList 434
    · simp [h] at hm
    · simp
  have hle : (getClassList 434).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 434) hpos hle specs_434 gt_434 class_434_ok

private def specs_451 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_451 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 2 (.pus 4 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_451_ok :
    checkClassRefuted (getClassList 451) specs_451 gt_451 = true := by
  decide +kernel

theorem class_451_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 451)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 451 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 451).length := by
    cases h : getClassList 451
    · simp [h] at hm
    · simp
  have hle : (getClassList 451).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 451) hpos hle specs_451 gt_451 class_451_ok

private def specs_180 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_180 : GTree := (.pus 15 .leaf)

private theorem class_180_ok :
    checkClassRefuted (getClassList 180) specs_180 gt_180 = true := by
  decide +kernel

theorem class_180_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 180)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 180 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 180).length := by
    cases h : getClassList 180
    · simp [h] at hm
    · simp
  have hle : (getClassList 180).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 180) hpos hle specs_180 gt_180 class_180_ok

end Erdos811.C7m10
