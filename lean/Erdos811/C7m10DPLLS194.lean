import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_758 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_758 : GTree := (.bc 0 [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (.cons (.pus 20 (.sp 26 (.pua 8 25 (.pua 9 26 (.pua 10 25 (.pus 11 (.pua 12 25 (.pua 13 26 (.pua 14 25 .leaf))))))) (.pus 18 (.sp 27 (.pus 1 (.pus 2 (.pus 7 (.pua 8 25 (.pus 9 .leaf))))) (.sp 28 (.pus 1 (.pus 2 (.pua 7 25 (.pus 8 (.pua 9 25 .leaf))))) (.pus 1 (.pus 31 (.pus 33 (.pus 34 (.pus 2 .leaf)))))))))) (.cons (.pus 19 (.sp 27 (.pus 5 (.pus 6 (.pus 8 (.pua 9 26 (.pua 10 27 (.pus 11 (.pus 12 (.pua 13 26 (.pua 14 27 .leaf))))))))) (.sp 28 (.pus 6 (.pua 7 26 (.pua 8 28 (.pua 9 26 (.pua 10 28 (.pua 11 26 (.pua 12 28 .leaf))))))) (.sp 29 (.pus 1 (.pus 2 .leaf)) (.pus 6 (.pus 10 (.pus 14 (.pus 16 (.pus 18 (.pus 20 (.pus 22 .leaf))))))))))) (.cons (.sp 28 (.pus 1 (.pus 2 (.pus 6 .leaf))) (.pus 6 (.pus 5 (.sp 29 (.pus 1 (.pua 7 27 (.pua 8 29 (.pua 9 27 (.pua 10 29 (.pua 11 27 .leaf)))))) (.sp 30 (.pus 1 (.pus 2 .leaf)) (.pus 16 (.pus 17 (.pus 19 (.pus 20 (.pus 22 .leaf)))))))))) (.cons (.pus 6 (.pus 18 (.pus 20 (.pus 4 (.pus 7 (.pus 11 (.pus 14 (.pus 15 (.pus 17 .leaf))))))))) (.cons (.pus 20 (.pus 6 (.pus 9 (.pus 11 (.pus 13 (.pus 15 (.pus 17 (.pus 18 .leaf)))))))) (.cons (.pus 18 (.pus 19 (.pus 24 (.pus 1 (.pus 3 (.pus 5 (.pus 7 .leaf))))))) (.cons (.pus 16 (.pus 19 (.pus 22 (.pus 24 (.pus 32 (.pus 1 (.pus 2 .leaf))))))) (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 9 (.pus 11 .leaf))))) (.cons (.pus 6 (.pus 7 (.pus 9 (.pus 11 (.pus 12 .leaf))))) (.cons (.pus 3 (.pus 7 (.pus 8 (.pus 9 .leaf)))) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))))

private theorem class_758_ok :
    checkClassRefuted (getClassList 758) specs_758 gt_758 = true := by
  decide +kernel

theorem class_758_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 758)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 758 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 758).length := by
    cases h : getClassList 758
    · simp [h] at hm
    · simp
  have hle : (getClassList 758).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 758) hpos hle specs_758 gt_758 class_758_ok

private def specs_734 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_734 : GTree := (.bc 0 [23, 24, 25, 26, 27, 28, 29, 30, 31, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] (.cons (.pus 4 (.pus 9 (.pus 14 (.pus 18 (.pus 21 (.pus 29 (.pus 30 (.pus 31 (.pus 2 .leaf))))))))) (.cons (.pus 2 (.pus 4 (.pus 10 (.pus 14 (.pus 17 (.pus 18 (.pus 20 (.pus 21 .leaf)))))))) (.cons (.pus 14 (.pus 26 (.pus 27 (.pus 30 (.pus 31 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 10 (.pus 13 (.pus 15 (.pus 16 .leaf))))))) (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 9 (.pus 10 (.pus 11 .leaf)))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_734_ok :
    checkClassRefuted (getClassList 734) specs_734 gt_734 = true := by
  decide +kernel

theorem class_734_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 734)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 734 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 734).length := by
    cases h : getClassList 734
    · simp [h] at hm
    · simp
  have hle : (getClassList 734).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 734) hpos hle specs_734 gt_734 class_734_ok

private def specs_622 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_622 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 27, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf)))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 7 .leaf))) (.cons (.pus 1 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 3 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_622_ok :
    checkClassRefuted (getClassList 622) specs_622 gt_622 = true := by
  decide +kernel

theorem class_622_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 622)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 622 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 622).length := by
    cases h : getClassList 622
    · simp [h] at hm
    · simp
  have hle : (getClassList 622).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 622) hpos hle specs_622 gt_622 class_622_ok

private def specs_354 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_354 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 23, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_354_ok :
    checkClassRefuted (getClassList 354) specs_354 gt_354 = true := by
  decide +kernel

theorem class_354_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 354)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 354 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 354).length := by
    cases h : getClassList 354
    · simp [h] at hm
    · simp
  have hle : (getClassList 354).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 354) hpos hle specs_354 gt_354 class_354_ok

private def specs_526 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_526 : GTree := (.pus 11 (.pus 18 (.pus 19 (.pus 20 (.pus 21 .leaf)))))

private theorem class_526_ok :
    checkClassRefuted (getClassList 526) specs_526 gt_526 = true := by
  decide +kernel

theorem class_526_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 526)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 526 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 526).length := by
    cases h : getClassList 526
    · simp [h] at hm
    · simp
  have hle : (getClassList 526).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 526) hpos hle specs_526 gt_526 class_526_ok

private def specs_69 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_69 : GTree := .leaf

private theorem class_69_ok :
    checkClassRefuted (getClassList 69) specs_69 gt_69 = true := by
  decide +kernel

theorem class_69_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 69)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 69 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 69).length := by
    cases h : getClassList 69
    · simp [h] at hm
    · simp
  have hle : (getClassList 69).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 69) hpos hle specs_69 gt_69 class_69_ok

end Erdos811.C7m10
