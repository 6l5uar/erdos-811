import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_764 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_764 : GTree := (.bc 0 [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (.cons (.sp 26 (.pua 6 25 (.pua 7 26 (.pua 8 25 (.pua 9 25 (.pua 11 25 (.pua 12 26 (.pua 13 25 .leaf))))))) (.sp 27 (.pua 6 25 (.pus 7 (.pua 8 25 (.pua 9 25 (.pua 11 25 (.pus 12 (.pua 13 25 (.pua 14 25 .leaf)))))))) (.sp 28 (.pua 5 25 (.pua 7 25 (.pua 8 28 (.pua 9 25 (.pua 10 25 (.pua 12 25 .leaf)))))) (.sp 29 (.pua 5 25 (.pua 7 25 (.pus 8 (.pua 9 25 (.pua 10 25 (.pua 12 25 (.pus 13 .leaf))))))) (.sp 30 (.pua 5 25 (.pua 6 25 (.pua 7 30 (.pua 8 25 (.pua 9 30 .leaf))))) (.sp 31 (.pus 5 (.pua 6 25 .leaf)) (.pus 7 (.pus 8 (.pus 9 (.pus 12 .leaf)))))))))) (.cons (.pus 4 (.sp 27 (.pus 3 (.pus 6 (.pua 7 26 (.pua 8 26 (.pua 9 26 (.pus 11 (.pua 12 26 (.pua 13 26 (.pua 14 26 .leaf))))))))) (.pus 3 (.sp 28 (.pua 5 26 (.pua 6 28 (.pua 7 26 (.pua 8 28 (.pua 9 26 (.pua 10 26 .leaf)))))) (.sp 29 (.pus 5 (.pus 6 .leaf)) (.sp 30 (.pua 5 26 (.pua 6 26 (.pua 8 26 (.pua 9 30 (.pua 10 26 .leaf))))) (.sp 31 (.pua 5 26 (.pua 6 26 (.pua 8 26 (.pus 9 (.pua 10 26 .leaf))))) (.pus 6 (.pus 8 (.pus 9 (.pus 11 .leaf))))))))))) (.cons (.sp 28 (.pus 4 (.pus 5 (.pus 6 .leaf))) (.sp 29 (.pus 4 (.pua 5 27 (.pua 6 29 (.pua 7 27 (.pua 8 29 (.pus 9 (.pua 10 27 (.pua 11 29 .leaf)))))))) (.pus 9 (.pus 13 (.pus 14 (.pus 18 (.pus 19 (.pus 23 (.pus 24 (.pus 30 .leaf)))))))))) (.cons (.pus 4 (.pus 2 (.sp 29 (.pus 5 (.pua 7 28 (.pua 8 28 (.pua 9 28 (.pus 10 (.pus 11 .leaf)))))) (.sp 30 (.pua 5 28 (.pua 6 28 (.pua 7 30 (.pua 8 28 (.pua 9 30 .leaf))))) (.sp 31 (.pus 5 (.pua 6 28 .leaf)) (.pus 5 (.pus 7 (.pus 9 (.pus 10 .leaf))))))))) (.cons (.pus 9 (.pus 12 (.pus 14 (.pus 17 (.pus 19 (.pus 22 (.pus 23 (.pus 24 .leaf)))))))) (.cons (.pus 1 (.pus 3 (.sp 31 (.pus 5 (.pua 6 30 (.pus 7 (.pua 8 30 .leaf)))) (.pus 5 (.pus 6 (.pus 8 (.pus 10 .leaf))))))) (.cons (.sp 32 (.pus 1 (.pus 5 (.pua 6 32 .leaf))) (.pus 4 (.pus 6 (.pus 8 (.pus 11 (.pus 13 (.pus 14 .leaf))))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 (.pus 7 .leaf))))) (.cons (.pus 4 (.pus 5 (.pus 7 (.pus 9 (.pus 10 .leaf))))) (.cons (.pus 5 (.pus 6 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))))))

private theorem class_764_ok :
    checkClassRefuted (getClassList 764) specs_764 gt_764 = true := by
  decide +kernel

theorem class_764_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 764)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 764 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 764).length := by
    cases h : getClassList 764
    · simp [h] at hm
    · simp
  have hle : (getClassList 764).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 764) hpos hle specs_764 gt_764 class_764_ok

private def specs_694 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_694 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 8 (.pus 9 (.pus 10 (.pus 12 .leaf))))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 7 (.pus 9 (.pus 10 .leaf)))))) (.cons (.pus 7 (.pus 8 (.pus 9 .leaf))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_694_ok :
    checkClassRefuted (getClassList 694) specs_694 gt_694 = true := by
  decide +kernel

theorem class_694_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 694)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 694 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 694).length := by
    cases h : getClassList 694
    · simp [h] at hm
    · simp
  have hle : (getClassList 694).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 694) hpos hle specs_694 gt_694 class_694_ok

private def specs_563 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_563 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 6 .leaf) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 3 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_563_ok :
    checkClassRefuted (getClassList 563) specs_563 gt_563 = true := by
  decide +kernel

theorem class_563_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 563)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 563 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 563).length := by
    cases h : getClassList 563
    · simp [h] at hm
    · simp
  have hle : (getClassList 563).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 563) hpos hle specs_563 gt_563 class_563_ok

private def specs_404 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_404 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 7, 8, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 5 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_404_ok :
    checkClassRefuted (getClassList 404) specs_404 gt_404 = true := by
  decide +kernel

theorem class_404_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 404)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 404 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 404).length := by
    cases h : getClassList 404
    · simp [h] at hm
    · simp
  have hle : (getClassList 404).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 404) hpos hle specs_404 gt_404 class_404_ok

private def specs_164 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_164 : GTree := (.pus 6 .leaf)

private theorem class_164_ok :
    checkClassRefuted (getClassList 164) specs_164 gt_164 = true := by
  decide +kernel

theorem class_164_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 164)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 164 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 164).length := by
    cases h : getClassList 164
    · simp [h] at hm
    · simp
  have hle : (getClassList 164).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 164) hpos hle specs_164 gt_164 class_164_ok

private def specs_115 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_115 : GTree := .leaf

private theorem class_115_ok :
    checkClassRefuted (getClassList 115) specs_115 gt_115 = true := by
  decide +kernel

theorem class_115_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 115)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 115 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 115).length := by
    cases h : getClassList 115
    · simp [h] at hm
    · simp
  have hle : (getClassList 115).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 115) hpos hle specs_115 gt_115 class_115_ok

end Erdos811.C7m10
