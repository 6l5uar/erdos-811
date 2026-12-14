import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_768 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_768 : GTree := (.bc 0 [26, 27, 28, 29, 30, 31, 32, 33, 34, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] (.cons (.pus 3 (.pus 4 (.pus 10 (.pus 13 (.pus 18 (.pus 19 (.pus 22 (.pus 25 (.pus 32 (.pus 33 .leaf)))))))))) (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 9 (.pus 13 (.pus 15 (.pus 17 (.pus 18 (.pus 19 .leaf))))))))) (.cons (.pus 4 (.pus 12 (.pus 13 (.pus 17 (.pus 19 (.pus 29 (.pus 31 (.pus 33 (.pus 34 .leaf))))))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 (.pus 7 (.pus 9 (.pus 10 (.pus 11 (.pus 13 .leaf))))))))) (.cons (.pus 3 (.pus 10 (.pus 13 (.pus 16 (.pus 17 (.pus 18 (.pus 20 (.pus 22 (.pus 23 .leaf))))))))) (.cons (.pus 7 (.pus 8 (.pus 9 .leaf))) (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 3 (.pus 5 (.pus 6 (.pus 7 .leaf)))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 1 (.pus 3 (.pus 4 .leaf))) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_768_ok :
    checkClassRefuted (getClassList 768) specs_768 gt_768 = true := by
  decide +kernel

theorem class_768_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 768)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 768 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 768).length := by
    cases h : getClassList 768
    · simp [h] at hm
    · simp
  have hle : (getClassList 768).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 768) hpos hle specs_768 gt_768 class_768_ok

private def specs_703 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_703 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.sp 22 (.pua 4 21 (.pua 5 21 (.pus 6 (.pua 7 21 (.pua 8 21 (.pus 9 (.pua 10 21 (.pus 11 .leaf)))))))) (.sp 23 (.pua 4 21 (.pua 5 21 (.pua 6 23 (.pua 7 21 (.pua 8 21 (.pus 9 (.pua 10 21 .leaf))))))) (.sp 24 (.pus 1 (.pus 2 (.pua 3 21 (.pua 5 21 (.pua 6 21 (.pus 7 (.pua 8 21 .leaf))))))) (.pus 6 (.pus 7 (.pus 8 (.pus 11 (.pus 12 (.pus 15 (.pus 16 .leaf)))))))))) (.cons (.pus 7 (.pus 8 (.pus 12 (.pus 16 (.pus 20 (.pus 25 (.pus 27 (.pus 29 (.pus 30 .leaf))))))))) (.cons (.sp 24 (.pus 1 (.pus 2 .leaf)) (.pus 4 (.pus 5 (.pus 7 (.pus 8 (.pus 10 (.pus 12 (.pus 13 .leaf)))))))) (.cons (.pus 6 (.pus 8 (.pus 11 (.pus 12 (.pus 13 (.pus 15 (.pus 16 .leaf))))))) (.cons (.pus 3 (.pus 5 (.pus 6 (.pus 8 (.pus 9 (.pus 10 .leaf)))))) (.cons (.pus 6 (.pus 7 (.pus 8 (.pus 11 (.pus 12 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 3 (.pus 4 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_703_ok :
    checkClassRefuted (getClassList 703) specs_703 gt_703 = true := by
  decide +kernel

theorem class_703_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 703)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 703 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 703).length := by
    cases h : getClassList 703
    · simp [h] at hm
    · simp
  have hle : (getClassList 703).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 703) hpos hle specs_703 gt_703 class_703_ok

private def specs_679 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_679 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 8 (.pus 9 (.pus 13 (.pus 14 (.pus 15 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 8 (.pus 9 (.pus 11 (.pus 12 .leaf)))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 5 (.pus 7 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_679_ok :
    checkClassRefuted (getClassList 679) specs_679 gt_679 = true := by
  decide +kernel

theorem class_679_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 679)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 679 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 679).length := by
    cases h : getClassList 679
    · simp [h] at hm
    · simp
  have hle : (getClassList 679).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 679) hpos hle specs_679 gt_679 class_679_ok

private def specs_556 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_556 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 7 (.pus 8 .leaf)) (.cons (.pus 3 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_556_ok :
    checkClassRefuted (getClassList 556) specs_556 gt_556 = true := by
  decide +kernel

theorem class_556_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 556)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 556 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 556).length := by
    cases h : getClassList 556
    · simp [h] at hm
    · simp
  have hle : (getClassList 556).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 556) hpos hle specs_556 gt_556 class_556_ok

private def specs_304 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_304 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_304_ok :
    checkClassRefuted (getClassList 304) specs_304 gt_304 = true := by
  decide +kernel

theorem class_304_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 304)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 304 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 304).length := by
    cases h : getClassList 304
    · simp [h] at hm
    · simp
  have hle : (getClassList 304).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 304) hpos hle specs_304 gt_304 class_304_ok

private def specs_181 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_181 : GTree := (.pus 5 .leaf)

private theorem class_181_ok :
    checkClassRefuted (getClassList 181) specs_181 gt_181 = true := by
  decide +kernel

theorem class_181_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 181)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 181 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 181).length := by
    cases h : getClassList 181
    · simp [h] at hm
    · simp
  have hle : (getClassList 181).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 181) hpos hle specs_181 gt_181 class_181_ok

end Erdos811.C7m10
