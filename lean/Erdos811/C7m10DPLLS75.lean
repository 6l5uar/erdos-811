import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_793 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_793 : GTree := (.bc 0 [31, 32, 33, 34, 35, 36, 37, 38, 39, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] (.cons (.sp 32 (.pua 10 31 (.pua 11 31 (.pua 12 32 (.pus 13 (.pua 14 31 (.pua 15 31 (.pua 16 31 (.pua 18 31 (.pua 19 32 .leaf))))))))) (.sp 33 (.pua 10 31 (.pua 11 31 (.pus 12 (.pua 13 33 (.pua 14 31 (.pua 15 31 (.pua 16 31 (.pus 17 .leaf)))))))) (.sp 34 (.pua 9 31 (.pua 11 31 (.pua 12 31 (.pua 13 31 (.pua 14 31 (.pua 15 34 (.pus 16 (.pua 17 31 .leaf)))))))) (.sp 35 (.pua 9 31 (.pua 11 31 (.pua 12 31 (.pua 13 31 (.pua 14 31 (.pus 15 (.pua 16 35 .leaf))))))) (.sp 36 (.pua 9 31 (.pua 10 31 (.pua 12 36 (.pus 13 (.pua 14 31 (.pua 15 31 (.pua 16 31 .leaf))))))) (.pus 13 (.pus 15 (.pus 16 (.pus 19 (.pus 20 (.pus 21 .leaf))))))))))) (.cons (.sp 33 (.pus 2 (.pus 4 (.pus 6 (.pus 8 (.pus 10 (.pus 11 (.pua 12 32 (.pua 13 33 (.pus 14 (.pua 15 32 (.pua 16 33 (.pus 17 (.pus 18 .leaf))))))))))))) (.sp 34 (.pua 9 32 (.pua 10 34 (.pua 11 32 (.pua 12 32 (.pua 13 32 (.pua 14 32 (.pua 15 34 (.pua 16 34 .leaf)))))))) (.sp 35 (.pus 9 (.pus 10 (.pus 11 (.pua 12 32 .leaf)))) (.pus 2 (.pus 4 (.pus 16 (.pus 10 (.pus 14 (.pus 18 (.pus 22 (.pus 24 (.pus 26 (.pus 28 (.pus 30 .leaf)))))))))))))) (.cons (.pus 15 (.pus 4 (.pus 2 (.pus 6 (.pus 8 (.pus 20 (.pus 10 (.pus 11 (.pus 14 (.pus 18 (.pus 22 (.pus 24 (.pus 25 .leaf))))))))))))) (.cons (.pus 13 (.pus 1 (.pus 3 (.pus 5 (.pus 7 (.pus 21 (.pus 9 (.pus 11 (.pus 14 (.pus 16 (.pus 17 (.pus 19 .leaf)))))))))))) (.cons (.pus 3 (.pus 12 (.pus 1 (.pus 9 (.pus 11 (.pus 17 (.pus 19 (.pus 23 (.pus 25 (.pus 27 (.pus 29 .leaf))))))))))) (.cons (.pus 16 (.pus 3 (.pus 4 (.pus 6 (.pus 8 (.pus 9 (.pus 10 (.pus 13 (.pus 14 (.pus 15 .leaf)))))))))) (.cons (.sp 38 (.pus 2 (.pus 9 (.pua 10 38 (.pus 11 (.pua 12 37 .leaf))))) (.sp 39 (.pus 2 (.pus 3 (.pua 9 37 (.pua 10 39 (.pua 11 37 (.pua 12 37 .leaf)))))) (.sp 9 (.pua 4 9 (.pua 6 9 (.pua 8 9 .leaf))) (.pus 18 (.pus 10 (.pus 14 (.pus 15 (.pus 16 (.pus 17 (.pus 20 .leaf)))))))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 7 (.pus 9 (.pus 10 (.pus 11 (.pus 12 .leaf)))))))) (.cons (.sp 10 (.pua 1 10 (.pua 5 10 (.pua 7 10 .leaf))) (.pus 17 (.pus 9 (.pus 11 (.pus 12 (.pus 13 (.pus 14 (.pus 18 .leaf)))))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 8 (.pus 10 (.pus 11 .leaf)))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 7 (.pus 9 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 5 (.pus 6 (.pus 7 (.pus 8 .leaf)))))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 5 (.pus 6 .leaf))))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))))

private theorem class_793_ok :
    checkClassRefuted (getClassList 793) specs_793 gt_793 = true := by
  decide +kernel

theorem class_793_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 793)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 793 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 793).length := by
    cases h : getClassList 793
    · simp [h] at hm
    · simp
  have hle : (getClassList 793).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 793) hpos hle specs_793 gt_793 class_793_ok

private def specs_509 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_509 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 5 .leaf) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_509_ok :
    checkClassRefuted (getClassList 509) specs_509 gt_509 = true := by
  decide +kernel

theorem class_509_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 509)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 509 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 509).length := by
    cases h : getClassList 509
    · simp [h] at hm
    · simp
  have hle : (getClassList 509).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 509) hpos hle specs_509 gt_509 class_509_ok

private def specs_357 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_357 : GTree := (.pus 7 (.pus 8 (.pus 9 .leaf)))

private theorem class_357_ok :
    checkClassRefuted (getClassList 357) specs_357 gt_357 = true := by
  decide +kernel

theorem class_357_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 357)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 357 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 357).length := by
    cases h : getClassList 357
    · simp [h] at hm
    · simp
  have hle : (getClassList 357).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 357) hpos hle specs_357 gt_357 class_357_ok

private def specs_2 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_2 : GTree := .leaf

private theorem class_2_ok :
    checkClassRefuted (getClassList 2) specs_2 gt_2 = true := by
  decide +kernel

theorem class_2_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 2)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 2 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 2).length := by
    cases h : getClassList 2
    · simp [h] at hm
    · simp
  have hle : (getClassList 2).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 2) hpos hle specs_2 gt_2 class_2_ok

end Erdos811.C7m10
