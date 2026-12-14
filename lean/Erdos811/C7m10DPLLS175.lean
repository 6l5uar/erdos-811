import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_761 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_761 : GTree := (.bc 0 [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (.cons (.pus 8 (.pus 12 (.pus 17 (.pus 18 (.pus 24 (.pus 30 (.pus 32 (.pus 34 (.pus 4 (.pus 6 (.pus 7 (.pus 10 (.pus 11 .leaf))))))))))))) (.cons (.sp 27 (.pus 1 (.pua 6 26 (.pua 7 27 (.pua 8 26 (.pua 10 26 (.pua 11 27 (.pua 12 26 (.pus 13 (.pua 14 26 .leaf))))))))) (.pus 18 (.pus 4 (.sp 28 (.pua 5 26 (.pua 6 26 (.pua 7 26 (.pua 8 26 (.pua 9 26 (.pua 10 26 (.pua 11 26 (.pua 12 26 .leaf)))))))) (.sp 29 (.pus 1 (.pus 2 (.pua 5 26 (.pua 7 26 (.pus 8 (.pua 9 26 (.pua 11 26 (.pus 12 .leaf)))))))) (.pus 17 (.pus 23 (.pus 1 (.pus 7 (.pus 8 (.pus 11 (.pus 12 .leaf)))))))))))) (.cons (.pus 18 (.sp 28 (.pus 1 (.pus 2 (.pus 5 .leaf))) (.sp 29 (.pus 1 (.pus 2 (.pus 5 .leaf))) (.sp 30 (.pus 1 (.pus 2 (.pua 5 27 (.pua 6 30 (.pua 7 27 (.pua 8 30 .leaf)))))) (.sp 31 (.pus 1 (.pus 2 (.pua 5 27 (.pua 6 27 (.pus 7 (.pus 8 .leaf)))))) (.pus 1 (.pus 2 (.pus 6 (.pus 8 (.pus 10 .leaf)))))))))) (.cons (.pus 17 (.pus 8 (.pus 12 (.pus 16 (.pus 22 (.pus 24 (.pus 30 (.pus 31 (.pus 32 (.pus 34 (.pus 1 .leaf))))))))))) (.cons (.pus 7 (.pus 11 (.pus 16 (.pus 17 (.pus 22 (.pus 23 (.pus 24 (.pus 31 (.pus 32 .leaf))))))))) (.cons (.sp 31 (.pus 1 (.pus 2 (.pus 5 (.pua 6 30 .leaf)))) (.sp 32 (.pus 1 (.pus 2 (.pua 5 30 (.pua 6 30 (.pua 7 32 (.pua 9 30 .leaf)))))) (.pus 1 (.pus 2 (.pus 13 (.pus 15 (.pus 16 .leaf))))))) (.cons (.pus 6 (.pus 8 (.pus 10 (.pus 12 (.pus 13 (.pus 14 (.pus 15 .leaf))))))) (.cons (.pus 3 (.pus 14 (.pus 15 (.pus 18 (.pus 19 (.pus 20 .leaf)))))) (.cons (.pus 14 (.pus 17 (.pus 19 (.pus 21 (.pus 22 (.pus 24 .leaf)))))) (.cons (.pus 3 (.pus 5 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))))))

private theorem class_761_ok :
    checkClassRefuted (getClassList 761) specs_761 gt_761 = true := by
  decide +kernel

theorem class_761_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 761)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 761 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 761).length := by
    cases h : getClassList 761
    · simp [h] at hm
    · simp
  have hle : (getClassList 761).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 761) hpos hle specs_761 gt_761 class_761_ok

private def specs_673 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_673 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.sp 22 (.pus 1 (.pus 2 (.pua 6 21 (.pus 7 (.pua 8 21 (.pua 9 22 .leaf)))))) (.pus 7 (.pus 8 (.pus 9 (.pus 10 (.pus 11 (.pus 12 .leaf))))))) (.cons (.pus 4 (.pus 6 (.pus 7 (.pus 8 (.pus 10 (.pus 11 (.pus 12 .leaf))))))) (.cons (.pus 4 (.pus 6 (.pus 9 (.pus 10 (.pus 12 (.pus 13 .leaf)))))) (.cons (.pus 3 (.pus 5 (.pus 7 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 3 (.pus 5 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_673_ok :
    checkClassRefuted (getClassList 673) specs_673 gt_673 = true := by
  decide +kernel

theorem class_673_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 673)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 673 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 673).length := by
    cases h : getClassList 673
    · simp [h] at hm
    · simp
  have hle : (getClassList 673).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 673) hpos hle specs_673 gt_673 class_673_ok

private def specs_572 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_572 : GTree := (.bc 1 [19, 20, 21, 22, 23, 24, 25, 26, 3, 4, 5, 6, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 5 (.pus 6 (.pus 10 (.pus 11 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 8 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_572_ok :
    checkClassRefuted (getClassList 572) specs_572 gt_572 = true := by
  decide +kernel

theorem class_572_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 572)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 572 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 572).length := by
    cases h : getClassList 572
    · simp [h] at hm
    · simp
  have hle : (getClassList 572).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 572) hpos hle specs_572 gt_572 class_572_ok

private def specs_465 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_465 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_465_ok :
    checkClassRefuted (getClassList 465) specs_465 gt_465 = true := by
  decide +kernel

theorem class_465_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 465)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 465 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 465).length := by
    cases h : getClassList 465
    · simp [h] at hm
    · simp
  have hle : (getClassList 465).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 465) hpos hle specs_465 gt_465 class_465_ok

private def specs_302 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_302 : GTree := (.pus 18 (.pus 20 .leaf))

private theorem class_302_ok :
    checkClassRefuted (getClassList 302) specs_302 gt_302 = true := by
  decide +kernel

theorem class_302_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 302)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 302 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 302).length := by
    cases h : getClassList 302
    · simp [h] at hm
    · simp
  have hle : (getClassList 302).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 302) hpos hle specs_302 gt_302 class_302_ok

private def specs_64 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_64 : GTree := .leaf

private theorem class_64_ok :
    checkClassRefuted (getClassList 64) specs_64 gt_64 = true := by
  decide +kernel

theorem class_64_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 64)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 64 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 64).length := by
    cases h : getClassList 64
    · simp [h] at hm
    · simp
  have hle : (getClassList 64).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 64) hpos hle specs_64 gt_64 class_64_ok

end Erdos811.C7m10
