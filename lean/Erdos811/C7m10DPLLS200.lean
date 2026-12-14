import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_771 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_771 : GTree := (.bc 0 [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (.cons (.pus 10 (.pus 12 (.sp 26 (.pua 5 25 (.pua 6 26 (.pua 7 25 (.pua 8 26 (.pua 9 25 (.pua 11 25 .leaf)))))) (.sp 27 (.pus 4 (.pua 6 27 (.pua 7 25 (.pua 8 25 (.pus 9 (.pua 11 25 (.pus 13 .leaf))))))) (.pus 16 (.pus 20 (.pus 24 (.pus 30 (.pus 32 (.pus 33 (.pus 34 (.pus 2 .leaf)))))))))))) (.cons (.pus 9 (.pus 11 (.sp 27 (.pus 3 (.pua 5 27 (.pua 7 26 (.pua 8 26 (.pus 10 (.pua 12 26 (.pua 13 27 .leaf))))))) (.sp 28 (.pus 3 .leaf) (.pus 3 (.pus 10 (.pus 15 (.pus 19 (.pus 23 (.pus 24 (.pus 31 .leaf))))))))))) (.cons (.pus 11 (.pus 12 (.pus 16 (.pus 20 (.pus 24 (.pus 30 (.pus 31 (.pus 32 (.pus 34 (.pus 3 .leaf)))))))))) (.cons (.pus 12 (.pus 8 (.sp 29 (.pus 2 .leaf) (.sp 30 (.pus 2 (.pus 3 .leaf)) (.pus 2 (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 10 .leaf)))))))))) (.cons (.pus 9 (.pus 10 (.pus 11 (.pus 12 (.pus 15 (.pus 16 (.pus 19 (.pus 20 .leaf)))))))) (.cons (.pus 9 (.pus 5 (.pus 2 (.pus 3 (.pus 6 (.pus 7 (.pus 10 (.pus 11 .leaf)))))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 (.pus 8 (.pus 10 .leaf)))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 (.pus 7 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_771_ok :
    checkClassRefuted (getClassList 771) specs_771 gt_771 = true := by
  decide +kernel

theorem class_771_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 771)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 771 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 771).length := by
    cases h : getClassList 771
    · simp [h] at hm
    · simp
  have hle : (getClassList 771).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 771) hpos hle specs_771 gt_771 class_771_ok

private def specs_730 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_730 : GTree := (.bc 0 [23, 24, 25, 26, 27, 28, 29, 30, 31, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] (.cons (.pus 22 (.sp 24 (.pua 5 23 (.pua 6 24 (.pus 7 (.pus 8 (.pua 9 23 .leaf))))) (.pus 16 (.pus 21 (.pus 29 (.pus 31 (.pus 6 (.pus 7 .leaf)))))))) (.cons (.pus 17 (.pus 21 (.pus 27 (.pus 30 (.pus 5 (.pus 7 (.pus 9 .leaf))))))) (.cons (.pus 11 (.pus 14 (.pus 19 (.pus 20 (.pus 22 (.pus 26 .leaf)))))) (.cons (.pus 7 (.pus 12 (.pus 13 (.pus 16 (.pus 18 (.pus 20 (.pus 21 .leaf))))))) (.cons (.pus 1 (.pus 2 (.pus 6 (.pus 8 (.pus 10 (.pus 12 .leaf)))))) (.cons (.pus 1 (.pus 3 (.pus 7 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))))

private theorem class_730_ok :
    checkClassRefuted (getClassList 730) specs_730 gt_730 = true := by
  decide +kernel

theorem class_730_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 730)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 730 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 730).length := by
    cases h : getClassList 730
    · simp [h] at hm
    · simp
  have hle : (getClassList 730).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 730) hpos hle specs_730 gt_730 class_730_ok

private def specs_643 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_643 : GTree := (.bc 1 [20, 21, 22, 23, 24, 25, 26, 27, 28, 5, 6, 7, 8, 14, 15, 16, 17, 18, 19] (.cons (.pus 7 (.pus 8 (.pus 12 (.pus 13 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 8 (.pus 10 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 8 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_643_ok :
    checkClassRefuted (getClassList 643) specs_643 gt_643 = true := by
  decide +kernel

theorem class_643_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 643)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 643 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 643).length := by
    cases h : getClassList 643
    · simp [h] at hm
    · simp
  have hle : (getClassList 643).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 643) hpos hle specs_643 gt_643 class_643_ok

private def specs_578 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_578 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 3 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_578_ok :
    checkClassRefuted (getClassList 578) specs_578 gt_578 = true := by
  decide +kernel

theorem class_578_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 578)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 578 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 578).length := by
    cases h : getClassList 578
    · simp [h] at hm
    · simp
  have hle : (getClassList 578).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 578) hpos hle specs_578 gt_578 class_578_ok

private def specs_344 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_344 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_344_ok :
    checkClassRefuted (getClassList 344) specs_344 gt_344 = true := by
  decide +kernel

theorem class_344_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 344)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 344 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 344).length := by
    cases h : getClassList 344
    · simp [h] at hm
    · simp
  have hle : (getClassList 344).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 344) hpos hle specs_344 gt_344 class_344_ok

private def specs_45 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_45 : GTree := .leaf

private theorem class_45_ok :
    checkClassRefuted (getClassList 45) specs_45 gt_45 = true := by
  decide +kernel

theorem class_45_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 45)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 45 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 45).length := by
    cases h : getClassList 45
    · simp [h] at hm
    · simp
  have hle : (getClassList 45).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 45) hpos hle specs_45 gt_45 class_45_ok

end Erdos811.C7m10
