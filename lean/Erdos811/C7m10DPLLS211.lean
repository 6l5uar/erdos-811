import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_751 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_751 : GTree := (.bc 0 [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] (.cons (.sp 25 (.pua 7 24 (.pua 8 25 (.pua 9 24 (.pua 10 25 (.pus 11 (.pua 13 24 (.pua 14 25 (.pus 15 (.pua 17 24 (.pua 18 25 .leaf)))))))))) (.pus 11 (.pus 10 (.pus 15 (.pus 18 (.pus 19 (.pus 22 (.pus 23 (.pus 29 (.pus 30 (.pus 31 (.pus 32 .leaf)))))))))))) (.cons (.pus 11 (.pus 15 (.pus 19 (.pus 23 (.pus 28 (.pus 30 (.pus 32 (.pus 33 (.pus 1 (.pus 5 .leaf)))))))))) (.cons (.pus 9 (.pus 11 (.pus 15 (.pus 19 (.pus 23 (.pus 27 (.pus 30 (.pus 32 (.pus 33 (.pus 1 .leaf)))))))))) (.cons (.pus 10 (.pus 11 (.pus 14 (.pus 15 (.pus 18 (.pus 19 (.pus 22 (.pus 23 .leaf)))))))) (.cons (.pus 4 (.pus 8 (.pus 9 (.pus 10 (.pus 11 (.pus 14 (.pus 15 (.pus 16 .leaf)))))))) (.cons (.pus 4 (.pus 7 (.pus 8 (.pus 9 (.pus 11 (.pus 12 (.pus 13 .leaf))))))) (.cons (.pus 4 (.pus 6 (.pus 7 (.pus 8 (.pus 9 (.pus 10 .leaf)))))) (.cons (.pus 3 (.pus 6 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_751_ok :
    checkClassRefuted (getClassList 751) specs_751 gt_751 = true := by
  decide +kernel

theorem class_751_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 751)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 751 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 751).length := by
    cases h : getClassList 751
    · simp [h] at hm
    · simp
  have hle : (getClassList 751).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 751) hpos hle specs_751 gt_751 class_751_ok

private def specs_747 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_747 : GTree := (.bc 0 [24, 25, 26, 27, 28, 29, 30, 31, 32, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] (.cons (.pus 9 (.pus 13 (.pus 18 (.pus 23 (.pus 29 (.pus 31 (.pus 32 (.pus 2 (.pus 3 (.pus 6 .leaf)))))))))) (.cons (.pus 3 (.pus 17 (.pus 22 (.pus 27 (.pus 30 (.pus 32 (.pus 6 (.pus 8 .leaf)))))))) (.cons (.pus 2 (.sp 27 (.pua 5 26 (.pua 7 26 (.pua 8 26 (.pua 9 26 (.pua 10 26 .leaf))))) (.pus 7 (.pus 9 (.pus 11 (.pus 13 (.pus 15 .leaf))))))) (.cons (.pus 2 (.pus 7 (.pus 9 (.pus 11 (.pus 13 (.pus 14 (.pus 15 .leaf))))))) (.cons (.pus 6 (.pus 8 (.pus 12 (.pus 13 (.pus 14 (.pus 16 (.pus 17 .leaf))))))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 (.pus 6 (.pus 8 .leaf)))))) (.cons (.pus 2 (.pus 4 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 4 (.pus 5 .leaf)) (.cons (.pus 1 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))))

private theorem class_747_ok :
    checkClassRefuted (getClassList 747) specs_747 gt_747 = true := by
  decide +kernel

theorem class_747_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 747)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 747 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 747).length := by
    cases h : getClassList 747
    · simp [h] at hm
    · simp
  have hle : (getClassList 747).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 747) hpos hle specs_747 gt_747 class_747_ok

private def specs_651 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_651 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 2 (.pus 5 (.pus 6 (.pus 9 (.pus 10 (.pus 13 (.pus 14 .leaf))))))) (.cons (.pus 2 (.pus 4 (.pus 5 (.pus 6 (.pus 8 (.pus 9 .leaf)))))) (.cons (.pus 2 (.pus 5 (.pus 6 (.pus 9 (.pus 10 .leaf))))) (.cons (.pus 3 (.pus 6 (.pus 7 .leaf))) (.cons (.pus 2 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_651_ok :
    checkClassRefuted (getClassList 651) specs_651 gt_651 = true := by
  decide +kernel

theorem class_651_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 651)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 651 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 651).length := by
    cases h : getClassList 651
    · simp [h] at hm
    · simp
  have hle : (getClassList 651).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 651) hpos hle specs_651 gt_651 class_651_ok

private def specs_624 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_624 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 7 .leaf) (.cons (.pus 1 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_624_ok :
    checkClassRefuted (getClassList 624) specs_624 gt_624 = true := by
  decide +kernel

theorem class_624_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 624)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 624 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 624).length := by
    cases h : getClassList 624
    · simp [h] at hm
    · simp
  have hle : (getClassList 624).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 624) hpos hle specs_624 gt_624 class_624_ok

private def specs_387 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_387 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 10, 11, 12, 13, 14, 15] (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_387_ok :
    checkClassRefuted (getClassList 387) specs_387 gt_387 = true := by
  decide +kernel

theorem class_387_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 387)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 387 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 387).length := by
    cases h : getClassList 387
    · simp [h] at hm
    · simp
  have hle : (getClassList 387).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 387) hpos hle specs_387 gt_387 class_387_ok

private def specs_195 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_195 : GTree := (.pus 6 .leaf)

private theorem class_195_ok :
    checkClassRefuted (getClassList 195) specs_195 gt_195 = true := by
  decide +kernel

theorem class_195_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 195)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 195 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 195).length := by
    cases h : getClassList 195
    · simp [h] at hm
    · simp
  have hle : (getClassList 195).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 195) hpos hle specs_195 gt_195 class_195_ok

end Erdos811.C7m10
