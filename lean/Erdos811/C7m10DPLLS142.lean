import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_759 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_759 : GTree := (.bc 2 [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 5, 6, 7, 8, 9, 10, 11, 12, 21, 22, 23, 24, 3, 4] (.cons (.pus 19 (.pus 20 (.sp 26 (.pua 6 25 (.pua 7 26 (.pua 8 25 (.pua 10 25 (.pua 11 26 (.pua 12 25 (.pus 13 (.pua 14 25 .leaf)))))))) (.sp 27 (.pus 1 (.pua 6 25 (.pus 7 (.pua 8 25 (.pua 10 25 (.pus 11 (.pua 12 25 .leaf))))))) (.sp 28 (.pus 1 (.pua 5 25 (.pua 7 25 (.pus 8 (.pua 9 25 (.pua 11 25 (.pus 12 .leaf))))))) (.sp 29 (.pus 1 (.pua 5 25 (.pua 7 25 (.pua 8 29 (.pua 9 25 (.pus 10 .leaf)))))) (.sp 30 (.pua 5 25 (.pua 6 25 (.pua 7 30 (.pua 8 25 (.pua 9 25 (.pua 10 25 .leaf)))))) (.pus 1 (.pus 15 (.pus 16 (.pus 17 (.pus 18 .leaf)))))))))))) (.cons (.pus 18 (.pus 20 (.sp 27 (.pus 4 (.pus 6 (.pua 7 26 (.pua 8 27 (.pus 10 (.pua 11 26 (.pua 12 27 (.pus 13 (.pus 14 .leaf))))))))) (.sp 28 (.pua 5 26 (.pua 6 28 (.pua 7 26 (.pua 8 28 (.pua 9 26 (.pua 10 28 (.pua 11 26 .leaf))))))) (.sp 29 (.pus 1 (.pus 2 .leaf)) (.sp 30 (.pus 4 (.pua 5 26 (.pua 6 26 (.pus 8 (.pua 9 26 (.pua 10 26 (.pus 11 .leaf))))))) (.pus 8 (.pus 12 (.pus 14 (.pus 16 (.pus 17 (.pus 19 .leaf)))))))))))) (.cons (.pus 16 (.pus 20 (.sp 28 (.pus 1 (.pus 2 .leaf)) (.pus 4 (.sp 29 (.pus 1 (.pua 5 27 (.pua 6 29 (.pua 7 27 (.pua 8 29 (.pua 9 27 .leaf)))))) (.sp 30 (.pus 1 (.pus 2 .leaf)) (.pus 14 (.pus 15 (.pus 18 (.pus 19 (.pus 22 .leaf))))))))))) (.cons (.pus 17 (.pus 19 (.sp 29 (.pus 1 (.pus 5 (.pua 7 28 (.pua 8 29 (.pus 9 (.pus 10 .leaf)))))) (.sp 30 (.pua 5 28 (.pua 6 28 (.pua 7 30 (.pua 8 28 (.pua 9 28 (.pua 10 28 .leaf)))))) (.pus 18 (.pus 20 (.pus 5 (.pus 8 (.pus 9 .leaf))))))))) (.cons (.pus 15 (.pus 19 (.sp 30 (.pus 1 (.pus 2 .leaf)) (.pus 1 (.pus 7 (.pus 11 (.pus 13 (.pus 16 .leaf)))))))) (.cons (.pus 17 (.pus 18 (.sp 31 (.pus 1 (.pus 2 (.pus 3 (.pus 4 (.pus 5 (.pua 6 30 .leaf)))))) (.pus 3 (.pus 8 (.pus 12 (.pus 13 (.pus 14 (.pus 15 .leaf))))))))) (.cons (.pus 14 (.pus 18 (.pus 6 (.pus 8 (.pus 10 (.pus 12 (.pus 13 (.pus 15 .leaf)))))))) (.cons (.pus 3 (.pus 15 (.pus 16 (.pus 19 (.pus 20 (.pus 21 .leaf)))))) (.cons (.pus 13 (.pus 14 (.pus 15 (.pus 16 (.pus 17 .leaf))))) (.cons (.pus 13 (.pus 14 (.pus 15 (.pus 16 (.pus 17 .leaf))))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))))

private theorem class_759_ok :
    checkClassRefuted (getClassList 759) specs_759 gt_759 = true := by
  decide +kernel

theorem class_759_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 759)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 759 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 759).length := by
    cases h : getClassList 759
    · simp [h] at hm
    · simp
  have hle : (getClassList 759).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 759) hpos hle specs_759 gt_759 class_759_ok

private def specs_636 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_636 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 1 (.pus 8 (.pus 9 (.pus 10 (.pus 11 .leaf))))) (.cons (.pus 5 (.pus 7 (.pus 8 (.pus 9 (.pus 10 .leaf))))) (.cons (.pus 2 (.pus 5 (.pus 7 (.pus 9 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_636_ok :
    checkClassRefuted (getClassList 636) specs_636 gt_636 = true := by
  decide +kernel

theorem class_636_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 636)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 636 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 636).length := by
    cases h : getClassList 636
    · simp [h] at hm
    · simp
  have hle : (getClassList 636).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 636) hpos hle specs_636 gt_636 class_636_ok

private def specs_433 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_433 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_433_ok :
    checkClassRefuted (getClassList 433) specs_433 gt_433 = true := by
  decide +kernel

theorem class_433_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 433)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 433 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 433).length := by
    cases h : getClassList 433
    · simp [h] at hm
    · simp
  have hle : (getClassList 433).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 433) hpos hle specs_433 gt_433 class_433_ok

private def specs_452 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_452 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 2 (.pus 4 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_452_ok :
    checkClassRefuted (getClassList 452) specs_452 gt_452 = true := by
  decide +kernel

theorem class_452_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 452)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 452 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 452).length := by
    cases h : getClassList 452
    · simp [h] at hm
    · simp
  have hle : (getClassList 452).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 452) hpos hle specs_452 gt_452 class_452_ok

private def specs_188 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_188 : GTree := (.pus 5 .leaf)

private theorem class_188_ok :
    checkClassRefuted (getClassList 188) specs_188 gt_188 = true := by
  decide +kernel

theorem class_188_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 188)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 188 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 188).length := by
    cases h : getClassList 188
    · simp [h] at hm
    · simp
  have hle : (getClassList 188).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 188) hpos hle specs_188 gt_188 class_188_ok

end Erdos811.C7m10
