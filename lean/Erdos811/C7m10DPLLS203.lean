import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_780 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_780 : GTree := (.bc 0 [28, 29, 30, 31, 32, 33, 34, 35, 36, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] (.cons (.pus 3 (.pus 16 (.pus 17 (.pus 34 (.pus 6 (.pus 8 (.pus 11 (.pus 12 (.pus 13 (.pus 14 (.pus 15 (.pus 20 .leaf)))))))))))) (.cons (.pus 10 (.pus 12 (.pus 13 (.pus 15 (.pus 16 (.pus 17 (.pus 19 .leaf))))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 8 (.pus 10 (.pus 11 (.pus 14 (.pus 15 (.pus 16 (.pus 17 .leaf)))))))))) (.cons (.pus 2 (.pus 4 (.pus 9 (.pus 12 (.pus 13 (.pus 14 (.pus 15 .leaf))))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 8 (.pus 9 (.pus 11 (.pus 13 (.pus 14 (.pus 15 .leaf))))))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 (.pus 7 (.pus 8 (.pus 9 (.pus 10 (.pus 11 .leaf))))))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 7 (.pus 9 (.pus 10 .leaf)))))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 5 (.pus 7 (.pus 9 .leaf)))))) (.cons (.pus 3 (.pus 9 (.pus 10 (.pus 11 (.pus 12 (.pus 13 (.pus 14 .leaf))))))) (.cons (.pus 3 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_780_ok :
    checkClassRefuted (getClassList 780) specs_780 gt_780 = true := by
  decide +kernel

theorem class_780_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 780)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 780 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 780).length := by
    cases h : getClassList 780
    · simp [h] at hm
    · simp
  have hle : (getClassList 780).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 780) hpos hle specs_780 gt_780 class_780_ok

private def specs_737 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_737 : GTree := (.bc 0 [24, 25, 26, 27, 28, 29, 30, 31, 32, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] (.cons (.pus 12 (.pus 16 (.pus 19 (.pus 20 (.pus 23 (.pus 29 (.pus 30 (.pus 31 (.pus 32 (.pus 1 .leaf)))))))))) (.cons (.pus 9 (.pus 12 (.pus 16 (.pus 19 (.pus 20 (.pus 23 (.pus 26 .leaf))))))) (.cons (.pus 5 (.pus 6 (.pus 10 (.pus 11 (.pus 12 (.pus 14 (.pus 15 (.pus 16 .leaf)))))))) (.cons (.pus 9 (.pus 12 (.pus 15 (.pus 16 (.pus 19 (.pus 20 (.pus 21 .leaf))))))) (.cons (.pus 6 (.pus 10 (.pus 12 (.pus 15 (.pus 16 (.pus 17 (.pus 19 .leaf))))))) (.cons (.pus 3 (.pus 5 (.pus 7 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 3 (.pus 4 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_737_ok :
    checkClassRefuted (getClassList 737) specs_737 gt_737 = true := by
  decide +kernel

theorem class_737_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 737)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 737 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 737).length := by
    cases h : getClassList 737
    · simp [h] at hm
    · simp
  have hle : (getClassList 737).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 737) hpos hle specs_737 gt_737 class_737_ok

private def specs_653 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_653 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 (.pus 9 (.pus 10 .leaf)))))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 (.pus 8 (.pus 9 .leaf)))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 .leaf)))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 3 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_653_ok :
    checkClassRefuted (getClassList 653) specs_653 gt_653 = true := by
  decide +kernel

theorem class_653_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 653)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 653 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 653).length := by
    cases h : getClassList 653
    · simp [h] at hm
    · simp
  have hle : (getClassList 653).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 653) hpos hle specs_653 gt_653 class_653_ok

private def specs_505 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_505 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 2 (.pus 6 (.pus 7 .leaf))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 .leaf)))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_505_ok :
    checkClassRefuted (getClassList 505) specs_505 gt_505 = true := by
  decide +kernel

theorem class_505_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 505)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 505 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 505).length := by
    cases h : getClassList 505
    · simp [h] at hm
    · simp
  have hle : (getClassList 505).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 505) hpos hle specs_505 gt_505 class_505_ok

private def specs_438 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_438 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 5, 6, 7, 8, 14, 15, 16, 17] (.cons .leaf (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_438_ok :
    checkClassRefuted (getClassList 438) specs_438 gt_438 = true := by
  decide +kernel

theorem class_438_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 438)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 438 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 438).length := by
    cases h : getClassList 438
    · simp [h] at hm
    · simp
  have hle : (getClassList 438).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 438) hpos hle specs_438 gt_438 class_438_ok

private def specs_197 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_197 : GTree := (.pus 5 .leaf)

private theorem class_197_ok :
    checkClassRefuted (getClassList 197) specs_197 gt_197 = true := by
  decide +kernel

theorem class_197_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 197)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 197 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 197).length := by
    cases h : getClassList 197
    · simp [h] at hm
    · simp
  have hle : (getClassList 197).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 197) hpos hle specs_197 gt_197 class_197_ok

end Erdos811.C7m10
