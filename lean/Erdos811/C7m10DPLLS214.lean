import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

private def specs_750 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_750 : GTree := (.bc 2 [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 3, 4, 5, 6, 7, 8, 9, 10, 19, 20, 21, 22, 1, 2] (.cons (.pus 17 (.pus 18 (.pus 22 (.pus 29 (.pus 30 (.pus 32 (.pus 1 (.pus 5 (.pus 6 (.pus 9 (.pus 10 .leaf))))))))))) (.cons (.pus 16 (.pus 18 (.sp 25 (.pus 4 (.pua 5 24 (.pua 6 24 (.pus 7 (.pus 8 .leaf))))) (.sp 26 (.pua 3 24 (.pua 4 26 (.pua 5 24 (.pua 6 24 (.pua 7 24 .leaf))))) (.pus 15 (.pus 17 (.pus 22 (.pus 27 (.pus 31 .leaf))))))))) (.cons (.pus 14 (.pus 18 (.pus 1 (.sp 26 .leaf (.pus 13 (.pus 16 (.pus 17 (.pus 20 (.pus 21 .leaf))))))))) (.cons (.pus 15 (.pus 17 (.pus 22 (.pus 29 (.pus 30 (.pus 32 (.pus 1 (.pus 3 .leaf)))))))) (.cons (.pus 13 (.pus 17 (.pus 21 (.pus 22 (.pus 28 (.pus 29 (.pus 30 .leaf))))))) (.cons (.pus 15 (.pus 16 (.pus 17 (.pus 18 (.pus 19 (.pus 20 .leaf)))))) (.cons (.pus 11 (.pus 12 (.pus 14 (.pus 15 (.pus 16 .leaf))))) (.cons (.pus 11 (.pus 12 (.pus 13 (.pus 14 .leaf)))) (.cons (.pus 11 (.pus 12 (.pus 13 (.pus 14 .leaf)))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))))

private theorem class_750_ok :
    checkClassRefuted (getClassList 750) specs_750 gt_750 = true := by
  decide +kernel

theorem class_750_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 750)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 750 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 750).length := by
    cases h : getClassList 750
    · simp [h] at hm
    · simp
  have hle : (getClassList 750).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 750) hpos hle specs_750 gt_750 class_750_ok

theorem cutslice_804_8_1_ok :
    checkCutSlice (getClassList 804) apAnc_804 8 ((specs_804.drop 8).take 1) = true := by
  decide +kernel

private def specs_657 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_657 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 2 (.pus 5 (.pus 6 (.pus 9 (.pus 10 (.pus 13 (.pus 14 .leaf))))))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 5 (.pus 6 (.pus 8 (.pus 9 .leaf))))))) (.cons (.pus 2 (.pus 5 (.pus 6 (.pus 9 (.pus 10 (.pus 12 .leaf)))))) (.cons (.pus 3 (.pus 6 (.pus 7 .leaf))) (.cons (.pus 2 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 3 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_657_ok :
    checkClassRefuted (getClassList 657) specs_657 gt_657 = true := by
  decide +kernel

theorem class_657_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 657)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 657 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 657).length := by
    cases h : getClassList 657
    · simp [h] at hm
    · simp
  have hle : (getClassList 657).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 657) hpos hle specs_657 gt_657 class_657_ok

private def specs_576 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_576 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 26, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 2 (.pus 10 (.pus 11 .leaf))) (.cons (.pus 1 (.pus 2 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_576_ok :
    checkClassRefuted (getClassList 576) specs_576 gt_576 = true := by
  decide +kernel

theorem class_576_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 576)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 576 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 576).length := by
    cases h : getClassList 576
    · simp [h] at hm
    · simp
  have hle : (getClassList 576).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 576) hpos hle specs_576 gt_576 class_576_ok

private def specs_423 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_423 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 7, 8, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_423_ok :
    checkClassRefuted (getClassList 423) specs_423 gt_423 = true := by
  decide +kernel

theorem class_423_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 423)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 423 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 423).length := by
    cases h : getClassList 423
    · simp [h] at hm
    · simp
  have hle : (getClassList 423).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 423) hpos hle specs_423 gt_423 class_423_ok

private def specs_201 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_201 : GTree := (.pus 3 .leaf)

private theorem class_201_ok :
    checkClassRefuted (getClassList 201) specs_201 gt_201 = true := by
  decide +kernel

theorem class_201_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 201)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 201 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 201).length := by
    cases h : getClassList 201
    · simp [h] at hm
    · simp
  have hle : (getClassList 201).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 201) hpos hle specs_201 gt_201 class_201_ok

end Erdos811.C7m10
