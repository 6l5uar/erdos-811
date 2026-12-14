import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

private def specs_744 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_744 : GTree := (.bc 0 [24, 25, 26, 27, 28, 29, 30, 31, 32, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] (.cons (.sp 25 (.pua 6 24 (.pus 7 (.pua 8 24 (.pua 9 25 (.pua 10 24 (.pus 11 .leaf)))))) (.sp 26 (.pua 6 24 (.pua 7 26 (.pua 8 24 (.pus 9 (.pua 10 24 .leaf))))) (.sp 27 (.pua 5 24 (.pua 7 24 (.pus 8 (.pua 9 24 (.pua 10 27 .leaf))))) (.pus 7 (.pus 8 (.pus 9 (.pus 10 (.pus 11 .leaf)))))))) (.cons (.pus 4 (.pus 8 (.pus 2 (.sp 26 (.pus 5 (.pus 6 (.pua 7 26 (.pua 9 25 (.pua 10 25 .leaf))))) (.pus 6 (.pus 12 (.pus 13 (.pus 15 (.pus 17 .leaf))))))))) (.cons (.pus 2 (.pus 4 (.pus 10 (.pus 15 (.pus 19 (.pus 21 (.pus 23 (.pus 27 .leaf)))))))) (.cons (.pus 1 (.pus 3 (.pus 7 (.pus 8 (.pus 9 (.pus 11 (.pus 13 .leaf))))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 9 (.pus 10 (.pus 11 .leaf)))))) (.cons (.pus 3 (.pus 4 (.pus 9 (.pus 10 (.pus 11 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 5 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_744_ok :
    checkClassRefuted (getClassList 744) specs_744 gt_744 = true := by
  decide +kernel

theorem class_744_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 744)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 744 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 744).length := by
    cases h : getClassList 744
    · simp [h] at hm
    · simp
  have hle : (getClassList 744).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 744) hpos hle specs_744 gt_744 class_744_ok

theorem cutslice_799_7_1_ok :
    checkCutSlice (getClassList 799) apAnc_799 7 ((specs_799.drop 7).take 1) = true := by
  decide +kernel

private def specs_647 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_647 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 5 (.pus 6 (.pus 9 (.pus 10 (.pus 14 (.pus 15 .leaf)))))) (.cons (.pus 4 (.pus 6 (.pus 8 (.pus 10 (.pus 12 .leaf))))) (.cons (.pus 6 (.pus 10 (.pus 12 (.pus 13 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 2 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_647_ok :
    checkClassRefuted (getClassList 647) specs_647 gt_647 = true := by
  decide +kernel

theorem class_647_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 647)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 647 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 647).length := by
    cases h : getClassList 647
    · simp [h] at hm
    · simp
  have hle : (getClassList 647).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 647) hpos hle specs_647 gt_647 class_647_ok

private def specs_562 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_562 : GTree := (.bc 1 [19, 20, 21, 22, 23, 24, 25, 26, 5, 6, 7, 8, 15, 16, 17, 18] (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 6 .leaf) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 3 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_562_ok :
    checkClassRefuted (getClassList 562) specs_562 gt_562 = true := by
  decide +kernel

theorem class_562_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 562)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 562 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 562).length := by
    cases h : getClassList 562
    · simp [h] at hm
    · simp
  have hle : (getClassList 562).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 562) hpos hle specs_562 gt_562 class_562_ok

private def specs_479 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_479 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 4 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_479_ok :
    checkClassRefuted (getClassList 479) specs_479 gt_479 = true := by
  decide +kernel

theorem class_479_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 479)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 479 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 479).length := by
    cases h : getClassList 479
    · simp [h] at hm
    · simp
  have hle : (getClassList 479).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 479) hpos hle specs_479 gt_479 class_479_ok

private def specs_196 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_196 : GTree := (.pus 6 .leaf)

private theorem class_196_ok :
    checkClassRefuted (getClassList 196) specs_196 gt_196 = true := by
  decide +kernel

theorem class_196_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 196)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 196 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 196).length := by
    cases h : getClassList 196
    · simp [h] at hm
    · simp
  have hle : (getClassList 196).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 196) hpos hle specs_196 gt_196 class_196_ok

end Erdos811.C7m10
