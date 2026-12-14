import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_804_2_1_ok :
    checkCutSlice (getClassList 804) apAnc_804 2 ((specs_804.drop 2).take 1) = true := by
  decide +kernel

private def specs_672 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_672 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 15, 16, 17, 18, 19, 20] (.cons (.pus 10 (.pus 12 (.pus 13 (.pus 14 (.pus 16 (.pus 18 (.pus 20 (.pus 25 (.pus 26 .leaf))))))))) (.cons (.pus 9 (.pus 10 (.pus 11 (.pus 12 (.pus 13 (.pus 14 (.pus 15 (.pus 16 .leaf)))))))) (.cons (.pus 8 (.pus 10 (.pus 11 (.pus 12 (.pus 13 (.pus 14 (.pus 15 .leaf))))))) (.cons (.pus 7 (.pus 9 (.pus 10 (.pus 11 (.pus 12 (.pus 13 .leaf)))))) (.cons (.pus 7 (.pus 8 (.pus 9 (.pus 10 (.pus 11 .leaf))))) (.cons (.pus 7 (.pus 8 (.pus 9 (.pus 10 .leaf)))) (.cons (.pus 1 (.pus 5 (.pus 7 .leaf))) (.cons (.pus 4 (.pus 5 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_672_ok :
    checkClassRefuted (getClassList 672) specs_672 gt_672 = true := by
  decide +kernel

theorem class_672_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 672)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 672 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 672).length := by
    cases h : getClassList 672
    · simp [h] at hm
    · simp
  have hle : (getClassList 672).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 672) hpos hle specs_672 gt_672 class_672_ok

private def specs_495 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_495 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 25, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 1 (.pus 5 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 4 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_495_ok :
    checkClassRefuted (getClassList 495) specs_495 gt_495 = true := by
  decide +kernel

theorem class_495_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 495)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 495 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 495).length := by
    cases h : getClassList 495
    · simp [h] at hm
    · simp
  have hle : (getClassList 495).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 495) hpos hle specs_495 gt_495 class_495_ok

private def specs_389 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_389 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 23, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 2 (.pus 9 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_389_ok :
    checkClassRefuted (getClassList 389) specs_389 gt_389 = true := by
  decide +kernel

theorem class_389_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 389)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 389 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 389).length := by
    cases h : getClassList 389
    · simp [h] at hm
    · simp
  have hle : (getClassList 389).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 389) hpos hle specs_389 gt_389 class_389_ok

private def specs_312 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_312 : GTree := (.pus 17 (.pus 18 .leaf))

private theorem class_312_ok :
    checkClassRefuted (getClassList 312) specs_312 gt_312 = true := by
  decide +kernel

theorem class_312_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 312)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 312 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 312).length := by
    cases h : getClassList 312
    · simp [h] at hm
    · simp
  have hle : (getClassList 312).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 312) hpos hle specs_312 gt_312 class_312_ok

private def specs_75 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_75 : GTree := .leaf

private theorem class_75_ok :
    checkClassRefuted (getClassList 75) specs_75 gt_75 = true := by
  decide +kernel

theorem class_75_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 75)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 75 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 75).length := by
    cases h : getClassList 75
    · simp [h] at hm
    · simp
  have hle : (getClassList 75).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 75) hpos hle specs_75 gt_75 class_75_ok

end Erdos811.C7m10
