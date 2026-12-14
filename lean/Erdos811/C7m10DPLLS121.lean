import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_804_0_1_ok :
    checkCutSlice (getClassList 804) apAnc_804 0 ((specs_804.drop 0).take 1) = true := by
  decide +kernel

private def specs_668 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_668 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 8 (.pus 10 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 (.pus 6 (.pus 7 .leaf)))))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 5 (.pus 6 .leaf))))) (.cons (.pus 3 .leaf) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_668_ok :
    checkClassRefuted (getClassList 668) specs_668 gt_668 = true := by
  decide +kernel

theorem class_668_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 668)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 668 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 668).length := by
    cases h : getClassList 668
    · simp [h] at hm
    · simp
  have hle : (getClassList 668).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 668) hpos hle specs_668 gt_668 class_668_ok

private def specs_468 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_468 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 2 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_468_ok :
    checkClassRefuted (getClassList 468) specs_468 gt_468 = true := by
  decide +kernel

theorem class_468_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 468)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 468 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 468).length := by
    cases h : getClassList 468
    · simp [h] at hm
    · simp
  have hle : (getClassList 468).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 468) hpos hle specs_468 gt_468 class_468_ok

private def specs_335 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_335 : GTree := (.bc 1 [15, 16, 17, 18, 19, 20, 21, 22, 5, 6, 11, 12, 13, 14] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_335_ok :
    checkClassRefuted (getClassList 335) specs_335 gt_335 = true := by
  decide +kernel

theorem class_335_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 335)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 335 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 335).length := by
    cases h : getClassList 335
    · simp [h] at hm
    · simp
  have hle : (getClassList 335).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 335) hpos hle specs_335 gt_335 class_335_ok

end Erdos811.C7m10
