import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_24_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 24 ((specs_811.drop 24).take 1) = true := by
  decide +kernel

private def specs_519 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_519 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 2 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons .leaf (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_519_ok :
    checkClassRefuted (getClassList 519) specs_519 gt_519 = true := by
  decide +kernel

theorem class_519_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 519)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 519 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 519).length := by
    cases h : getClassList 519
    · simp [h] at hm
    · simp
  have hle : (getClassList 519).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 519) hpos hle specs_519 gt_519 class_519_ok

private def specs_328 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_328 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 10, 11, 12, 13, 14] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))

private theorem class_328_ok :
    checkClassRefuted (getClassList 328) specs_328 gt_328 = true := by
  decide +kernel

theorem class_328_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 328)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 328 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 328).length := by
    cases h : getClassList 328
    · simp [h] at hm
    · simp
  have hle : (getClassList 328).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 328) hpos hle specs_328 gt_328 class_328_ok

private def specs_101 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_101 : GTree := .leaf

private theorem class_101_ok :
    checkClassRefuted (getClassList 101) specs_101 gt_101 = true := by
  decide +kernel

theorem class_101_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 101)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 101 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 101).length := by
    cases h : getClassList 101
    · simp [h] at hm
    · simp
  have hle : (getClassList 101).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 101) hpos hle specs_101 gt_101 class_101_ok

end Erdos811.C7m10
