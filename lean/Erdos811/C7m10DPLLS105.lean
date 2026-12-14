import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_794_0_2_ok :
    checkCutSlice (getClassList 794) apAnc_794 0 ((specs_794.drop 0).take 2) = true := by
  decide +kernel

private def specs_597 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_597 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 1 (.pus 8 (.pus 9 .leaf))) (.cons (.pus 1 (.pus 5 (.pus 6 (.pus 9 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 4 (.pus 6 .leaf)) (.cons (.pus 3 (.pus 5 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_597_ok :
    checkClassRefuted (getClassList 597) specs_597 gt_597 = true := by
  decide +kernel

theorem class_597_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 597)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 597 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 597).length := by
    cases h : getClassList 597
    · simp [h] at hm
    · simp
  have hle : (getClassList 597).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 597) hpos hle specs_597 gt_597 class_597_ok

private def specs_348 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_348 : GTree := (.bc 0 [14, 15, 16, 17, 18, 19, 20, 21, 22, 5, 6, 7, 8, 9, 10, 11, 12, 13] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_348_ok :
    checkClassRefuted (getClassList 348) specs_348 gt_348 = true := by
  decide +kernel

theorem class_348_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 348)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 348 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 348).length := by
    cases h : getClassList 348
    · simp [h] at hm
    · simp
  have hle : (getClassList 348).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 348) hpos hle specs_348 gt_348 class_348_ok

private def specs_330 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_330 : GTree := (.pus 21 (.pus 22 .leaf))

private theorem class_330_ok :
    checkClassRefuted (getClassList 330) specs_330 gt_330 = true := by
  decide +kernel

theorem class_330_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 330)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 330 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 330).length := by
    cases h : getClassList 330
    · simp [h] at hm
    · simp
  have hle : (getClassList 330).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 330) hpos hle specs_330 gt_330 class_330_ok

private def specs_94 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_94 : GTree := .leaf

private theorem class_94_ok :
    checkClassRefuted (getClassList 94) specs_94 gt_94 = true := by
  decide +kernel

theorem class_94_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 94)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 94 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 94).length := by
    cases h : getClassList 94
    · simp [h] at hm
    · simp
  have hle : (getClassList 94).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 94) hpos hle specs_94 gt_94 class_94_ok

end Erdos811.C7m10
