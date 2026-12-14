import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_808_18_3_ok :
    checkCutSlice (getClassList 808) apAnc_808 18 ((specs_808.drop 18).take 3) = true := by
  decide +kernel

private def specs_524 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_524 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 5 .leaf) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_524_ok :
    checkClassRefuted (getClassList 524) specs_524 gt_524 = true := by
  decide +kernel

theorem class_524_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 524)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 524 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 524).length := by
    cases h : getClassList 524
    · simp [h] at hm
    · simp
  have hle : (getClassList 524).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 524) hpos hle specs_524 gt_524 class_524_ok

private def specs_410 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_410 : GTree := (.pus 17 (.pus 22 (.pus 5 .leaf)))

private theorem class_410_ok :
    checkClassRefuted (getClassList 410) specs_410 gt_410 = true := by
  decide +kernel

theorem class_410_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 410)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 410 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 410).length := by
    cases h : getClassList 410
    · simp [h] at hm
    · simp
  have hle : (getClassList 410).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 410) hpos hle specs_410 gt_410 class_410_ok

private def specs_29 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_29 : GTree := .leaf

private theorem class_29_ok :
    checkClassRefuted (getClassList 29) specs_29 gt_29 = true := by
  decide +kernel

theorem class_29_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 29)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 29 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 29).length := by
    cases h : getClassList 29
    · simp [h] at hm
    · simp
  have hle : (getClassList 29).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 29) hpos hle specs_29 gt_29 class_29_ok

end Erdos811.C7m10
