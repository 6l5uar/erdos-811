import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_806_1_3_ok :
    checkCutSlice (getClassList 806) apAnc_806 1 ((specs_806.drop 1).take 3) = true := by
  decide +kernel

private def specs_593 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_593 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 26, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 3 (.pus 6 (.pus 7 (.pus 9 (.pus 10 (.pus 11 .leaf)))))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 6 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_593_ok :
    checkClassRefuted (getClassList 593) specs_593 gt_593 = true := by
  decide +kernel

theorem class_593_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 593)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 593 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 593).length := by
    cases h : getClassList 593
    · simp [h] at hm
    · simp
  have hle : (getClassList 593).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 593) hpos hle specs_593 gt_593 class_593_ok

private def specs_546 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_546 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 6 .leaf) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_546_ok :
    checkClassRefuted (getClassList 546) specs_546 gt_546 = true := by
  decide +kernel

theorem class_546_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 546)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 546 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 546).length := by
    cases h : getClassList 546
    · simp [h] at hm
    · simp
  have hle : (getClassList 546).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 546) hpos hle specs_546 gt_546 class_546_ok

private def specs_291 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_291 : GTree := (.pus 15 (.pus 17 .leaf))

private theorem class_291_ok :
    checkClassRefuted (getClassList 291) specs_291 gt_291 = true := by
  decide +kernel

theorem class_291_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 291)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 291 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 291).length := by
    cases h : getClassList 291
    · simp [h] at hm
    · simp
  have hle : (getClassList 291).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 291) hpos hle specs_291 gt_291 class_291_ok

private def specs_18 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_18 : GTree := .leaf

private theorem class_18_ok :
    checkClassRefuted (getClassList 18) specs_18 gt_18 = true := by
  decide +kernel

theorem class_18_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 18)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 18 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 18).length := by
    cases h : getClassList 18
    · simp [h] at hm
    · simp
  have hle : (getClassList 18).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 18) hpos hle specs_18 gt_18 class_18_ok

end Erdos811.C7m10
