import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_807_11_2_ok :
    checkCutSlice (getClassList 807) apAnc_807 11 ((specs_807.drop 11).take 2) = true := by
  decide +kernel

private def specs_544 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_544 : GTree := (.bc 3 [17, 18, 19, 20, 21, 22, 23, 24, 25, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 1] (.cons (.pus 4 (.pus 7 (.pus 10 (.pus 11 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_544_ok :
    checkClassRefuted (getClassList 544) specs_544 gt_544 = true := by
  decide +kernel

theorem class_544_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 544)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 544 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 544).length := by
    cases h : getClassList 544
    · simp [h] at hm
    · simp
  have hle : (getClassList 544).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 544) hpos hle specs_544 gt_544 class_544_ok

private def specs_366 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_366 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 4 (.pus 6 .leaf)) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_366_ok :
    checkClassRefuted (getClassList 366) specs_366 gt_366 = true := by
  decide +kernel

theorem class_366_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 366)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 366 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 366).length := by
    cases h : getClassList 366
    · simp [h] at hm
    · simp
  have hle : (getClassList 366).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 366) hpos hle specs_366 gt_366 class_366_ok

private def specs_139 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_139 : GTree := (.pus 5 .leaf)

private theorem class_139_ok :
    checkClassRefuted (getClassList 139) specs_139 gt_139 = true := by
  decide +kernel

theorem class_139_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 139)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 139 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 139).length := by
    cases h : getClassList 139
    · simp [h] at hm
    · simp
  have hle : (getClassList 139).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 139) hpos hle specs_139 gt_139 class_139_ok

private def specs_70 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_70 : GTree := .leaf

private theorem class_70_ok :
    checkClassRefuted (getClassList 70) specs_70 gt_70 = true := by
  decide +kernel

theorem class_70_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 70)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 70 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 70).length := by
    cases h : getClassList 70
    · simp [h] at hm
    · simp
  have hle : (getClassList 70).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 70) hpos hle specs_70 gt_70 class_70_ok

end Erdos811.C7m10
