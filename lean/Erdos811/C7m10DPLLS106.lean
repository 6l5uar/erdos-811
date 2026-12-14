import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_798_4_2_ok :
    checkCutSlice (getClassList 798) apAnc_798 4 ((specs_798.drop 4).take 2) = true := by
  decide +kernel

private def specs_609 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_609 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 6 (.pus 7 (.pus 9 .leaf))) (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_609_ok :
    checkClassRefuted (getClassList 609) specs_609 gt_609 = true := by
  decide +kernel

theorem class_609_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 609)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 609 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 609).length := by
    cases h : getClassList 609
    · simp [h] at hm
    · simp
  have hle : (getClassList 609).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 609) hpos hle specs_609 gt_609 class_609_ok

private def specs_448 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_448 : GTree := (.bc 1 [17, 18, 19, 20, 21, 22, 23, 24, 5, 6, 13, 14, 15, 16] (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_448_ok :
    checkClassRefuted (getClassList 448) specs_448 gt_448 = true := by
  decide +kernel

theorem class_448_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 448)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 448 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 448).length := by
    cases h : getClassList 448
    · simp [h] at hm
    · simp
  have hle : (getClassList 448).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 448) hpos hle specs_448 gt_448 class_448_ok

private def specs_130 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_130 : GTree := (.pus 7 .leaf)

private theorem class_130_ok :
    checkClassRefuted (getClassList 130) specs_130 gt_130 = true := by
  decide +kernel

theorem class_130_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 130)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 130 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 130).length := by
    cases h : getClassList 130
    · simp [h] at hm
    · simp
  have hle : (getClassList 130).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 130) hpos hle specs_130 gt_130 class_130_ok

private def specs_55 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_55 : GTree := .leaf

private theorem class_55_ok :
    checkClassRefuted (getClassList 55) specs_55 gt_55 = true := by
  decide +kernel

theorem class_55_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 55)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 55 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 55).length := by
    cases h : getClassList 55
    · simp [h] at hm
    · simp
  have hle : (getClassList 55).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 55) hpos hle specs_55 gt_55 class_55_ok

end Erdos811.C7m10
