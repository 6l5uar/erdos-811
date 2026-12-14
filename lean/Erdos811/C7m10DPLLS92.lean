import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem root_799_ok :
    checkRootOnly (getClassList 799) apAnc_799 gt_799 = true := by
  decide +kernel

private def specs_575 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_575 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 8 (.pus 9 .leaf))) (.cons (.pus 1 (.pus 2 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_575_ok :
    checkClassRefuted (getClassList 575) specs_575 gt_575 = true := by
  decide +kernel

theorem class_575_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 575)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 575 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 575).length := by
    cases h : getClassList 575
    · simp [h] at hm
    · simp
  have hle : (getClassList 575).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 575) hpos hle specs_575 gt_575 class_575_ok

private def specs_360 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_360 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_360_ok :
    checkClassRefuted (getClassList 360) specs_360 gt_360 = true := by
  decide +kernel

theorem class_360_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 360)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 360 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 360).length := by
    cases h : getClassList 360
    · simp [h] at hm
    · simp
  have hle : (getClassList 360).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 360) hpos hle specs_360 gt_360 class_360_ok

private def specs_171 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_171 : GTree := (.pus 5 .leaf)

private theorem class_171_ok :
    checkClassRefuted (getClassList 171) specs_171 gt_171 = true := by
  decide +kernel

theorem class_171_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 171)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 171 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 171).length := by
    cases h : getClassList 171
    · simp [h] at hm
    · simp
  have hle : (getClassList 171).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 171) hpos hle specs_171 gt_171 class_171_ok

private def specs_123 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_123 : GTree := .leaf

private theorem class_123_ok :
    checkClassRefuted (getClassList 123) specs_123 gt_123 = true := by
  decide +kernel

theorem class_123_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 123)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 123 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 123).length := by
    cases h : getClassList 123
    · simp [h] at hm
    · simp
  have hle : (getClassList 123).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 123) hpos hle specs_123 gt_123 class_123_ok

end Erdos811.C7m10
