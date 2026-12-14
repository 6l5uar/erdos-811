import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem root_791_ok :
    checkRootOnly (getClassList 791) apAnc_791 gt_791 = true := by
  decide +kernel

private def specs_564 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_564 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 6 .leaf) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 3 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_564_ok :
    checkClassRefuted (getClassList 564) specs_564 gt_564 = true := by
  decide +kernel

theorem class_564_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 564)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 564 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 564).length := by
    cases h : getClassList 564
    · simp [h] at hm
    · simp
  have hle : (getClassList 564).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 564) hpos hle specs_564 gt_564 class_564_ok

private def specs_417 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_417 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 7, 8, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 5 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_417_ok :
    checkClassRefuted (getClassList 417) specs_417 gt_417 = true := by
  decide +kernel

theorem class_417_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 417)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 417 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 417).length := by
    cases h : getClassList 417
    · simp [h] at hm
    · simp
  have hle : (getClassList 417).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 417) hpos hle specs_417 gt_417 class_417_ok

private def specs_176 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_176 : GTree := (.pus 6 .leaf)

private theorem class_176_ok :
    checkClassRefuted (getClassList 176) specs_176 gt_176 = true := by
  decide +kernel

theorem class_176_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 176)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 176 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 176).length := by
    cases h : getClassList 176
    · simp [h] at hm
    · simp
  have hle : (getClassList 176).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 176) hpos hle specs_176 gt_176 class_176_ok

end Erdos811.C7m10
