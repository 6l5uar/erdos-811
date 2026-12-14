import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem root_807_ok :
    checkRootOnly (getClassList 807) apAnc_807 gt_807 = true := by
  decide +kernel

private def specs_567 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_567 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 7 (.pus 8 .leaf))) (.cons (.pus 2 (.pus 6 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_567_ok :
    checkClassRefuted (getClassList 567) specs_567 gt_567 = true := by
  decide +kernel

theorem class_567_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 567)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 567 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 567).length := by
    cases h : getClassList 567
    · simp [h] at hm
    · simp
  have hle : (getClassList 567).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 567) hpos hle specs_567 gt_567 class_567_ok

private def specs_383 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_383 : GTree := (.pus 19 (.bc 0 [17, 18, 20, 21, 22, 23, 10, 11, 12, 13, 14, 15, 16] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_383_ok :
    checkClassRefuted (getClassList 383) specs_383 gt_383 = true := by
  decide +kernel

theorem class_383_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 383)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 383 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 383).length := by
    cases h : getClassList 383
    · simp [h] at hm
    · simp
  have hle : (getClassList 383).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 383) hpos hle specs_383 gt_383 class_383_ok

private def specs_129 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_129 : GTree := .leaf

private theorem class_129_ok :
    checkClassRefuted (getClassList 129) specs_129 gt_129 = true := by
  decide +kernel

theorem class_129_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 129)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 129 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 129).length := by
    cases h : getClassList 129
    · simp [h] at hm
    · simp
  have hle : (getClassList 129).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 129) hpos hle specs_129 gt_129 class_129_ok

end Erdos811.C7m10
