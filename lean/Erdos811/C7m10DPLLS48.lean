import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem root_792_ok :
    checkRootOnly (getClassList 792) apAnc_792 gt_792 = true := by
  decide +kernel

private def specs_375 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_375 : GTree := (.pus 20 (.bc 0 [17, 18, 19, 21, 22, 23, 9, 10, 11, 12, 13, 14, 15, 16] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_375_ok :
    checkClassRefuted (getClassList 375) specs_375 gt_375 = true := by
  decide +kernel

theorem class_375_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 375)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 375 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 375).length := by
    cases h : getClassList 375
    · simp [h] at hm
    · simp
  have hle : (getClassList 375).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 375) hpos hle specs_375 gt_375 class_375_ok

private def specs_227 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_227 : GTree := (.pus 6 .leaf)

private theorem class_227_ok :
    checkClassRefuted (getClassList 227) specs_227 gt_227 = true := by
  decide +kernel

theorem class_227_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 227)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 227 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 227).length := by
    cases h : getClassList 227
    · simp [h] at hm
    · simp
  have hle : (getClassList 227).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 227) hpos hle specs_227 gt_227 class_227_ok

end Erdos811.C7m10
