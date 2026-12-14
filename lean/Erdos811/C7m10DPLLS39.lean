import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_808_4_1_ok :
    checkCutSlice (getClassList 808) apAnc_808 4 ((specs_808.drop 4).take 1) = true := by
  decide +kernel

private def specs_381 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_381 : GTree := (.pus 19 (.bc 0 [17, 18, 20, 21, 22, 23, 10, 11, 12, 13, 14, 15, 16] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_381_ok :
    checkClassRefuted (getClassList 381) specs_381 gt_381 = true := by
  decide +kernel

theorem class_381_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 381)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 381 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 381).length := by
    cases h : getClassList 381
    · simp [h] at hm
    · simp
  have hle : (getClassList 381).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 381) hpos hle specs_381 gt_381 class_381_ok

private def specs_59 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_59 : GTree := .leaf

private theorem class_59_ok :
    checkClassRefuted (getClassList 59) specs_59 gt_59 = true := by
  decide +kernel

theorem class_59_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 59)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 59 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 59).length := by
    cases h : getClassList 59
    · simp [h] at hm
    · simp
  have hle : (getClassList 59).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 59) hpos hle specs_59 gt_59 class_59_ok

end Erdos811.C7m10
