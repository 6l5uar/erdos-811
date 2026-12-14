import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_790_0_3_ok :
    checkCutSlice (getClassList 790) apAnc_790 0 ((specs_790.drop 0).take 3) = true := by
  decide +kernel

private def specs_569 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_569 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 7 (.pus 8 .leaf)) (.cons (.pus 3 (.pus 6 .leaf)) (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_569_ok :
    checkClassRefuted (getClassList 569) specs_569 gt_569 = true := by
  decide +kernel

theorem class_569_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 569)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 569 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 569).length := by
    cases h : getClassList 569
    · simp [h] at hm
    · simp
  have hle : (getClassList 569).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 569) hpos hle specs_569 gt_569 class_569_ok

private def specs_347 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_347 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 9, 10, 11, 12, 13, 14] (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_347_ok :
    checkClassRefuted (getClassList 347) specs_347 gt_347 = true := by
  decide +kernel

theorem class_347_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 347)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 347 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 347).length := by
    cases h : getClassList 347
    · simp [h] at hm
    · simp
  have hle : (getClassList 347).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 347) hpos hle specs_347 gt_347 class_347_ok

private def specs_22 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_22 : GTree := .leaf

private theorem class_22_ok :
    checkClassRefuted (getClassList 22) specs_22 gt_22 = true := by
  decide +kernel

theorem class_22_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 22)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 22 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 22).length := by
    cases h : getClassList 22
    · simp [h] at hm
    · simp
  have hle : (getClassList 22).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 22) hpos hle specs_22 gt_22 class_22_ok

end Erdos811.C7m10
