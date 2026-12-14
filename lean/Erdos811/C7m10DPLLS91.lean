import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_807_5_1_ok :
    checkCutSlice (getClassList 807) apAnc_807 5 ((specs_807.drop 5).take 1) = true := by
  decide +kernel

private def specs_592 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_592 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 6 (.pus 8 .leaf))) (.cons (.pus 1 (.pus 2 (.pus 6 .leaf))) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_592_ok :
    checkClassRefuted (getClassList 592) specs_592 gt_592 = true := by
  decide +kernel

theorem class_592_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 592)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 592 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 592).length := by
    cases h : getClassList 592
    · simp [h] at hm
    · simp
  have hle : (getClassList 592).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 592) hpos hle specs_592 gt_592 class_592_ok

private def specs_432 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_432 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_432_ok :
    checkClassRefuted (getClassList 432) specs_432 gt_432 = true := by
  decide +kernel

theorem class_432_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 432)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 432 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 432).length := by
    cases h : getClassList 432
    · simp [h] at hm
    · simp
  have hle : (getClassList 432).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 432) hpos hle specs_432 gt_432 class_432_ok

private def specs_199 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_199 : GTree := (.pus 6 .leaf)

private theorem class_199_ok :
    checkClassRefuted (getClassList 199) specs_199 gt_199 = true := by
  decide +kernel

theorem class_199_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 199)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 199 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 199).length := by
    cases h : getClassList 199
    · simp [h] at hm
    · simp
  have hle : (getClassList 199).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 199) hpos hle specs_199 gt_199 class_199_ok

end Erdos811.C7m10
