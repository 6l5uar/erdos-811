import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_796_1_2_ok :
    checkCutSlice (getClassList 796) apAnc_796 1 ((specs_796.drop 1).take 2) = true := by
  decide +kernel

private def specs_488 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_488 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_488_ok :
    checkClassRefuted (getClassList 488) specs_488 gt_488 = true := by
  decide +kernel

theorem class_488_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 488)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 488 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 488).length := by
    cases h : getClassList 488
    · simp [h] at hm
    · simp
  have hle : (getClassList 488).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 488) hpos hle specs_488 gt_488 class_488_ok

private def specs_313 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_313 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 9, 10, 11, 12, 13, 14, 15] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_313_ok :
    checkClassRefuted (getClassList 313) specs_313 gt_313 = true := by
  decide +kernel

theorem class_313_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 313)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 313 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 313).length := by
    cases h : getClassList 313
    · simp [h] at hm
    · simp
  have hle : (getClassList 313).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 313) hpos hle specs_313 gt_313 class_313_ok

end Erdos811.C7m10
