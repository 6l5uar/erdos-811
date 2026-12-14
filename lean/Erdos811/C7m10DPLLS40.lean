import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_810_0_1_ok :
    checkCutSlice (getClassList 810) apAnc_810 0 ((specs_810.drop 0).take 1) = true := by
  decide +kernel

private def specs_372 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_372 : GTree := (.pus 18 (.bc 1 [17, 19, 20, 21, 22, 23, 5, 6, 7, 13, 14, 15, 16] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_372_ok :
    checkClassRefuted (getClassList 372) specs_372 gt_372 = true := by
  decide +kernel

theorem class_372_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 372)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 372 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 372).length := by
    cases h : getClassList 372
    · simp [h] at hm
    · simp
  have hle : (getClassList 372).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 372) hpos hle specs_372 gt_372 class_372_ok

private def specs_48 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_48 : GTree := .leaf

private theorem class_48_ok :
    checkClassRefuted (getClassList 48) specs_48 gt_48 = true := by
  decide +kernel

theorem class_48_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 48)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 48 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 48).length := by
    cases h : getClassList 48
    · simp [h] at hm
    · simp
  have hle : (getClassList 48).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 48) hpos hle specs_48 gt_48 class_48_ok

end Erdos811.C7m10
