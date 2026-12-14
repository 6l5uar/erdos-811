import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_810_1_1_ok :
    checkCutSlice (getClassList 810) apAnc_810 1 ((specs_810.drop 1).take 1) = true := by
  decide +kernel

private def specs_373 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_373 : GTree := (.pus 18 (.bc 0 [16, 17, 19, 20, 21, 22, 23, 11, 12, 13, 14, 15] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))

private theorem class_373_ok :
    checkClassRefuted (getClassList 373) specs_373 gt_373 = true := by
  decide +kernel

theorem class_373_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 373)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 373 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 373).length := by
    cases h : getClassList 373
    · simp [h] at hm
    · simp
  have hle : (getClassList 373).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 373) hpos hle specs_373 gt_373 class_373_ok

end Erdos811.C7m10
