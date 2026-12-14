import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_808_1_1_ok :
    checkCutSlice (getClassList 808) apAnc_808 1 ((specs_808.drop 1).take 1) = true := by
  decide +kernel

private def specs_376 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_376 : GTree := (.pus 19 (.bc 1 [16, 17, 18, 20, 21, 22, 23, 5, 6, 7, 14, 15] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))

private theorem class_376_ok :
    checkClassRefuted (getClassList 376) specs_376 gt_376 = true := by
  decide +kernel

theorem class_376_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 376)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 376 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 376).length := by
    cases h : getClassList 376
    · simp [h] at hm
    · simp
  have hle : (getClassList 376).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 376) hpos hle specs_376 gt_376 class_376_ok

end Erdos811.C7m10
