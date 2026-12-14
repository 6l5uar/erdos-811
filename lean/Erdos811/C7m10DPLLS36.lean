import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_11_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 11 ((specs_811.drop 11).take 1) = true := by
  decide +kernel

private def specs_393 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_393 : GTree := (.pus 18 (.bc 0 [17, 19, 20, 21, 22, 23, 11, 12, 13, 14, 15, 16] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))

private theorem class_393_ok :
    checkClassRefuted (getClassList 393) specs_393 gt_393 = true := by
  decide +kernel

theorem class_393_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 393)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 393 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 393).length := by
    cases h : getClassList 393
    · simp [h] at hm
    · simp
  have hle : (getClassList 393).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 393) hpos hle specs_393 gt_393 class_393_ok

end Erdos811.C7m10
