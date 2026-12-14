import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_15_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 15 ((specs_811.drop 15).take 1) = true := by
  decide +kernel

private def specs_223 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_223 : GTree := (.pus 20 .leaf)

private theorem class_223_ok :
    checkClassRefuted (getClassList 223) specs_223 gt_223 = true := by
  decide +kernel

theorem class_223_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 223)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 223 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 223).length := by
    cases h : getClassList 223
    · simp [h] at hm
    · simp
  have hle : (getClassList 223).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 223) hpos hle specs_223 gt_223 class_223_ok

end Erdos811.C7m10
