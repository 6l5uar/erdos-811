import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_3_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 3 ((specs_811.drop 3).take 1) = true := by
  decide +kernel

private def specs_238 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_238 : GTree := (.pus 6 .leaf)

private theorem class_238_ok :
    checkClassRefuted (getClassList 238) specs_238 gt_238 = true := by
  decide +kernel

theorem class_238_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 238)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 238 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 238).length := by
    cases h : getClassList 238
    · simp [h] at hm
    · simp
  have hle : (getClassList 238).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 238) hpos hle specs_238 gt_238 class_238_ok

end Erdos811.C7m10
