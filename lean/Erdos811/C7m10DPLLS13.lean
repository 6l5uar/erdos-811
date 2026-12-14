import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_19_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 19 ((specs_811.drop 19).take 1) = true := by
  decide +kernel

private def specs_248 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_248 : GTree := (.pus 5 .leaf)

private theorem class_248_ok :
    checkClassRefuted (getClassList 248) specs_248 gt_248 = true := by
  decide +kernel

theorem class_248_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 248)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 248 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 248).length := by
    cases h : getClassList 248
    · simp [h] at hm
    · simp
  have hle : (getClassList 248).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 248) hpos hle specs_248 gt_248 class_248_ok

end Erdos811.C7m10
