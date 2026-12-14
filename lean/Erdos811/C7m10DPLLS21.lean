import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_7_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 7 ((specs_811.drop 7).take 1) = true := by
  decide +kernel

private def specs_214 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_214 : GTree := (.pus 6 .leaf)

private theorem class_214_ok :
    checkClassRefuted (getClassList 214) specs_214 gt_214 = true := by
  decide +kernel

theorem class_214_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 214)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 214 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 214).length := by
    cases h : getClassList 214
    · simp [h] at hm
    · simp
  have hle : (getClassList 214).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 214) hpos hle specs_214 gt_214 class_214_ok

end Erdos811.C7m10
