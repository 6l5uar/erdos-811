import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_20_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 20 ((specs_811.drop 20).take 1) = true := by
  decide +kernel

private def specs_235 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_235 : GTree := (.pus 6 .leaf)

private theorem class_235_ok :
    checkClassRefuted (getClassList 235) specs_235 gt_235 = true := by
  decide +kernel

theorem class_235_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 235)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 235 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 235).length := by
    cases h : getClassList 235
    · simp [h] at hm
    · simp
  have hle : (getClassList 235).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 235) hpos hle specs_235 gt_235 class_235_ok

end Erdos811.C7m10
