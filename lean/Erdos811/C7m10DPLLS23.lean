import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_2_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 2 ((specs_811.drop 2).take 1) = true := by
  decide +kernel

private def specs_205 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_205 : GTree := (.pus 4 .leaf)

private theorem class_205_ok :
    checkClassRefuted (getClassList 205) specs_205 gt_205 = true := by
  decide +kernel

theorem class_205_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 205)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 205 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 205).length := by
    cases h : getClassList 205
    · simp [h] at hm
    · simp
  have hle : (getClassList 205).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 205) hpos hle specs_205 gt_205 class_205_ok

end Erdos811.C7m10
