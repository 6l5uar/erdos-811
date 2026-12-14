import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_809_5_1_ok :
    checkCutSlice (getClassList 809) apAnc_809 5 ((specs_809.drop 5).take 1) = true := by
  decide +kernel

private def specs_209 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_209 : GTree := (.pus 5 .leaf)

private theorem class_209_ok :
    checkClassRefuted (getClassList 209) specs_209 gt_209 = true := by
  decide +kernel

theorem class_209_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 209)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 209 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 209).length := by
    cases h : getClassList 209
    · simp [h] at hm
    · simp
  have hle : (getClassList 209).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 209) hpos hle specs_209 gt_209 class_209_ok

end Erdos811.C7m10
