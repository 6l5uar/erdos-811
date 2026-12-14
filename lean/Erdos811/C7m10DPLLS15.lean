import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_809_4_1_ok :
    checkCutSlice (getClassList 809) apAnc_809 4 ((specs_809.drop 4).take 1) = true := by
  decide +kernel

private def specs_239 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_239 : GTree := (.pus 5 .leaf)

private theorem class_239_ok :
    checkClassRefuted (getClassList 239) specs_239 gt_239 = true := by
  decide +kernel

theorem class_239_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 239)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 239 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 239).length := by
    cases h : getClassList 239
    · simp [h] at hm
    · simp
  have hle : (getClassList 239).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 239) hpos hle specs_239 gt_239 class_239_ok

end Erdos811.C7m10
