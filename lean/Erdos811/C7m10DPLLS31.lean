import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_808_2_1_ok :
    checkCutSlice (getClassList 808) apAnc_808 2 ((specs_808.drop 2).take 1) = true := by
  decide +kernel

private def specs_255 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_255 : GTree := (.pus 6 (.pus 7 .leaf))

private theorem class_255_ok :
    checkClassRefuted (getClassList 255) specs_255 gt_255 = true := by
  decide +kernel

theorem class_255_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 255)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 255 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 255).length := by
    cases h : getClassList 255
    · simp [h] at hm
    · simp
  have hle : (getClassList 255).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 255) hpos hle specs_255 gt_255 class_255_ok

private def specs_253 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_253 : GTree := (.pus 21 .leaf)

private theorem class_253_ok :
    checkClassRefuted (getClassList 253) specs_253 gt_253 = true := by
  decide +kernel

theorem class_253_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 253)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 253 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 253).length := by
    cases h : getClassList 253
    · simp [h] at hm
    · simp
  have hle : (getClassList 253).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 253) hpos hle specs_253 gt_253 class_253_ok

end Erdos811.C7m10
