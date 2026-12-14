import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_4_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 4 ((specs_811.drop 4).take 1) = true := by
  decide +kernel

private def specs_380 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_380 : GTree := (.pus 9 (.pus 10 (.pus 11 .leaf)))

private theorem class_380_ok :
    checkClassRefuted (getClassList 380) specs_380 gt_380 = true := by
  decide +kernel

theorem class_380_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 380)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 380 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 380).length := by
    cases h : getClassList 380
    · simp [h] at hm
    · simp
  have hle : (getClassList 380).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 380) hpos hle specs_380 gt_380 class_380_ok

private def specs_28 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_28 : GTree := .leaf

private theorem class_28_ok :
    checkClassRefuted (getClassList 28) specs_28 gt_28 = true := by
  decide +kernel

theorem class_28_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 28)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 28 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 28).length := by
    cases h : getClassList 28
    · simp [h] at hm
    · simp
  have hle : (getClassList 28).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 28) hpos hle specs_28 gt_28 class_28_ok

end Erdos811.C7m10
