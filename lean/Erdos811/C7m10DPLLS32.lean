import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_22_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 22 ((specs_811.drop 22).take 1) = true := by
  decide +kernel

private def specs_411 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_411 : GTree := (.pus 17 (.pus 22 (.pus 5 .leaf)))

private theorem class_411_ok :
    checkClassRefuted (getClassList 411) specs_411 gt_411 = true := by
  decide +kernel

theorem class_411_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 411)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 411 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 411).length := by
    cases h : getClassList 411
    · simp [h] at hm
    · simp
  have hle : (getClassList 411).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 411) hpos hle specs_411 gt_411 class_411_ok

private def specs_32 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_32 : GTree := .leaf

private theorem class_32_ok :
    checkClassRefuted (getClassList 32) specs_32 gt_32 = true := by
  decide +kernel

theorem class_32_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 32)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 32 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 32).length := by
    cases h : getClassList 32
    · simp [h] at hm
    · simp
  have hle : (getClassList 32).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 32) hpos hle specs_32 gt_32 class_32_ok

end Erdos811.C7m10
