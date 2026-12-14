import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_808_0_1_ok :
    checkCutSlice (getClassList 808) apAnc_808 0 ((specs_808.drop 0).take 1) = true := by
  decide +kernel

private def specs_260 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_260 : GTree := (.pus 6 (.pus 7 .leaf))

private theorem class_260_ok :
    checkClassRefuted (getClassList 260) specs_260 gt_260 = true := by
  decide +kernel

theorem class_260_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 260)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 260 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 260).length := by
    cases h : getClassList 260
    · simp [h] at hm
    · simp
  have hle : (getClassList 260).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 260) hpos hle specs_260 gt_260 class_260_ok

private def specs_6 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_6 : GTree := .leaf

private theorem class_6_ok :
    checkClassRefuted (getClassList 6) specs_6 gt_6 = true := by
  decide +kernel

theorem class_6_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 6)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 6 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 6).length := by
    cases h : getClassList 6
    · simp [h] at hm
    · simp
  have hle : (getClassList 6).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 6) hpos hle specs_6 gt_6 class_6_ok

end Erdos811.C7m10
