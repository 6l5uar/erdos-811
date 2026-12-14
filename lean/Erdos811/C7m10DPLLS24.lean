import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_809_3_1_ok :
    checkCutSlice (getClassList 809) apAnc_809 3 ((specs_809.drop 3).take 1) = true := by
  decide +kernel

private def specs_136 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_136 : GTree := (.pus 4 .leaf)

private theorem class_136_ok :
    checkClassRefuted (getClassList 136) specs_136 gt_136 = true := by
  decide +kernel

theorem class_136_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 136)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 136 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 136).length := by
    cases h : getClassList 136
    · simp [h] at hm
    · simp
  have hle : (getClassList 136).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 136) hpos hle specs_136 gt_136 class_136_ok

private def specs_65 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_65 : GTree := .leaf

private theorem class_65_ok :
    checkClassRefuted (getClassList 65) specs_65 gt_65 = true := by
  decide +kernel

theorem class_65_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 65)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 65 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 65).length := by
    cases h : getClassList 65
    · simp [h] at hm
    · simp
  have hle : (getClassList 65).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 65) hpos hle specs_65 gt_65 class_65_ok

end Erdos811.C7m10
