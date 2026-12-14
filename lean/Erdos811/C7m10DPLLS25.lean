import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_810_3_1_ok :
    checkCutSlice (getClassList 810) apAnc_810 3 ((specs_810.drop 3).take 1) = true := by
  decide +kernel

private def specs_135 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_135 : GTree := (.pus 5 .leaf)

private theorem class_135_ok :
    checkClassRefuted (getClassList 135) specs_135 gt_135 = true := by
  decide +kernel

theorem class_135_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 135)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 135 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 135).length := by
    cases h : getClassList 135
    · simp [h] at hm
    · simp
  have hle : (getClassList 135).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 135) hpos hle specs_135 gt_135 class_135_ok

private def specs_63 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_63 : GTree := .leaf

private theorem class_63_ok :
    checkClassRefuted (getClassList 63) specs_63 gt_63 = true := by
  decide +kernel

theorem class_63_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 63)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 63 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 63).length := by
    cases h : getClassList 63
    · simp [h] at hm
    · simp
  have hle : (getClassList 63).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 63) hpos hle specs_63 gt_63 class_63_ok

end Erdos811.C7m10
