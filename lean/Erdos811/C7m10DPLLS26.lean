import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_21_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 21 ((specs_811.drop 21).take 1) = true := by
  decide +kernel

private def specs_185 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_185 : GTree := (.pus 1 .leaf)

private theorem class_185_ok :
    checkClassRefuted (getClassList 185) specs_185 gt_185 = true := by
  decide +kernel

theorem class_185_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 185)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 185 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 185).length := by
    cases h : getClassList 185
    · simp [h] at hm
    · simp
  have hle : (getClassList 185).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 185) hpos hle specs_185 gt_185 class_185_ok

private def specs_54 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_54 : GTree := .leaf

private theorem class_54_ok :
    checkClassRefuted (getClassList 54) specs_54 gt_54 = true := by
  decide +kernel

theorem class_54_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 54)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 54 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 54).length := by
    cases h : getClassList 54
    · simp [h] at hm
    · simp
  have hle : (getClassList 54).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 54) hpos hle specs_54 gt_54 class_54_ok

end Erdos811.C7m10
