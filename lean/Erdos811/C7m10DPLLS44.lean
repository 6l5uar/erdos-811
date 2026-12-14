import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_808_3_1_ok :
    checkCutSlice (getClassList 808) apAnc_808 3 ((specs_808.drop 3).take 1) = true := by
  decide +kernel

private def specs_143 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_143 : GTree := (.bc 1 [14, 15, 16, 17, 18, 19, 20, 21, 3, 4, 5, 10, 11, 12, 13] (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_143_ok :
    checkClassRefuted (getClassList 143) specs_143 gt_143 = true := by
  decide +kernel

theorem class_143_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 143)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 143 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 143).length := by
    cases h : getClassList 143
    · simp [h] at hm
    · simp
  have hle : (getClassList 143).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 143) hpos hle specs_143 gt_143 class_143_ok

private def specs_247 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_247 : GTree := (.pus 7 .leaf)

private theorem class_247_ok :
    checkClassRefuted (getClassList 247) specs_247 gt_247 = true := by
  decide +kernel

theorem class_247_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 247)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 247 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 247).length := by
    cases h : getClassList 247
    · simp [h] at hm
    · simp
  have hle : (getClassList 247).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 247) hpos hle specs_247 gt_247 class_247_ok

end Erdos811.C7m10
