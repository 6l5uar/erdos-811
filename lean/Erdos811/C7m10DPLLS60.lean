import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_9_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 9 ((specs_811.drop 9).take 1) = true := by
  decide +kernel

private def specs_457 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_457 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 10, 11, 12, 13, 14, 15, 16, 17] (.cons .leaf (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_457_ok :
    checkClassRefuted (getClassList 457) specs_457 gt_457 = true := by
  decide +kernel

theorem class_457_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 457)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 457 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 457).length := by
    cases h : getClassList 457
    · simp [h] at hm
    · simp
  have hle : (getClassList 457).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 457) hpos hle specs_457 gt_457 class_457_ok

private def specs_207 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_207 : GTree := (.pus 5 .leaf)

private theorem class_207_ok :
    checkClassRefuted (getClassList 207) specs_207 gt_207 = true := by
  decide +kernel

theorem class_207_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 207)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 207 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 207).length := by
    cases h : getClassList 207
    · simp [h] at hm
    · simp
  have hle : (getClassList 207).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 207) hpos hle specs_207 gt_207 class_207_ok

end Erdos811.C7m10
