import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_797_1_2_ok :
    checkCutSlice (getClassList 797) apAnc_797 1 ((specs_797.drop 1).take 2) = true := by
  decide +kernel

private def specs_251 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_251 : GTree := (.bc 2 [13, 14, 15, 16, 17, 18, 19, 20, 21, 2, 3, 4, 5, 10, 11, 12, 1] (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_251_ok :
    checkClassRefuted (getClassList 251) specs_251 gt_251 = true := by
  decide +kernel

theorem class_251_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 251)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 251 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 251).length := by
    cases h : getClassList 251
    · simp [h] at hm
    · simp
  have hle : (getClassList 251).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 251) hpos hle specs_251 gt_251 class_251_ok

private def specs_210 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_210 : GTree := (.pus 6 .leaf)

private theorem class_210_ok :
    checkClassRefuted (getClassList 210) specs_210 gt_210 = true := by
  decide +kernel

theorem class_210_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 210)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 210 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 210).length := by
    cases h : getClassList 210
    · simp [h] at hm
    · simp
  have hle : (getClassList 210).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 210) hpos hle specs_210 gt_210 class_210_ok

end Erdos811.C7m10
