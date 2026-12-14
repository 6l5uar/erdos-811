import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_809_6_1_ok :
    checkCutSlice (getClassList 809) apAnc_809 6 ((specs_809.drop 6).take 1) = true := by
  decide +kernel

private def specs_400 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_400 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 8, 9, 10, 11, 12, 13, 14, 15] (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_400_ok :
    checkClassRefuted (getClassList 400) specs_400 gt_400 = true := by
  decide +kernel

theorem class_400_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 400)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 400 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 400).length := by
    cases h : getClassList 400
    · simp [h] at hm
    · simp
  have hle : (getClassList 400).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 400) hpos hle specs_400 gt_400 class_400_ok

private def specs_175 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_175 : GTree := (.pus 6 .leaf)

private theorem class_175_ok :
    checkClassRefuted (getClassList 175) specs_175 gt_175 = true := by
  decide +kernel

theorem class_175_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 175)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 175 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 175).length := by
    cases h : getClassList 175
    · simp [h] at hm
    · simp
  have hle : (getClassList 175).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 175) hpos hle specs_175 gt_175 class_175_ok

end Erdos811.C7m10
