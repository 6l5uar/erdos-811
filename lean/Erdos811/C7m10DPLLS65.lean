import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_807_13_3_ok :
    checkCutSlice (getClassList 807) apAnc_807 13 ((specs_807.drop 13).take 3) = true := by
  decide +kernel

private def specs_265 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_265 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_265_ok :
    checkClassRefuted (getClassList 265) specs_265 gt_265 = true := by
  decide +kernel

theorem class_265_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 265)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 265 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 265).length := by
    cases h : getClassList 265
    · simp [h] at hm
    · simp
  have hle : (getClassList 265).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 265) hpos hle specs_265 gt_265 class_265_ok

private def specs_154 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_154 : GTree := (.pus 5 .leaf)

private theorem class_154_ok :
    checkClassRefuted (getClassList 154) specs_154 gt_154 = true := by
  decide +kernel

theorem class_154_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 154)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 154 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 154).length := by
    cases h : getClassList 154
    · simp [h] at hm
    · simp
  have hle : (getClassList 154).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 154) hpos hle specs_154 gt_154 class_154_ok

private def specs_105 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_105 : GTree := .leaf

private theorem class_105_ok :
    checkClassRefuted (getClassList 105) specs_105 gt_105 = true := by
  decide +kernel

theorem class_105_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 105)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 105 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 105).length := by
    cases h : getClassList 105
    · simp [h] at hm
    · simp
  have hle : (getClassList 105).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 105) hpos hle specs_105 gt_105 class_105_ok

end Erdos811.C7m10
