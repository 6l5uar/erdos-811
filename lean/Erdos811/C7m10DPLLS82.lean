import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_805_2_4_ok :
    checkCutSlice (getClassList 805) apAnc_805 2 ((specs_805.drop 2).take 4) = true := by
  decide +kernel

private def specs_514 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_514 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 25, 5, 6, 7, 14, 15, 16, 17] (.cons (.pus 3 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_514_ok :
    checkClassRefuted (getClassList 514) specs_514 gt_514 = true := by
  decide +kernel

theorem class_514_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 514)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 514 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 514).length := by
    cases h : getClassList 514
    · simp [h] at hm
    · simp
  have hle : (getClassList 514).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 514) hpos hle specs_514 gt_514 class_514_ok

private def specs_236 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_236 : GTree := (.bc 1 [15, 16, 17, 18, 19, 20, 21, 2, 3, 4, 9, 10, 11, 12, 13, 14] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_236_ok :
    checkClassRefuted (getClassList 236) specs_236 gt_236 = true := by
  decide +kernel

theorem class_236_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 236)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 236 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 236).length := by
    cases h : getClassList 236
    · simp [h] at hm
    · simp
  have hle : (getClassList 236).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 236) hpos hle specs_236 gt_236 class_236_ok

private def specs_106 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_106 : GTree := .leaf

private theorem class_106_ok :
    checkClassRefuted (getClassList 106) specs_106 gt_106 = true := by
  decide +kernel

theorem class_106_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 106)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 106 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 106).length := by
    cases h : getClassList 106
    · simp [h] at hm
    · simp
  have hle : (getClassList 106).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 106) hpos hle specs_106 gt_106 class_106_ok

end Erdos811.C7m10
