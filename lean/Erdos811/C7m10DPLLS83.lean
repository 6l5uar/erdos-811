import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_801_3_2_ok :
    checkCutSlice (getClassList 801) apAnc_801 3 ((specs_801.drop 3).take 2) = true := by
  decide +kernel

private def specs_528 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_528 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_528_ok :
    checkClassRefuted (getClassList 528) specs_528 gt_528 = true := by
  decide +kernel

theorem class_528_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 528)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 528 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 528).length := by
    cases h : getClassList 528
    · simp [h] at hm
    · simp
  have hle : (getClassList 528).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 528) hpos hle specs_528 gt_528 class_528_ok

private def specs_374 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_374 : GTree := (.pus 17 (.bc 1 [18, 19, 20, 21, 22, 23, 5, 6, 7, 13, 14, 15, 16] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_374_ok :
    checkClassRefuted (getClassList 374) specs_374 gt_374 = true := by
  decide +kernel

theorem class_374_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 374)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 374 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 374).length := by
    cases h : getClassList 374
    · simp [h] at hm
    · simp
  have hle : (getClassList 374).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 374) hpos hle specs_374 gt_374 class_374_ok

private def specs_52 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_52 : GTree := .leaf

private theorem class_52_ok :
    checkClassRefuted (getClassList 52) specs_52 gt_52 = true := by
  decide +kernel

theorem class_52_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 52)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 52 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 52).length := by
    cases h : getClassList 52
    · simp [h] at hm
    · simp
  have hle : (getClassList 52).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 52) hpos hle specs_52 gt_52 class_52_ok

end Erdos811.C7m10
