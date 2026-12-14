import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_802_2_2_ok :
    checkCutSlice (getClassList 802) apAnc_802 2 ((specs_802.drop 2).take 2) = true := by
  decide +kernel

private def specs_499 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_499 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 25, 6, 7, 8, 13, 14, 15, 16, 17] (.cons (.pus 3 (.pus 5 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 1 .leaf) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_499_ok :
    checkClassRefuted (getClassList 499) specs_499 gt_499 = true := by
  decide +kernel

theorem class_499_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 499)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 499 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 499).length := by
    cases h : getClassList 499
    · simp [h] at hm
    · simp
  have hle : (getClassList 499).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 499) hpos hle specs_499 gt_499 class_499_ok

private def specs_378 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_378 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 13, 14, 15, 16] (.cons (.pus 3 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))

private theorem class_378_ok :
    checkClassRefuted (getClassList 378) specs_378 gt_378 = true := by
  decide +kernel

theorem class_378_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 378)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 378 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 378).length := by
    cases h : getClassList 378
    · simp [h] at hm
    · simp
  have hle : (getClassList 378).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 378) hpos hle specs_378 gt_378 class_378_ok

private def specs_39 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_39 : GTree := .leaf

private theorem class_39_ok :
    checkClassRefuted (getClassList 39) specs_39 gt_39 = true := by
  decide +kernel

theorem class_39_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 39)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 39 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 39).length := by
    cases h : getClassList 39
    · simp [h] at hm
    · simp
  have hle : (getClassList 39).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 39) hpos hle specs_39 gt_39 class_39_ok

end Erdos811.C7m10
