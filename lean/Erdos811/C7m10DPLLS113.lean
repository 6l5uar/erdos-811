import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_809_17_3_ok :
    checkCutSlice (getClassList 809) apAnc_809 17 ((specs_809.drop 17).take 3) = true := by
  decide +kernel

private def specs_591 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_591 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 26, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 6 (.pus 7 (.pus 10 (.pus 13 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 5 (.pus 6 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 5 .leaf)))) (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_591_ok :
    checkClassRefuted (getClassList 591) specs_591 gt_591 = true := by
  decide +kernel

theorem class_591_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 591)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 591 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 591).length := by
    cases h : getClassList 591
    · simp [h] at hm
    · simp
  have hle : (getClassList 591).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 591) hpos hle specs_591 gt_591 class_591_ok

private def specs_525 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_525 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 7 .leaf) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_525_ok :
    checkClassRefuted (getClassList 525) specs_525 gt_525 = true := by
  decide +kernel

theorem class_525_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 525)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 525 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 525).length := by
    cases h : getClassList 525
    · simp [h] at hm
    · simp
  have hle : (getClassList 525).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 525) hpos hle specs_525 gt_525 class_525_ok

private def specs_282 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_282 : GTree := (.pus 6 (.pus 8 .leaf))

private theorem class_282_ok :
    checkClassRefuted (getClassList 282) specs_282 gt_282 = true := by
  decide +kernel

theorem class_282_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 282)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 282 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 282).length := by
    cases h : getClassList 282
    · simp [h] at hm
    · simp
  have hle : (getClassList 282).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 282) hpos hle specs_282 gt_282 class_282_ok

private def specs_11 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_11 : GTree := .leaf

private theorem class_11_ok :
    checkClassRefuted (getClassList 11) specs_11 gt_11 = true := by
  decide +kernel

theorem class_11_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 11)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 11 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 11).length := by
    cases h : getClassList 11
    · simp [h] at hm
    · simp
  have hle : (getClassList 11).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 11) hpos hle specs_11 gt_11 class_11_ok

end Erdos811.C7m10
