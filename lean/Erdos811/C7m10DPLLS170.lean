import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_809_11_1_ok :
    checkCutSlice (getClassList 809) apAnc_809 11 ((specs_809.drop 11).take 1) = true := by
  decide +kernel

private def specs_709 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_709 : GTree := (.bc 1 [22, 23, 24, 25, 26, 27, 28, 29, 30, 5, 6, 7, 8, 9, 16, 17, 18, 19, 20, 21] (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 8 (.pus 9 (.pus 12 (.pus 13 (.pus 14 .leaf)))))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 8 (.pus 9 (.pus 11 (.pus 13 .leaf))))))) (.cons (.pus 4 (.pus 8 (.pus 9 (.pus 11 (.pus 13 (.pus 14 (.pus 15 .leaf))))))) (.cons (.pus 5 (.pus 7 (.pus 9 .leaf))) (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_709_ok :
    checkClassRefuted (getClassList 709) specs_709 gt_709 = true := by
  decide +kernel

theorem class_709_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 709)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 709 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 709).length := by
    cases h : getClassList 709
    · simp [h] at hm
    · simp
  have hle : (getClassList 709).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 709) hpos hle specs_709 gt_709 class_709_ok

private def specs_628 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_628 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 2 (.pus 7 (.pus 9 .leaf))) (.cons (.pus 1 (.pus 4 (.pus 5 (.pus 6 (.pus 8 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 5 .leaf)))) (.cons .leaf (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_628_ok :
    checkClassRefuted (getClassList 628) specs_628 gt_628 = true := by
  decide +kernel

theorem class_628_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 628)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 628 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 628).length := by
    cases h : getClassList 628
    · simp [h] at hm
    · simp
  have hle : (getClassList 628).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 628) hpos hle specs_628 gt_628 class_628_ok

private def specs_461 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_461 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 5, 6, 7, 8, 14, 15, 16, 17] (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_461_ok :
    checkClassRefuted (getClassList 461) specs_461 gt_461 = true := by
  decide +kernel

theorem class_461_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 461)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 461 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 461).length := by
    cases h : getClassList 461
    · simp [h] at hm
    · simp
  have hle : (getClassList 461).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 461) hpos hle specs_461 gt_461 class_461_ok

private def specs_340 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_340 : GTree := (.pus 22 (.pus 7 .leaf))

private theorem class_340_ok :
    checkClassRefuted (getClassList 340) specs_340 gt_340 = true := by
  decide +kernel

theorem class_340_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 340)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 340 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 340).length := by
    cases h : getClassList 340
    · simp [h] at hm
    · simp
  have hle : (getClassList 340).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 340) hpos hle specs_340 gt_340 class_340_ok

private def specs_98 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_98 : GTree := .leaf

private theorem class_98_ok :
    checkClassRefuted (getClassList 98) specs_98 gt_98 = true := by
  decide +kernel

theorem class_98_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 98)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 98 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 98).length := by
    cases h : getClassList 98
    · simp [h] at hm
    · simp
  have hle : (getClassList 98).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 98) hpos hle specs_98 gt_98 class_98_ok

end Erdos811.C7m10
