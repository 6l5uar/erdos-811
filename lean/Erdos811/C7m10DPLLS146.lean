import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_798_0_1_ok :
    checkCutSlice (getClassList 798) apAnc_798 0 ((specs_798.drop 0).take 1) = true := by
  decide +kernel

private def specs_659 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_659 : GTree := (.bc 2 [20, 21, 22, 23, 24, 25, 26, 27, 28, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 1] (.cons (.pus 3 (.pus 7 (.pus 10 (.pus 11 (.pus 14 (.pus 15 .leaf)))))) (.cons (.pus 9 (.pus 11 (.pus 13 (.pus 14 (.pus 16 .leaf))))) (.cons (.pus 2 (.pus 3 (.pus 6 (.pus 7 (.pus 10 .leaf))))) (.cons (.pus 2 (.pus 3 (.pus 7 (.pus 9 .leaf)))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_659_ok :
    checkClassRefuted (getClassList 659) specs_659 gt_659 = true := by
  decide +kernel

theorem class_659_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 659)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 659 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 659).length := by
    cases h : getClassList 659
    · simp [h] at hm
    · simp
  have hle : (getClassList 659).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 659) hpos hle specs_659 gt_659 class_659_ok

private def specs_522 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_522 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 25, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 2 (.pus 5 (.pus 8 (.pus 11 .leaf)))) (.cons (.pus 4 (.pus 7 .leaf)) (.cons (.pus 2 (.pus 4 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_522_ok :
    checkClassRefuted (getClassList 522) specs_522 gt_522 = true := by
  decide +kernel

theorem class_522_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 522)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 522 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 522).length := by
    cases h : getClassList 522
    · simp [h] at hm
    · simp
  have hle : (getClassList 522).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 522) hpos hle specs_522 gt_522 class_522_ok

private def specs_419 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_419 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 8, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 1 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_419_ok :
    checkClassRefuted (getClassList 419) specs_419 gt_419 = true := by
  decide +kernel

theorem class_419_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 419)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 419 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 419).length := by
    cases h : getClassList 419
    · simp [h] at hm
    · simp
  have hle : (getClassList 419).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 419) hpos hle specs_419 gt_419 class_419_ok

private def specs_168 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_168 : GTree := (.pus 5 .leaf)

private theorem class_168_ok :
    checkClassRefuted (getClassList 168) specs_168 gt_168 = true := by
  decide +kernel

theorem class_168_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 168)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 168 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 168).length := by
    cases h : getClassList 168
    · simp [h] at hm
    · simp
  have hle : (getClassList 168).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 168) hpos hle specs_168 gt_168 class_168_ok

private def specs_120 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_120 : GTree := .leaf

private theorem class_120_ok :
    checkClassRefuted (getClassList 120) specs_120 gt_120 = true := by
  decide +kernel

theorem class_120_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 120)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 120 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 120).length := by
    cases h : getClassList 120
    · simp [h] at hm
    · simp
  have hle : (getClassList 120).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 120) hpos hle specs_120 gt_120 class_120_ok

end Erdos811.C7m10
