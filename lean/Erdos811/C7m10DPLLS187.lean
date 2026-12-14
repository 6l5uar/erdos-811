import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_803_3_1_ok :
    checkCutSlice (getClassList 803) apAnc_803 3 ((specs_803.drop 3).take 1) = true := by
  decide +kernel

private def specs_719 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_719 : GTree := (.bc 0 [23, 24, 25, 26, 27, 28, 29, 30, 31, 15, 16, 17, 18, 19, 20, 21, 22] (.cons (.pus 10 (.pus 14 (.pus 18 (.pus 20 (.pus 22 (.pus 27 (.pus 28 (.pus 30 (.pus 31 .leaf))))))))) (.cons (.pus 6 (.pus 13 (.pus 14 (.pus 17 (.pus 18 (.pus 20 (.pus 22 (.pus 28 (.pus 29 .leaf))))))))) (.cons (.pus 5 (.pus 6 (.pus 8 (.pus 10 (.pus 11 (.pus 12 (.pus 13 .leaf))))))) (.cons (.pus 4 (.pus 6 (.pus 7 (.pus 9 (.pus 10 (.pus 11 .leaf)))))) (.cons (.pus 5 (.pus 6 (.pus 7 (.pus 8 (.pus 11 (.pus 12 .leaf)))))) (.cons (.pus 3 (.pus 5 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_719_ok :
    checkClassRefuted (getClassList 719) specs_719 gt_719 = true := by
  decide +kernel

theorem class_719_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 719)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 719 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 719).length := by
    cases h : getClassList 719
    · simp [h] at hm
    · simp
  have hle : (getClassList 719).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 719) hpos hle specs_719 gt_719 class_719_ok

private def specs_626 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_626 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 27, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_626_ok :
    checkClassRefuted (getClassList 626) specs_626 gt_626 = true := by
  decide +kernel

theorem class_626_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 626)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 626 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 626).length := by
    cases h : getClassList 626
    · simp [h] at hm
    · simp
  have hle : (getClassList 626).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 626) hpos hle specs_626 gt_626 class_626_ok

private def specs_510 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_510 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 25, 5, 6, 7, 8, 9, 16, 17] (.cons (.pus 3 (.pus 4 (.pus 6 .leaf))) (.cons .leaf (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_510_ok :
    checkClassRefuted (getClassList 510) specs_510 gt_510 = true := by
  decide +kernel

theorem class_510_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 510)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 510 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 510).length := by
    cases h : getClassList 510
    · simp [h] at hm
    · simp
  have hle : (getClassList 510).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 510) hpos hle specs_510 gt_510 class_510_ok

private def specs_289 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_289 : GTree := (.pus 16 (.pus 17 .leaf))

private theorem class_289_ok :
    checkClassRefuted (getClassList 289) specs_289 gt_289 = true := by
  decide +kernel

theorem class_289_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 289)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 289 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 289).length := by
    cases h : getClassList 289
    · simp [h] at hm
    · simp
  have hle : (getClassList 289).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 289) hpos hle specs_289 gt_289 class_289_ok

private def specs_16 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_16 : GTree := .leaf

private theorem class_16_ok :
    checkClassRefuted (getClassList 16) specs_16 gt_16 = true := by
  decide +kernel

theorem class_16_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 16)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 16 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 16).length := by
    cases h : getClassList 16
    · simp [h] at hm
    · simp
  have hle : (getClassList 16).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 16) hpos hle specs_16 gt_16 class_16_ok

end Erdos811.C7m10
