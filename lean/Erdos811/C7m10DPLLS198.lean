import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_808_21_2_ok :
    checkCutSlice (getClassList 808) apAnc_808 21 ((specs_808.drop 21).take 2) = true := by
  decide +kernel

private def specs_717 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_717 : GTree := (.bc 0 [23, 24, 25, 26, 27, 28, 29, 30, 31, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] (.cons (.sp 24 (.pus 1 (.pus 2 (.pua 8 23 (.pus 9 (.pua 10 23 (.pua 11 24 .leaf)))))) (.pus 9 (.pus 10 (.pus 11 (.pus 12 (.pus 13 (.pus 14 .leaf))))))) (.cons (.pus 4 (.pus 6 (.pus 8 (.pus 9 (.pus 10 (.pus 12 (.pus 13 (.pus 14 .leaf)))))))) (.cons (.pus 4 (.pus 6 (.pus 8 (.pus 11 (.pus 12 (.pus 13 (.pus 14 .leaf))))))) (.cons (.pus 3 (.pus 5 (.pus 7 (.pus 9 (.pus 10 (.pus 11 .leaf)))))) (.cons (.pus 3 (.pus 5 (.pus 7 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 4 (.pus 5 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 2 (.pus 3 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_717_ok :
    checkClassRefuted (getClassList 717) specs_717 gt_717 = true := by
  decide +kernel

theorem class_717_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 717)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 717 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 717).length := by
    cases h : getClassList 717
    · simp [h] at hm
    · simp
  have hle : (getClassList 717).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 717) hpos hle specs_717 gt_717 class_717_ok

private def specs_645 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_645 : GTree := (.bc 1 [21, 22, 23, 24, 25, 26, 27, 28, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20] (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 8 (.pus 11 (.pus 12 .leaf)))))) (.cons (.pus 6 (.pus 8 (.pus 10 .leaf))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_645_ok :
    checkClassRefuted (getClassList 645) specs_645 gt_645 = true := by
  decide +kernel

theorem class_645_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 645)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 645 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 645).length := by
    cases h : getClassList 645
    · simp [h] at hm
    · simp
  have hle : (getClassList 645).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 645) hpos hle specs_645 gt_645 class_645_ok

private def specs_456 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_456 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 4 (.pus 5 (.pus 8 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_456_ok :
    checkClassRefuted (getClassList 456) specs_456 gt_456 = true := by
  decide +kernel

theorem class_456_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 456)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 456 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 456).length := by
    cases h : getClassList 456
    · simp [h] at hm
    · simp
  have hle : (getClassList 456).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 456) hpos hle specs_456 gt_456 class_456_ok

private def specs_317 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_317 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 9, 10, 11, 12, 13, 14] (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_317_ok :
    checkClassRefuted (getClassList 317) specs_317 gt_317 = true := by
  decide +kernel

theorem class_317_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 317)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 317 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 317).length := by
    cases h : getClassList 317
    · simp [h] at hm
    · simp
  have hle : (getClassList 317).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 317) hpos hle specs_317 gt_317 class_317_ok

private def specs_40 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_40 : GTree := .leaf

private theorem class_40_ok :
    checkClassRefuted (getClassList 40) specs_40 gt_40 = true := by
  decide +kernel

theorem class_40_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 40)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 40 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 40).length := by
    cases h : getClassList 40
    · simp [h] at hm
    · simp
  have hle : (getClassList 40).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 40) hpos hle specs_40 gt_40 class_40_ok

end Erdos811.C7m10
