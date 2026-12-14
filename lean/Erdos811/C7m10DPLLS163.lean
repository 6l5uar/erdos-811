import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_802_0_1_ok :
    checkCutSlice (getClassList 802) apAnc_802 0 ((specs_802.drop 0).take 1) = true := by
  decide +kernel

private def specs_678 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_678 : GTree := (.bc 2 [21, 22, 23, 24, 25, 26, 27, 28, 29, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 3, 4] (.cons (.pus 13 (.pus 15 (.pus 16 (.pus 19 (.pus 20 (.pus 26 (.pus 28 .leaf))))))) (.cons (.pus 14 (.pus 16 (.pus 20 (.pus 24 (.pus 27 (.pus 28 (.pus 29 (.pus 1 .leaf)))))))) (.cons (.pus 4 (.pus 14 (.pus 15 (.pus 16 (.pus 17 (.pus 19 .leaf)))))) (.cons (.pus 1 (.pus 4 (.pus 6 (.pus 9 (.pus 12 .leaf))))) (.cons (.pus 7 (.pus 10 (.pus 11 (.pus 12 .leaf)))) (.cons (.pus 5 (.pus 7 (.pus 8 (.pus 10 .leaf)))) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_678_ok :
    checkClassRefuted (getClassList 678) specs_678 gt_678 = true := by
  decide +kernel

theorem class_678_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 678)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 678 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 678).length := by
    cases h : getClassList 678
    · simp [h] at hm
    · simp
  have hle : (getClassList 678).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 678) hpos hle specs_678 gt_678 class_678_ok

private def specs_566 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_566 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 (.pus 7 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 7 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_566_ok :
    checkClassRefuted (getClassList 566) specs_566 gt_566 = true := by
  decide +kernel

theorem class_566_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 566)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 566 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 566).length := by
    cases h : getClassList 566
    · simp [h] at hm
    · simp
  have hle : (getClassList 566).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 566) hpos hle specs_566 gt_566 class_566_ok

private def specs_442 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_442 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_442_ok :
    checkClassRefuted (getClassList 442) specs_442 gt_442 = true := by
  decide +kernel

theorem class_442_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 442)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 442 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 442).length := by
    cases h : getClassList 442
    · simp [h] at hm
    · simp
  have hle : (getClassList 442).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 442) hpos hle specs_442 gt_442 class_442_ok

private def specs_151 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_151 : GTree := (.pus 5 .leaf)

private theorem class_151_ok :
    checkClassRefuted (getClassList 151) specs_151 gt_151 = true := by
  decide +kernel

theorem class_151_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 151)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 151 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 151).length := by
    cases h : getClassList 151
    · simp [h] at hm
    · simp
  have hle : (getClassList 151).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 151) hpos hle specs_151 gt_151 class_151_ok

private def specs_95 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_95 : GTree := .leaf

private theorem class_95_ok :
    checkClassRefuted (getClassList 95) specs_95 gt_95 = true := by
  decide +kernel

theorem class_95_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 95)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 95 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 95).length := by
    cases h : getClassList 95
    · simp [h] at hm
    · simp
  have hle : (getClassList 95).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 95) hpos hle specs_95 gt_95 class_95_ok

end Erdos811.C7m10
