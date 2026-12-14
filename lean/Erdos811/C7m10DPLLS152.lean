import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_803_1_1_ok :
    checkCutSlice (getClassList 803) apAnc_803 1 ((specs_803.drop 1).take 1) = true := by
  decide +kernel

private def specs_700 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_700 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 4 (.pus 8 (.pus 9 (.pus 10 (.pus 12 (.pus 13 (.pus 14 (.pus 15 .leaf)))))))) (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 9 (.pus 10 (.pus 11 (.pus 12 .leaf))))))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 6 (.pus 8 (.pus 9 .leaf)))))) (.cons (.pus 1 (.pus 2 (.pus 3 (.pus 5 (.pus 6 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_700_ok :
    checkClassRefuted (getClassList 700) specs_700 gt_700 = true := by
  decide +kernel

theorem class_700_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 700)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 700 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 700).length := by
    cases h : getClassList 700
    · simp [h] at hm
    · simp
  have hle : (getClassList 700).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 700) hpos hle specs_700 gt_700 class_700_ok

private def specs_549 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_549 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 8 .leaf)))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_549_ok :
    checkClassRefuted (getClassList 549) specs_549 gt_549 = true := by
  decide +kernel

theorem class_549_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 549)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 549 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 549).length := by
    cases h : getClassList 549
    · simp [h] at hm
    · simp
  have hle : (getClassList 549).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 549) hpos hle specs_549 gt_549 class_549_ok

private def specs_474 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_474 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 13, 14, 15, 16, 17] (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 3 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))

private theorem class_474_ok :
    checkClassRefuted (getClassList 474) specs_474 gt_474 = true := by
  decide +kernel

theorem class_474_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 474)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 474 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 474).length := by
    cases h : getClassList 474
    · simp [h] at hm
    · simp
  have hle : (getClassList 474).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 474) hpos hle specs_474 gt_474 class_474_ok

private def specs_200 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_200 : GTree := (.pus 15 .leaf)

private theorem class_200_ok :
    checkClassRefuted (getClassList 200) specs_200 gt_200 = true := by
  decide +kernel

theorem class_200_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 200)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 200 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 200).length := by
    cases h : getClassList 200
    · simp [h] at hm
    · simp
  have hle : (getClassList 200).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 200) hpos hle specs_200 gt_200 class_200_ok

end Erdos811.C7m10
