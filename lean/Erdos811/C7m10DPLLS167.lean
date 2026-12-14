import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_803_2_1_ok :
    checkCutSlice (getClassList 803) apAnc_803 2 ((specs_803.drop 2).take 1) = true := by
  decide +kernel

private def specs_699 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_699 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 13 (.pus 14 (.pus 15 (.pus 19 (.pus 20 (.pus 22 (.pus 23 .leaf))))))) (.cons (.pus 1 (.pus 2 (.pus 11 (.pus 12 (.pus 14 (.pus 15 (.pus 17 (.pus 18 .leaf)))))))) (.cons (.pus 2 (.pus 12 (.pus 13 (.pus 15 (.pus 16 (.pus 18 .leaf)))))) (.cons (.pus 2 (.pus 6 (.pus 10 (.pus 12 (.pus 13 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 3 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))))

private theorem class_699_ok :
    checkClassRefuted (getClassList 699) specs_699 gt_699 = true := by
  decide +kernel

theorem class_699_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 699)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 699 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 699).length := by
    cases h : getClassList 699
    · simp [h] at hm
    · simp
  have hle : (getClassList 699).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 699) hpos hle specs_699 gt_699 class_699_ok

private def specs_618 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_618 : GTree := (.bc 1 [20, 21, 22, 23, 24, 25, 26, 27, 5, 6, 7, 8, 9, 16, 17, 18, 19] (.cons (.pus 8 (.pus 9 (.pus 12 .leaf))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_618_ok :
    checkClassRefuted (getClassList 618) specs_618 gt_618 = true := by
  decide +kernel

theorem class_618_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 618)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 618 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 618).length := by
    cases h : getClassList 618
    · simp [h] at hm
    · simp
  have hle : (getClassList 618).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 618) hpos hle specs_618 gt_618 class_618_ok

private def specs_443 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_443 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 24, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_443_ok :
    checkClassRefuted (getClassList 443) specs_443 gt_443 = true := by
  decide +kernel

theorem class_443_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 443)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 443 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 443).length := by
    cases h : getClassList 443
    · simp [h] at hm
    · simp
  have hle : (getClassList 443).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 443) hpos hle specs_443 gt_443 class_443_ok

private def specs_323 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_323 : GTree := (.pus 17 (.pus 18 .leaf))

private theorem class_323_ok :
    checkClassRefuted (getClassList 323) specs_323 gt_323 = true := by
  decide +kernel

theorem class_323_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 323)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 323 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 323).length := by
    cases h : getClassList 323
    · simp [h] at hm
    · simp
  have hle : (getClassList 323).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 323) hpos hle specs_323 gt_323 class_323_ok

private def specs_88 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_88 : GTree := .leaf

private theorem class_88_ok :
    checkClassRefuted (getClassList 88) specs_88 gt_88 = true := by
  decide +kernel

theorem class_88_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 88)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 88 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 88).length := by
    cases h : getClassList 88
    · simp [h] at hm
    · simp
  have hle : (getClassList 88).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 88) hpos hle specs_88 gt_88 class_88_ok

end Erdos811.C7m10
