import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_798_1_1_ok :
    checkCutSlice (getClassList 798) apAnc_798 1 ((specs_798.drop 1).take 1) = true := by
  decide +kernel

private def specs_676 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_676 : GTree := (.bc 2 [21, 22, 23, 24, 25, 26, 27, 28, 29, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 3, 4] (.cons (.pus 13 (.pus 14 (.pus 15 (.pus 16 (.pus 19 (.pus 20 (.pus 23 .leaf))))))) (.cons (.pus 7 (.pus 10 (.pus 13 (.pus 14 (.pus 15 (.pus 16 (.pus 18 .leaf))))))) (.cons (.pus 4 (.pus 7 (.pus 9 (.pus 10 (.pus 12 (.pus 13 .leaf)))))) (.cons (.pus 7 (.pus 10 (.pus 11 (.pus 13 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_676_ok :
    checkClassRefuted (getClassList 676) specs_676 gt_676 = true := by
  decide +kernel

theorem class_676_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 676)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 676 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 676).length := by
    cases h : getClassList 676
    · simp [h] at hm
    · simp
  have hle : (getClassList 676).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 676) hpos hle specs_676 gt_676 class_676_ok

private def specs_588 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_588 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 5 (.pus 6 (.pus 8 .leaf)))) (.cons (.pus 5 (.pus 7 .leaf)) (.cons (.pus 2 (.pus 6 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_588_ok :
    checkClassRefuted (getClassList 588) specs_588 gt_588 = true := by
  decide +kernel

theorem class_588_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 588)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 588 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 588).length := by
    cases h : getClassList 588
    · simp [h] at hm
    · simp
  have hle : (getClassList 588).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 588) hpos hle specs_588 gt_588 class_588_ok

private def specs_408 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_408 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 23, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 5 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_408_ok :
    checkClassRefuted (getClassList 408) specs_408 gt_408 = true := by
  decide +kernel

theorem class_408_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 408)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 408 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 408).length := by
    cases h : getClassList 408
    · simp [h] at hm
    · simp
  have hle : (getClassList 408).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 408) hpos hle specs_408 gt_408 class_408_ok

private def specs_140 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_140 : GTree := (.pus 3 .leaf)

private theorem class_140_ok :
    checkClassRefuted (getClassList 140) specs_140 gt_140 = true := by
  decide +kernel

theorem class_140_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 140)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 140 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 140).length := by
    cases h : getClassList 140
    · simp [h] at hm
    · simp
  have hle : (getClassList 140).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 140) hpos hle specs_140 gt_140 class_140_ok

private def specs_71 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_71 : GTree := .leaf

private theorem class_71_ok :
    checkClassRefuted (getClassList 71) specs_71 gt_71 = true := by
  decide +kernel

theorem class_71_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 71)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 71 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 71).length := by
    cases h : getClassList 71
    · simp [h] at hm
    · simp
  have hle : (getClassList 71).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 71) hpos hle specs_71 gt_71 class_71_ok

end Erdos811.C7m10
