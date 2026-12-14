import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_797_3_2_ok :
    checkCutSlice (getClassList 797) apAnc_797 3 ((specs_797.drop 3).take 2) = true := by
  decide +kernel

private def specs_649 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_649 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 2 (.pus 7 (.pus 8 (.pus 9 (.pus 14 .leaf))))) (.cons (.pus 6 (.pus 8 (.pus 9 .leaf))) (.cons (.pus 2 (.pus 6 (.pus 7 .leaf))) (.cons (.pus 5 .leaf) (.cons (.pus 2 .leaf) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_649_ok :
    checkClassRefuted (getClassList 649) specs_649 gt_649 = true := by
  decide +kernel

theorem class_649_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 649)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 649 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 649).length := by
    cases h : getClassList 649
    · simp [h] at hm
    · simp
  have hle : (getClassList 649).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 649) hpos hle specs_649 gt_649 class_649_ok

private def specs_399 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_399 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 7, 8, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 2 (.pus 5 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_399_ok :
    checkClassRefuted (getClassList 399) specs_399 gt_399 = true := by
  decide +kernel

theorem class_399_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 399)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 399 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 399).length := by
    cases h : getClassList 399
    · simp [h] at hm
    · simp
  have hle : (getClassList 399).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 399) hpos hle specs_399 gt_399 class_399_ok

private def specs_484 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_484 : GTree := (.pus 22 (.pus 8 (.pus 10 (.pus 11 .leaf))))

private theorem class_484_ok :
    checkClassRefuted (getClassList 484) specs_484 gt_484 = true := by
  decide +kernel

theorem class_484_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 484)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 484 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 484).length := by
    cases h : getClassList 484
    · simp [h] at hm
    · simp
  have hle : (getClassList 484).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 484) hpos hle specs_484 gt_484 class_484_ok

private def specs_34 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_34 : GTree := .leaf

private theorem class_34_ok :
    checkClassRefuted (getClassList 34) specs_34 gt_34 = true := by
  decide +kernel

theorem class_34_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 34)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 34 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 34).length := by
    cases h : getClassList 34
    · simp [h] at hm
    · simp
  have hle : (getClassList 34).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 34) hpos hle specs_34 gt_34 class_34_ok

end Erdos811.C7m10
