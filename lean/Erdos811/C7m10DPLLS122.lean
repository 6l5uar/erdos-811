import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_810_5_1_ok :
    checkCutSlice (getClassList 810) apAnc_810 5 ((specs_810.drop 5).take 1) = true := by
  decide +kernel

private def specs_683 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_683 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 3 (.pus 4 (.pus 9 (.pus 10 (.pus 11 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 10 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 8 .leaf)))) (.cons .leaf (.cons (.pus 3 .leaf) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_683_ok :
    checkClassRefuted (getClassList 683) specs_683 gt_683 = true := by
  decide +kernel

theorem class_683_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 683)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 683 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 683).length := by
    cases h : getClassList 683
    · simp [h] at hm
    · simp
  have hle : (getClassList 683).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 683) hpos hle specs_683 gt_683 class_683_ok

private def specs_485 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_485 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 1 (.pus 2 (.pus 4 .leaf))) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_485_ok :
    checkClassRefuted (getClassList 485) specs_485 gt_485 = true := by
  decide +kernel

theorem class_485_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 485)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 485 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 485).length := by
    cases h : getClassList 485
    · simp [h] at hm
    · simp
  have hle : (getClassList 485).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 485) hpos hle specs_485 gt_485 class_485_ok

private def specs_385 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_385 : GTree := (.pus 19 (.bc 0 [16, 17, 18, 20, 21, 22, 23, 11, 12, 13, 14, 15] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))

private theorem class_385_ok :
    checkClassRefuted (getClassList 385) specs_385 gt_385 = true := by
  decide +kernel

theorem class_385_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 385)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 385 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 385).length := by
    cases h : getClassList 385
    · simp [h] at hm
    · simp
  have hle : (getClassList 385).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 385) hpos hle specs_385 gt_385 class_385_ok

end Erdos811.C7m10
