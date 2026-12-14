import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_30_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 30 ((specs_811.drop 30).take 1) = true := by
  decide +kernel

private def specs_724 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_724 : GTree := (.bc 0 [23, 24, 25, 26, 27, 28, 29, 30, 31, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] (.cons (.pus 2 (.pus 11 (.pus 12 (.pus 15 (.pus 18 (.pus 19 (.pus 22 .leaf))))))) (.cons (.pus 7 (.pus 9 (.pus 10 (.pus 11 (.pus 12 .leaf))))) (.cons (.pus 2 (.pus 7 (.pus 8 (.pus 11 (.pus 12 .leaf))))) (.cons (.pus 4 (.pus 6 (.pus 9 (.pus 10 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 8 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 3 (.pus 5 (.pus 6 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_724_ok :
    checkClassRefuted (getClassList 724) specs_724 gt_724 = true := by
  decide +kernel

theorem class_724_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 724)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 724 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 724).length := by
    cases h : getClassList 724
    · simp [h] at hm
    · simp
  have hle : (getClassList 724).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 724) hpos hle specs_724 gt_724 class_724_ok

private def specs_497 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_497 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 25, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 5 (.pus 6 (.pus 8 (.pus 9 (.pus 10 .leaf))))) (.cons (.pus 4 (.pus 5 (.pus 6 (.pus 8 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 4 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_497_ok :
    checkClassRefuted (getClassList 497) specs_497 gt_497 = true := by
  decide +kernel

theorem class_497_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 497)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 497 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 497).length := by
    cases h : getClassList 497
    · simp [h] at hm
    · simp
  have hle : (getClassList 497).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 497) hpos hle specs_497 gt_497 class_497_ok

private def specs_469 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_469 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 3 (.pus 5 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_469_ok :
    checkClassRefuted (getClassList 469) specs_469 gt_469 = true := by
  decide +kernel

theorem class_469_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 469)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 469 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 469).length := by
    cases h : getClassList 469
    · simp [h] at hm
    · simp
  have hle : (getClassList 469).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 469) hpos hle specs_469 gt_469 class_469_ok

private def specs_310 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_310 : GTree := (.pus 17 (.pus 18 .leaf))

private theorem class_310_ok :
    checkClassRefuted (getClassList 310) specs_310 gt_310 = true := by
  decide +kernel

theorem class_310_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 310)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 310 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 310).length := by
    cases h : getClassList 310
    · simp [h] at hm
    · simp
  have hle : (getClassList 310).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 310) hpos hle specs_310 gt_310 class_310_ok

private def specs_67 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_67 : GTree := .leaf

private theorem class_67_ok :
    checkClassRefuted (getClassList 67) specs_67 gt_67 = true := by
  decide +kernel

theorem class_67_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 67)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 67 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 67).length := by
    cases h : getClassList 67
    · simp [h] at hm
    · simp
  have hle : (getClassList 67).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 67) hpos hle specs_67 gt_67 class_67_ok

end Erdos811.C7m10
