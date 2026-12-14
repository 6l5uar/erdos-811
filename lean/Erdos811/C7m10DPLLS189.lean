import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_31_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 31 ((specs_811.drop 31).take 1) = true := by
  decide +kernel

private def specs_718 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_718 : GTree := (.bc 0 [23, 24, 25, 26, 27, 28, 29, 30, 31, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] (.cons (.pus 4 (.pus 6 (.pus 9 (.pus 12 (.pus 15 (.pus 16 (.pus 17 (.pus 18 (.pus 20 .leaf))))))))) (.cons (.pus 5 (.pus 6 (.pus 12 (.pus 14 (.pus 16 (.pus 17 (.pus 18 (.pus 20 .leaf)))))))) (.cons (.pus 6 (.pus 11 (.pus 12 (.pus 14 (.pus 16 (.pus 17 (.pus 18 (.pus 20 .leaf)))))))) (.cons (.pus 7 (.pus 9 (.pus 10 (.pus 11 .leaf)))) (.cons (.pus 3 (.pus 5 (.pus 6 (.pus 8 (.pus 10 (.pus 11 .leaf)))))) (.cons (.pus 3 (.pus 5 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_718_ok :
    checkClassRefuted (getClassList 718) specs_718 gt_718 = true := by
  decide +kernel

theorem class_718_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 718)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 718 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 718).length := by
    cases h : getClassList 718
    · simp [h] at hm
    · simp
  have hle : (getClassList 718).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 718) hpos hle specs_718 gt_718 class_718_ok

private def specs_616 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_616 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_616_ok :
    checkClassRefuted (getClassList 616) specs_616 gt_616 = true := by
  decide +kernel

theorem class_616_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 616)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 616 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 616).length := by
    cases h : getClassList 616
    · simp [h] at hm
    · simp
  have hle : (getClassList 616).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 616) hpos hle specs_616 gt_616 class_616_ok

private def specs_508 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_508 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 25, 5, 6, 7, 8, 14, 15, 16, 17] (.cons (.pus 7 .leaf) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_508_ok :
    checkClassRefuted (getClassList 508) specs_508 gt_508 = true := by
  decide +kernel

theorem class_508_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 508)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 508 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 508).length := by
    cases h : getClassList 508
    · simp [h] at hm
    · simp
  have hle : (getClassList 508).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 508) hpos hle specs_508 gt_508 class_508_ok

private def specs_358 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_358 : GTree := (.pus 8 (.pus 9 (.pus 10 .leaf)))

private theorem class_358_ok :
    checkClassRefuted (getClassList 358) specs_358 gt_358 = true := by
  decide +kernel

theorem class_358_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 358)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 358 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 358).length := by
    cases h : getClassList 358
    · simp [h] at hm
    · simp
  have hle : (getClassList 358).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 358) hpos hle specs_358 gt_358 class_358_ok

private def specs_12 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_12 : GTree := .leaf

private theorem class_12_ok :
    checkClassRefuted (getClassList 12) specs_12 gt_12 = true := by
  decide +kernel

theorem class_12_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 12)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 12 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 12).length := by
    cases h : getClassList 12
    · simp [h] at hm
    · simp
  have hle : (getClassList 12).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 12) hpos hle specs_12 gt_12 class_12_ok

end Erdos811.C7m10
