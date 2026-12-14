import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_809_12_1_ok :
    checkCutSlice (getClassList 809) apAnc_809 12 ((specs_809.drop 12).take 1) = true := by
  decide +kernel

private def specs_728 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_728 : GTree := (.bc 0 [23, 24, 25, 26, 27, 28, 29, 30, 31, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] (.cons (.pus 1 (.pus 2 (.pus 8 (.pus 9 (.pus 11 (.pus 12 (.pus 14 .leaf))))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 10 (.pus 11 (.pus 12 (.pus 15 .leaf))))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 8 (.pus 9 (.pus 11 (.pus 12 .leaf))))))) (.cons (.pus 5 (.pus 6 (.pus 7 (.pus 9 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 7 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_728_ok :
    checkClassRefuted (getClassList 728) specs_728 gt_728 = true := by
  decide +kernel

theorem class_728_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 728)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 728 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 728).length := by
    cases h : getClassList 728
    · simp [h] at hm
    · simp
  have hle : (getClassList 728).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 728) hpos hle specs_728 gt_728 class_728_ok

private def specs_620 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_620 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 7 (.pus 8 (.pus 9 .leaf))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_620_ok :
    checkClassRefuted (getClassList 620) specs_620 gt_620 = true := by
  decide +kernel

theorem class_620_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 620)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 620 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 620).length := by
    cases h : getClassList 620
    · simp [h] at hm
    · simp
  have hle : (getClassList 620).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 620) hpos hle specs_620 gt_620 class_620_ok

private def specs_412 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_412 : GTree := (.bc 2 [16, 17, 18, 19, 20, 21, 22, 23, 3, 4, 5, 6, 7, 8, 14, 15, 1] (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_412_ok :
    checkClassRefuted (getClassList 412) specs_412 gt_412 = true := by
  decide +kernel

theorem class_412_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 412)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 412 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 412).length := by
    cases h : getClassList 412
    · simp [h] at hm
    · simp
  have hle : (getClassList 412).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 412) hpos hle specs_412 gt_412 class_412_ok

private def specs_320 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_320 : GTree := (.pus 18 (.pus 19 .leaf))

private theorem class_320_ok :
    checkClassRefuted (getClassList 320) specs_320 gt_320 = true := by
  decide +kernel

theorem class_320_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 320)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 320 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 320).length := by
    cases h : getClassList 320
    · simp [h] at hm
    · simp
  have hle : (getClassList 320).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 320) hpos hle specs_320 gt_320 class_320_ok

private def specs_86 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_86 : GTree := .leaf

private theorem class_86_ok :
    checkClassRefuted (getClassList 86) specs_86 gt_86 = true := by
  decide +kernel

theorem class_86_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 86)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 86 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 86).length := by
    cases h : getClassList 86
    · simp [h] at hm
    · simp
  have hle : (getClassList 86).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 86) hpos hle specs_86 gt_86 class_86_ok

end Erdos811.C7m10
