import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_810_15_3_ok :
    checkCutSlice (getClassList 810) apAnc_810 15 ((specs_810.drop 15).take 3) = true := by
  decide +kernel

private def specs_648 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_648 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 2 (.pus 8 (.pus 9 (.pus 10 .leaf)))) (.cons (.pus 7 (.pus 9 .leaf)) (.cons (.pus 2 (.pus 7 .leaf)) (.cons (.pus 4 .leaf) (.cons (.pus 2 .leaf) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_648_ok :
    checkClassRefuted (getClassList 648) specs_648 gt_648 = true := by
  decide +kernel

theorem class_648_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 648)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 648 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 648).length := by
    cases h : getClassList 648
    · simp [h] at hm
    · simp
  have hle : (getClassList 648).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 648) hpos hle specs_648 gt_648 class_648_ok

private def specs_430 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_430 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 1 (.pus 5 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_430_ok :
    checkClassRefuted (getClassList 430) specs_430 gt_430 = true := by
  decide +kernel

theorem class_430_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 430)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 430 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 430).length := by
    cases h : getClassList 430
    · simp [h] at hm
    · simp
  have hle : (getClassList 430).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 430) hpos hle specs_430 gt_430 class_430_ok

private def specs_278 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_278 : GTree := (.pus 7 (.pus 8 .leaf))

private theorem class_278_ok :
    checkClassRefuted (getClassList 278) specs_278 gt_278 = true := by
  decide +kernel

theorem class_278_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 278)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 278 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 278).length := by
    cases h : getClassList 278
    · simp [h] at hm
    · simp
  have hle : (getClassList 278).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 278) hpos hle specs_278 gt_278 class_278_ok

private def specs_10 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_10 : GTree := .leaf

private theorem class_10_ok :
    checkClassRefuted (getClassList 10) specs_10 gt_10 = true := by
  decide +kernel

theorem class_10_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 10)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 10 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 10).length := by
    cases h : getClassList 10
    · simp [h] at hm
    · simp
  have hle : (getClassList 10).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 10) hpos hle specs_10 gt_10 class_10_ok

end Erdos811.C7m10
