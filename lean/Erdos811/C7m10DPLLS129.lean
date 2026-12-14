import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_799_0_1_ok :
    checkCutSlice (getClassList 799) apAnc_799 0 ((specs_799.drop 0).take 1) = true := by
  decide +kernel

private def specs_642 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_642 : GTree := (.bc 1 [20, 21, 22, 23, 24, 25, 26, 27, 28, 5, 6, 7, 8, 14, 15, 16, 17, 18, 19] (.cons (.pus 7 (.pus 8 (.pus 11 (.pus 12 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 8 (.pus 10 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_642_ok :
    checkClassRefuted (getClassList 642) specs_642 gt_642 = true := by
  decide +kernel

theorem class_642_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 642)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 642 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 642).length := by
    cases h : getClassList 642
    · simp [h] at hm
    · simp
  have hle : (getClassList 642).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 642) hpos hle specs_642 gt_642 class_642_ok

private def specs_532 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_532 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 25, 5, 6, 7, 14, 15, 16, 17] (.cons (.pus 3 (.pus 4 (.pus 7 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_532_ok :
    checkClassRefuted (getClassList 532) specs_532 gt_532 = true := by
  decide +kernel

theorem class_532_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 532)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 532 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 532).length := by
    cases h : getClassList 532
    · simp [h] at hm
    · simp
  have hle : (getClassList 532).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 532) hpos hle specs_532 gt_532 class_532_ok

private def specs_337 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_337 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14, 15] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_337_ok :
    checkClassRefuted (getClassList 337) specs_337 gt_337 = true := by
  decide +kernel

theorem class_337_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 337)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 337 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 337).length := by
    cases h : getClassList 337
    · simp [h] at hm
    · simp
  have hle : (getClassList 337).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 337) hpos hle specs_337 gt_337 class_337_ok

private def specs_4 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_4 : GTree := .leaf

private theorem class_4_ok :
    checkClassRefuted (getClassList 4) specs_4 gt_4 = true := by
  decide +kernel

theorem class_4_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 4)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 4 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 4).length := by
    cases h : getClassList 4
    · simp [h] at hm
    · simp
  have hle : (getClassList 4).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 4) hpos hle specs_4 gt_4 class_4_ok

end Erdos811.C7m10
