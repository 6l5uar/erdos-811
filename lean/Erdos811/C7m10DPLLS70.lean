import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_804_4_2_ok :
    checkCutSlice (getClassList 804) apAnc_804 4 ((specs_804.drop 4).take 2) = true := by
  decide +kernel

private def specs_454 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_454 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_454_ok :
    checkClassRefuted (getClassList 454) specs_454 gt_454 = true := by
  decide +kernel

theorem class_454_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 454)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 454 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 454).length := by
    cases h : getClassList 454
    · simp [h] at hm
    · simp
  have hle : (getClassList 454).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 454) hpos hle specs_454 gt_454 class_454_ok

private def specs_318 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_318 : GTree := (.pus 19 (.pus 20 .leaf))

private theorem class_318_ok :
    checkClassRefuted (getClassList 318) specs_318 gt_318 = true := by
  decide +kernel

theorem class_318_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 318)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 318 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 318).length := by
    cases h : getClassList 318
    · simp [h] at hm
    · simp
  have hle : (getClassList 318).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 318) hpos hle specs_318 gt_318 class_318_ok

private def specs_80 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_80 : GTree := .leaf

private theorem class_80_ok :
    checkClassRefuted (getClassList 80) specs_80 gt_80 = true := by
  decide +kernel

theorem class_80_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 80)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 80 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 80).length := by
    cases h : getClassList 80
    · simp [h] at hm
    · simp
  have hle : (getClassList 80).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 80) hpos hle specs_80 gt_80 class_80_ok

end Erdos811.C7m10
