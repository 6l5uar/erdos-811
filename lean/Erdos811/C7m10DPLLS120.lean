import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_792_0_3_ok :
    checkCutSlice (getClassList 792) apAnc_792 0 ((specs_792.drop 0).take 3) = true := by
  decide +kernel

private def specs_692 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_692 : GTree := (.bc 0 [22, 23, 24, 25, 26, 27, 28, 29, 14, 15, 16, 17, 18, 19, 20, 21] (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 10 (.pus 11 .leaf))))) (.cons (.pus 9 (.pus 10 .leaf)) (.cons (.pus 2 (.pus 4 (.pus 8 .leaf))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 3 .leaf) (.cons .leaf (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_692_ok :
    checkClassRefuted (getClassList 692) specs_692 gt_692 = true := by
  decide +kernel

theorem class_692_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 692)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 692 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 692).length := by
    cases h : getClassList 692
    · simp [h] at hm
    · simp
  have hle : (getClassList 692).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 692) hpos hle specs_692 gt_692 class_692_ok

private def specs_364 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_364 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 23, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_364_ok :
    checkClassRefuted (getClassList 364) specs_364 gt_364 = true := by
  decide +kernel

theorem class_364_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 364)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 364 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 364).length := by
    cases h : getClassList 364
    · simp [h] at hm
    · simp
  have hle : (getClassList 364).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 364) hpos hle specs_364 gt_364 class_364_ok

private def specs_316 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_316 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 11, 12, 13, 14, 15] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))

private theorem class_316_ok :
    checkClassRefuted (getClassList 316) specs_316 gt_316 = true := by
  decide +kernel

theorem class_316_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 316)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 316 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 316).length := by
    cases h : getClassList 316
    · simp [h] at hm
    · simp
  have hle : (getClassList 316).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 316) hpos hle specs_316 gt_316 class_316_ok

private def specs_77 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_77 : GTree := .leaf

private theorem class_77_ok :
    checkClassRefuted (getClassList 77) specs_77 gt_77 = true := by
  decide +kernel

theorem class_77_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 77)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 77 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 77).length := by
    cases h : getClassList 77
    · simp [h] at hm
    · simp
  have hle : (getClassList 77).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 77) hpos hle specs_77 gt_77 class_77_ok

end Erdos811.C7m10
