import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_38_3_ok :
    checkCutSlice (getClassList 811) apAnc_811 38 ((specs_811.drop 38).take 3) = true := by
  decide +kernel

private def specs_603 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_603 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 9 (.pus 11 (.pus 12 (.pus 13 (.pus 14 .leaf))))) (.cons (.pus 4 (.pus 5 (.pus 7 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 4 (.pus 5 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_603_ok :
    checkClassRefuted (getClassList 603) specs_603 gt_603 = true := by
  decide +kernel

theorem class_603_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 603)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 603 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 603).length := by
    cases h : getClassList 603
    · simp [h] at hm
    · simp
  have hle : (getClassList 603).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 603) hpos hle specs_603 gt_603 class_603_ok

private def specs_477 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_477 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 2 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 5 .leaf) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_477_ok :
    checkClassRefuted (getClassList 477) specs_477 gt_477 = true := by
  decide +kernel

theorem class_477_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 477)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 477 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 477).length := by
    cases h : getClassList 477
    · simp [h] at hm
    · simp
  have hle : (getClassList 477).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 477) hpos hle specs_477 gt_477 class_477_ok

private def specs_314 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_314 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 8, 9, 10, 11, 12, 13, 14] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_314_ok :
    checkClassRefuted (getClassList 314) specs_314 gt_314 = true := by
  decide +kernel

theorem class_314_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 314)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 314 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 314).length := by
    cases h : getClassList 314
    · simp [h] at hm
    · simp
  have hle : (getClassList 314).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 314) hpos hle specs_314 gt_314 class_314_ok

private def specs_125 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_125 : GTree := .leaf

private theorem class_125_ok :
    checkClassRefuted (getClassList 125) specs_125 gt_125 = true := by
  decide +kernel

theorem class_125_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 125)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 125 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 125).length := by
    cases h : getClassList 125
    · simp [h] at hm
    · simp
  have hle : (getClassList 125).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 125) hpos hle specs_125 gt_125 class_125_ok

end Erdos811.C7m10
