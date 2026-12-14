import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_789_0_2_ok :
    checkCutSlice (getClassList 789) apAnc_789 0 ((specs_789.drop 0).take 2) = true := by
  decide +kernel

private def specs_629 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_629 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 27, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 6 (.pus 9 (.pus 11 (.pus 13 (.pus 16 (.pus 17 .leaf)))))) (.cons (.pus 12 (.pus 15 (.pus 17 (.pus 18 .leaf)))) (.cons (.pus 6 (.pus 9 (.pus 11 (.pus 12 .leaf)))) (.cons (.pus 1 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_629_ok :
    checkClassRefuted (getClassList 629) specs_629 gt_629 = true := by
  decide +kernel

theorem class_629_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 629)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 629 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 629).length := by
    cases h : getClassList 629
    · simp [h] at hm
    · simp
  have hle : (getClassList 629).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 629) hpos hle specs_629 gt_629 class_629_ok

private def specs_472 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_472 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 5 .leaf)))) (.cons (.pus 3 .leaf) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_472_ok :
    checkClassRefuted (getClassList 472) specs_472 gt_472 = true := by
  decide +kernel

theorem class_472_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 472)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 472 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 472).length := by
    cases h : getClassList 472
    · simp [h] at hm
    · simp
  have hle : (getClassList 472).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 472) hpos hle specs_472 gt_472 class_472_ok

private def specs_395 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_395 : GTree := (.pus 21 (.bc 0 [17, 18, 19, 20, 22, 23, 9, 10, 11, 12, 13, 14, 15, 16] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_395_ok :
    checkClassRefuted (getClassList 395) specs_395 gt_395 = true := by
  decide +kernel

theorem class_395_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 395)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 395 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 395).length := by
    cases h : getClassList 395
    · simp [h] at hm
    · simp
  have hle : (getClassList 395).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 395) hpos hle specs_395 gt_395 class_395_ok

private def specs_234 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_234 : GTree := (.pus 7 .leaf)

private theorem class_234_ok :
    checkClassRefuted (getClassList 234) specs_234 gt_234 = true := by
  decide +kernel

theorem class_234_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 234)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 234 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 234).length := by
    cases h : getClassList 234
    · simp [h] at hm
    · simp
  have hle : (getClassList 234).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 234) hpos hle specs_234 gt_234 class_234_ok

end Erdos811.C7m10
