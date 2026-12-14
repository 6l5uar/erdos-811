import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_799_5_2_ok :
    checkCutSlice (getClassList 799) apAnc_799 5 ((specs_799.drop 5).take 2) = true := by
  decide +kernel

private def specs_691 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_691 : GTree := (.bc 1 [22, 23, 24, 25, 26, 27, 28, 29, 5, 6, 7, 8, 9, 16, 17, 18, 19, 20, 21] (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 (.pus 9 (.pus 13 (.pus 14 .leaf))))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 8 (.pus 9 (.pus 11 .leaf)))))) (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 9 (.pus 11 (.pus 12 .leaf)))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 .leaf)))) (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_691_ok :
    checkClassRefuted (getClassList 691) specs_691 gt_691 = true := by
  decide +kernel

theorem class_691_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 691)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 691 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 691).length := by
    cases h : getClassList 691
    · simp [h] at hm
    · simp
  have hle : (getClassList 691).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 691) hpos hle specs_691 gt_691 class_691_ok

private def specs_429 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_429 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 1 (.pus 5 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_429_ok :
    checkClassRefuted (getClassList 429) specs_429 gt_429 = true := by
  decide +kernel

theorem class_429_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 429)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 429 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 429).length := by
    cases h : getClassList 429
    · simp [h] at hm
    · simp
  have hle : (getClassList 429).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 429) hpos hle specs_429 gt_429 class_429_ok

private def specs_439 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_439 : GTree := (.bc 1 [17, 18, 19, 20, 21, 22, 23, 24, 5, 6, 7, 13, 14, 15, 16] (.cons (.pus 3 (.pus 4 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_439_ok :
    checkClassRefuted (getClassList 439) specs_439 gt_439 = true := by
  decide +kernel

theorem class_439_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 439)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 439 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 439).length := by
    cases h : getClassList 439
    · simp [h] at hm
    · simp
  have hle : (getClassList 439).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 439) hpos hle specs_439 gt_439 class_439_ok

private def specs_179 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_179 : GTree := (.pus 3 .leaf)

private theorem class_179_ok :
    checkClassRefuted (getClassList 179) specs_179 gt_179 = true := by
  decide +kernel

theorem class_179_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 179)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 179 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 179).length := by
    cases h : getClassList 179
    · simp [h] at hm
    · simp
  have hle : (getClassList 179).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 179) hpos hle specs_179 gt_179 class_179_ok

end Erdos811.C7m10
