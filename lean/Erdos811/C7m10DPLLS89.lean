import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_808_8_1_ok :
    checkCutSlice (getClassList 808) apAnc_808 8 ((specs_808.drop 8).take 1) = true := by
  decide +kernel

private def specs_553 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_553 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 13, 14, 15, 16, 17, 18] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_553_ok :
    checkClassRefuted (getClassList 553) specs_553 gt_553 = true := by
  decide +kernel

theorem class_553_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 553)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 553 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 553).length := by
    cases h : getClassList 553
    · simp [h] at hm
    · simp
  have hle : (getClassList 553).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 553) hpos hle specs_553 gt_553 class_553_ok

private def specs_306 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_306 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_306_ok :
    checkClassRefuted (getClassList 306) specs_306 gt_306 = true := by
  decide +kernel

theorem class_306_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 306)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 306 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 306).length := by
    cases h : getClassList 306
    · simp [h] at hm
    · simp
  have hle : (getClassList 306).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 306) hpos hle specs_306 gt_306 class_306_ok

private def specs_216 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_216 : GTree := (.pus 15 .leaf)

private theorem class_216_ok :
    checkClassRefuted (getClassList 216) specs_216 gt_216 = true := by
  decide +kernel

theorem class_216_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 216)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 216 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 216).length := by
    cases h : getClassList 216
    · simp [h] at hm
    · simp
  have hle : (getClassList 216).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 216) hpos hle specs_216 gt_216 class_216_ok

end Erdos811.C7m10
