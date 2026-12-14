import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_807_6_1_ok :
    checkCutSlice (getClassList 807) apAnc_807 6 ((specs_807.drop 6).take 1) = true := by
  decide +kernel

private def specs_623 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_623 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 27, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 (.pus 8 (.pus 9 .leaf)))))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 (.pus 7 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_623_ok :
    checkClassRefuted (getClassList 623) specs_623 gt_623 = true := by
  decide +kernel

theorem class_623_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 623)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 623 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 623).length := by
    cases h : getClassList 623
    · simp [h] at hm
    · simp
  have hle : (getClassList 623).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 623) hpos hle specs_623 gt_623 class_623_ok

private def specs_361 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_361 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 23, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_361_ok :
    checkClassRefuted (getClassList 361) specs_361 gt_361 = true := by
  decide +kernel

theorem class_361_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 361)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 361 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 361).length := by
    cases h : getClassList 361
    · simp [h] at hm
    · simp
  have hle : (getClassList 361).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 361) hpos hle specs_361 gt_361 class_361_ok

private def specs_308 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_308 : GTree := (.bc 1 [16, 17, 18, 19, 20, 21, 22, 5, 6, 7, 8, 14, 15] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))

private theorem class_308_ok :
    checkClassRefuted (getClassList 308) specs_308 gt_308 = true := by
  decide +kernel

theorem class_308_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 308)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 308 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 308).length := by
    cases h : getClassList 308
    · simp [h] at hm
    · simp
  have hle : (getClassList 308).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 308) hpos hle specs_308 gt_308 class_308_ok

private def specs_102 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_102 : GTree := .leaf

private theorem class_102_ok :
    checkClassRefuted (getClassList 102) specs_102 gt_102 = true := by
  decide +kernel

theorem class_102_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 102)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 102 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 102).length := by
    cases h : getClassList 102
    · simp [h] at hm
    · simp
  have hle : (getClassList 102).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 102) hpos hle specs_102 gt_102 class_102_ok

end Erdos811.C7m10
