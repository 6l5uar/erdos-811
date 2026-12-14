import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_796_5_3_ok :
    checkCutSlice (getClassList 796) apAnc_796 5 ((specs_796.drop 5).take 3) = true := by
  decide +kernel

private def specs_559 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_559 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 26, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 6 .leaf))) (.cons .leaf (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_559_ok :
    checkClassRefuted (getClassList 559) specs_559 gt_559 = true := by
  decide +kernel

theorem class_559_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 559)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 559 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 559).length := by
    cases h : getClassList 559
    · simp [h] at hm
    · simp
  have hle : (getClassList 559).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 559) hpos hle specs_559 gt_559 class_559_ok

private def specs_326 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_326 : GTree := (.bc 1 [15, 16, 17, 18, 19, 20, 21, 22, 3, 4, 5, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_326_ok :
    checkClassRefuted (getClassList 326) specs_326 gt_326 = true := by
  decide +kernel

theorem class_326_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 326)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 326 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 326).length := by
    cases h : getClassList 326
    · simp [h] at hm
    · simp
  have hle : (getClassList 326).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 326) hpos hle specs_326 gt_326 class_326_ok

private def specs_162 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_162 : GTree := (.pus 5 .leaf)

private theorem class_162_ok :
    checkClassRefuted (getClassList 162) specs_162 gt_162 = true := by
  decide +kernel

theorem class_162_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 162)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 162 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 162).length := by
    cases h : getClassList 162
    · simp [h] at hm
    · simp
  have hle : (getClassList 162).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 162) hpos hle specs_162 gt_162 class_162_ok

private def specs_113 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_113 : GTree := .leaf

private theorem class_113_ok :
    checkClassRefuted (getClassList 113) specs_113 gt_113 = true := by
  decide +kernel

theorem class_113_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 113)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 113 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 113).length := by
    cases h : getClassList 113
    · simp [h] at hm
    · simp
  have hle : (getClassList 113).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 113) hpos hle specs_113 gt_113 class_113_ok

end Erdos811.C7m10
