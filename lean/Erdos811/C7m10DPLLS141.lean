import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_28_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 28 ((specs_811.drop 28).take 1) = true := by
  decide +kernel

private def specs_640 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_640 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 6 (.pus 7 (.pus 10 (.pus 11 (.pus 14 .leaf))))) (.cons (.pus 5 (.pus 7 (.pus 9 (.pus 11 .leaf)))) (.cons (.pus 5 (.pus 6 (.pus 9 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_640_ok :
    checkClassRefuted (getClassList 640) specs_640 gt_640 = true := by
  decide +kernel

theorem class_640_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 640)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 640 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 640).length := by
    cases h : getClassList 640
    · simp [h] at hm
    · simp
  have hle : (getClassList 640).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 640) hpos hle specs_640 gt_640 class_640_ok

private def specs_560 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_560 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 8 (.pus 9 .leaf)) (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_560_ok :
    checkClassRefuted (getClassList 560) specs_560 gt_560 = true := by
  decide +kernel

theorem class_560_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 560)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 560 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 560).length := by
    cases h : getClassList 560
    · simp [h] at hm
    · simp
  have hle : (getClassList 560).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 560) hpos hle specs_560 gt_560 class_560_ok

private def specs_397 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_397 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_397_ok :
    checkClassRefuted (getClassList 397) specs_397 gt_397 = true := by
  decide +kernel

theorem class_397_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 397)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 397 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 397).length := by
    cases h : getClassList 397
    · simp [h] at hm
    · simp
  have hle : (getClassList 397).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 397) hpos hle specs_397 gt_397 class_397_ok

private def specs_191 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_191 : GTree := (.pus 7 .leaf)

private theorem class_191_ok :
    checkClassRefuted (getClassList 191) specs_191 gt_191 = true := by
  decide +kernel

theorem class_191_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 191)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 191 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 191).length := by
    cases h : getClassList 191
    · simp [h] at hm
    · simp
  have hle : (getClassList 191).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 191) hpos hle specs_191 gt_191 class_191_ok

end Erdos811.C7m10
