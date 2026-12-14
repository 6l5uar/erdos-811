import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_808_9_1_ok :
    checkCutSlice (getClassList 808) apAnc_808 9 ((specs_808.drop 9).take 1) = true := by
  decide +kernel

private def specs_548 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_548 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 7 (.pus 8 (.pus 10 (.pus 12 (.pus 13 (.pus 14 .leaf)))))) (.cons (.pus 9 (.pus 10 (.pus 11 (.pus 12 (.pus 13 .leaf))))) (.cons (.pus 7 (.pus 8 (.pus 9 (.pus 10 .leaf)))) (.cons (.pus 7 (.pus 8 (.pus 9 .leaf))) (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_548_ok :
    checkClassRefuted (getClassList 548) specs_548 gt_548 = true := by
  decide +kernel

theorem class_548_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 548)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 548 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 548).length := by
    cases h : getClassList 548
    · simp [h] at hm
    · simp
  have hle : (getClassList 548).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 548) hpos hle specs_548 gt_548 class_548_ok

private def specs_435 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_435 : GTree := (.bc 1 [17, 18, 19, 20, 21, 22, 23, 24, 5, 6, 7, 14, 15, 16] (.cons (.pus 4 (.pus 6 (.pus 7 .leaf))) (.cons (.pus 1 (.pus 4 .leaf)) (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_435_ok :
    checkClassRefuted (getClassList 435) specs_435 gt_435 = true := by
  decide +kernel

theorem class_435_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 435)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 435 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 435).length := by
    cases h : getClassList 435
    · simp [h] at hm
    · simp
  have hle : (getClassList 435).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 435) hpos hle specs_435 gt_435 class_435_ok

private def specs_355 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_355 : GTree := (.pus 7 (.pus 8 (.pus 9 .leaf)))

private theorem class_355_ok :
    checkClassRefuted (getClassList 355) specs_355 gt_355 = true := by
  decide +kernel

theorem class_355_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 355)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 355 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 355).length := by
    cases h : getClassList 355
    · simp [h] at hm
    · simp
  have hle : (getClassList 355).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 355) hpos hle specs_355 gt_355 class_355_ok

private def specs_254 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_254 : GTree := (.pus 4 .leaf)

private theorem class_254_ok :
    checkClassRefuted (getClassList 254) specs_254 gt_254 = true := by
  decide +kernel

theorem class_254_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 254)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 254 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 254).length := by
    cases h : getClassList 254
    · simp [h] at hm
    · simp
  have hle : (getClassList 254).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 254) hpos hle specs_254 gt_254 class_254_ok

end Erdos811.C7m10
