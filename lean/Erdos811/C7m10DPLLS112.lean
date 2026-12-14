import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_805_0_2_ok :
    checkCutSlice (getClassList 805) apAnc_805 0 ((specs_805.drop 0).take 2) = true := by
  decide +kernel

private def specs_589 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_589 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 5 (.pus 6 (.pus 7 (.pus 10 .leaf))))) (.cons (.pus 4 (.pus 6 (.pus 7 .leaf))) (.cons (.pus 2 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_589_ok :
    checkClassRefuted (getClassList 589) specs_589 gt_589 = true := by
  decide +kernel

theorem class_589_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 589)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 589 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 589).length := by
    cases h : getClassList 589
    · simp [h] at hm
    · simp
  have hle : (getClassList 589).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 589) hpos hle specs_589 gt_589 class_589_ok

private def specs_482 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_482 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 3 (.pus 6 .leaf)) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_482_ok :
    checkClassRefuted (getClassList 482) specs_482 gt_482 = true := by
  decide +kernel

theorem class_482_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 482)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 482 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 482).length := by
    cases h : getClassList 482
    · simp [h] at hm
    · simp
  have hle : (getClassList 482).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 482) hpos hle specs_482 gt_482 class_482_ok

private def specs_293 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_293 : GTree := (.pus 17 (.pus 18 .leaf))

private theorem class_293_ok :
    checkClassRefuted (getClassList 293) specs_293 gt_293 = true := by
  decide +kernel

theorem class_293_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 293)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 293 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 293).length := by
    cases h : getClassList 293
    · simp [h] at hm
    · simp
  have hle : (getClassList 293).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 293) hpos hle specs_293 gt_293 class_293_ok

private def specs_24 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_24 : GTree := .leaf

private theorem class_24_ok :
    checkClassRefuted (getClassList 24) specs_24 gt_24 = true := by
  decide +kernel

theorem class_24_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 24)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 24 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 24).length := by
    cases h : getClassList 24
    · simp [h] at hm
    · simp
  have hle : (getClassList 24).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 24) hpos hle specs_24 gt_24 class_24_ok

end Erdos811.C7m10
