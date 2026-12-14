import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_810_7_1_ok :
    checkCutSlice (getClassList 810) apAnc_810 7 ((specs_810.drop 7).take 1) = true := by
  decide +kernel

private def specs_689 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_689 : GTree := (.bc 0 [22, 23, 24, 25, 26, 27, 28, 29, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (.cons (.pus 2 (.pus 8 (.pus 9 (.pus 10 (.pus 11 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 9 (.pus 10 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 2 (.pus 6 .leaf)) (.cons .leaf (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_689_ok :
    checkClassRefuted (getClassList 689) specs_689 gt_689 = true := by
  decide +kernel

theorem class_689_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 689)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 689 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 689).length := by
    cases h : getClassList 689
    · simp [h] at hm
    · simp
  have hle : (getClassList 689).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 689) hpos hle specs_689 gt_689 class_689_ok

private def specs_480 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_480 : GTree := (.bc 2 [17, 18, 19, 20, 21, 22, 23, 24, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 1] (.cons (.pus 4 (.pus 7 (.pus 8 .leaf))) (.cons (.pus 3 (.pus 6 .leaf)) (.cons (.pus 3 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_480_ok :
    checkClassRefuted (getClassList 480) specs_480 gt_480 = true := by
  decide +kernel

theorem class_480_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 480)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 480 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 480).length := by
    cases h : getClassList 480
    · simp [h] at hm
    · simp
  have hle : (getClassList 480).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 480) hpos hle specs_480 gt_480 class_480_ok

private def specs_394 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_394 : GTree := (.pus 17 (.bc 1 [16, 18, 19, 20, 21, 22, 23, 5, 6, 7, 12, 13, 14, 15] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_394_ok :
    checkClassRefuted (getClassList 394) specs_394 gt_394 = true := by
  decide +kernel

theorem class_394_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 394)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 394 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 394).length := by
    cases h : getClassList 394
    · simp [h] at hm
    · simp
  have hle : (getClassList 394).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 394) hpos hle specs_394 gt_394 class_394_ok

private def specs_233 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_233 : GTree := (.pus 7 .leaf)

private theorem class_233_ok :
    checkClassRefuted (getClassList 233) specs_233 gt_233 = true := by
  decide +kernel

theorem class_233_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 233)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 233 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 233).length := by
    cases h : getClassList 233
    · simp [h] at hm
    · simp
  have hle : (getClassList 233).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 233) hpos hle specs_233 gt_233 class_233_ok

end Erdos811.C7m10
