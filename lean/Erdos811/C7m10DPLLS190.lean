import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_796_0_1_ok :
    checkCutSlice (getClassList 796) apAnc_796 0 ((specs_796.drop 0).take 1) = true := by
  decide +kernel

private def specs_743 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_743 : GTree := (.bc 0 [24, 25, 26, 27, 28, 29, 30, 31, 32, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] (.cons (.pus 2 (.pus 4 (.pus 9 (.pus 10 (.pus 11 (.pus 12 (.pus 13 (.pus 16 .leaf)))))))) (.cons (.pus 2 (.pus 4 (.pus 10 (.pus 12 (.pus 13 (.pus 16 (.pus 17 (.pus 19 .leaf)))))))) (.cons (.pus 3 (.pus 4 (.pus 8 (.pus 9 (.pus 12 (.pus 13 .leaf)))))) (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 10 (.pus 11 .leaf))))) (.cons (.pus 7 (.pus 8 .leaf)) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 (.pus 6 (.pus 7 .leaf)))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_743_ok :
    checkClassRefuted (getClassList 743) specs_743 gt_743 = true := by
  decide +kernel

theorem class_743_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 743)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 743 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 743).length := by
    cases h : getClassList 743
    · simp [h] at hm
    · simp
  have hle : (getClassList 743).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 743) hpos hle specs_743 gt_743 class_743_ok

private def specs_655 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_655 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 2 (.pus 8 (.pus 9 (.pus 10 .leaf)))) (.cons (.pus 2 (.pus 5 (.pus 7 (.pus 9 .leaf)))) (.cons (.pus 2 (.pus 5 (.pus 7 .leaf))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 .leaf)))) (.cons .leaf (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_655_ok :
    checkClassRefuted (getClassList 655) specs_655 gt_655 = true := by
  decide +kernel

theorem class_655_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 655)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 655 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 655).length := by
    cases h : getClassList 655
    · simp [h] at hm
    · simp
  have hle : (getClassList 655).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 655) hpos hle specs_655 gt_655 class_655_ok

private def specs_487 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_487 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 2 (.pus 5 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_487_ok :
    checkClassRefuted (getClassList 487) specs_487 gt_487 = true := by
  decide +kernel

theorem class_487_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 487)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 487 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 487).length := by
    cases h : getClassList 487
    · simp [h] at hm
    · simp
  have hle : (getClassList 487).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 487) hpos hle specs_487 gt_487 class_487_ok

private def specs_527 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_527 : GTree := (.pus 13 (.pus 21 (.pus 22 (.pus 23 (.pus 24 .leaf)))))

private theorem class_527_ok :
    checkClassRefuted (getClassList 527) specs_527 gt_527 = true := by
  decide +kernel

theorem class_527_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 527)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 527 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 527).length := by
    cases h : getClassList 527
    · simp [h] at hm
    · simp
  have hle : (getClassList 527).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 527) hpos hle specs_527 gt_527 class_527_ok

private def specs_74 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_74 : GTree := .leaf

private theorem class_74_ok :
    checkClassRefuted (getClassList 74) specs_74 gt_74 = true := by
  decide +kernel

theorem class_74_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 74)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 74 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 74).length := by
    cases h : getClassList 74
    · simp [h] at hm
    · simp
  have hle : (getClassList 74).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 74) hpos hle specs_74 gt_74 class_74_ok

end Erdos811.C7m10
