import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_796_3_2_ok :
    checkCutSlice (getClassList 796) apAnc_796 3 ((specs_796.drop 3).take 2) = true := by
  decide +kernel

private def specs_661 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_661 : GTree := (.bc 1 [21, 22, 23, 24, 25, 26, 27, 28, 5, 6, 7, 8, 17, 18, 19, 20] (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 8 (.pus 11 (.pus 12 .leaf)))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 (.pus 7 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_661_ok :
    checkClassRefuted (getClassList 661) specs_661 gt_661 = true := by
  decide +kernel

theorem class_661_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 661)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 661 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 661).length := by
    cases h : getClassList 661
    · simp [h] at hm
    · simp
  have hle : (getClassList 661).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 661) hpos hle specs_661 gt_661 class_661_ok

private def specs_530 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_530 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 2 (.pus 6 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_530_ok :
    checkClassRefuted (getClassList 530) specs_530 gt_530 = true := by
  decide +kernel

theorem class_530_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 530)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 530 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 530).length := by
    cases h : getClassList 530
    · simp [h] at hm
    · simp
  have hle : (getClassList 530).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 530) hpos hle specs_530 gt_530 class_530_ok

private def specs_384 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_384 : GTree := (.pus 20 (.bc 0 [16, 17, 18, 19, 21, 22, 23, 9, 10, 11, 12, 13, 14, 15] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_384_ok :
    checkClassRefuted (getClassList 384) specs_384 gt_384 = true := by
  decide +kernel

theorem class_384_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 384)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 384 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 384).length := by
    cases h : getClassList 384
    · simp [h] at hm
    · simp
  have hle : (getClassList 384).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 384) hpos hle specs_384 gt_384 class_384_ok

private def specs_225 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_225 : GTree := (.pus 4 .leaf)

private theorem class_225_ok :
    checkClassRefuted (getClassList 225) specs_225 gt_225 = true := by
  decide +kernel

theorem class_225_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 225)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 225 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 225).length := by
    cases h : getClassList 225
    · simp [h] at hm
    · simp
  have hle : (getClassList 225).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 225) hpos hle specs_225 gt_225 class_225_ok

end Erdos811.C7m10
