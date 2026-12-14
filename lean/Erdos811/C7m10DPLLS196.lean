import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_32_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 32 ((specs_811.drop 32).take 1) = true := by
  decide +kernel

private def specs_729 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_729 : GTree := (.bc 0 [23, 24, 25, 26, 27, 28, 29, 30, 31, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] (.cons (.pus 15 (.pus 16 (.pus 28 (.pus 30 (.pus 31 (.pus 2 (.pus 3 (.pus 4 (.pus 6 (.pus 7 .leaf)))))))))) (.cons (.pus 9 (.pus 14 (.pus 16 (.pus 19 (.pus 22 (.pus 26 (.pus 29 (.pus 30 .leaf)))))))) (.cons (.pus 3 (.pus 4 (.pus 8 (.pus 10 (.pus 12 (.pus 14 (.pus 15 .leaf))))))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 7 (.pus 8 (.pus 10 (.pus 11 .leaf))))))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 6 (.pus 8 (.pus 9 .leaf)))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 8 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_729_ok :
    checkClassRefuted (getClassList 729) specs_729 gt_729 = true := by
  decide +kernel

theorem class_729_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 729)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 729 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 729).length := by
    cases h : getClassList 729
    · simp [h] at hm
    · simp
  have hle : (getClassList 729).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 729) hpos hle specs_729 gt_729 class_729_ok

private def specs_602 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_602 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 8 (.pus 9 (.pus 12 (.pus 13 .leaf)))) (.cons (.pus 4 (.pus 5 (.pus 7 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 4 (.pus 5 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_602_ok :
    checkClassRefuted (getClassList 602) specs_602 gt_602 = true := by
  decide +kernel

theorem class_602_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 602)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 602 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 602).length := by
    cases h : getClassList 602
    · simp [h] at hm
    · simp
  have hle : (getClassList 602).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 602) hpos hle specs_602 gt_602 class_602_ok

private def specs_352 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_352 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 7, 8, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_352_ok :
    checkClassRefuted (getClassList 352) specs_352 gt_352 = true := by
  decide +kernel

theorem class_352_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 352)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 352 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 352).length := by
    cases h : getClassList 352
    · simp [h] at hm
    · simp
  have hle : (getClassList 352).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 352) hpos hle specs_352 gt_352 class_352_ok

private def specs_334 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_334 : GTree := (.bc 1 [15, 16, 17, 18, 19, 20, 21, 22, 5, 6, 11, 12, 13, 14] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_334_ok :
    checkClassRefuted (getClassList 334) specs_334 gt_334 = true := by
  decide +kernel

theorem class_334_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 334)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 334 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 334).length := by
    cases h : getClassList 334
    · simp [h] at hm
    · simp
  have hle : (getClassList 334).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 334) hpos hle specs_334 gt_334 class_334_ok

end Erdos811.C7m10
