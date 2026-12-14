import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_798_3_1_ok :
    checkCutSlice (getClassList 798) apAnc_798 3 ((specs_798.drop 3).take 1) = true := by
  decide +kernel

private def specs_727 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_727 : GTree := (.bc 0 [23, 24, 25, 26, 27, 28, 29, 30, 31, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] (.cons (.pus 2 (.pus 15 (.pus 30 (.pus 31 (.pus 8 (.pus 9 (.pus 12 (.pus 13 .leaf)))))))) (.cons (.pus 2 (.pus 8 (.pus 9 (.pus 11 (.pus 14 (.pus 15 (.pus 17 (.pus 18 .leaf)))))))) (.cons (.pus 1 (.pus 2 (.pus 6 (.pus 7 (.pus 8 (.pus 9 (.pus 11 .leaf))))))) (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 9 (.pus 10 (.pus 13 .leaf)))))) (.cons (.pus 4 (.pus 5 (.pus 7 (.pus 9 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_727_ok :
    checkClassRefuted (getClassList 727) specs_727 gt_727 = true := by
  decide +kernel

theorem class_727_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 727)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 727 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 727).length := by
    cases h : getClassList 727
    · simp [h] at hm
    · simp
  have hle : (getClassList 727).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 727) hpos hle specs_727 gt_727 class_727_ok

private def specs_631 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_631 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 27, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 5 (.pus 7 (.pus 9 (.pus 10 .leaf)))) (.cons (.pus 2 (.pus 5 (.pus 7 (.pus 10 .leaf)))) (.cons (.pus 2 (.pus 6 (.pus 7 .leaf))) (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 3 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_631_ok :
    checkClassRefuted (getClassList 631) specs_631 gt_631 = true := by
  decide +kernel

theorem class_631_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 631)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 631 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 631).length := by
    cases h : getClassList 631
    · simp [h] at hm
    · simp
  have hle : (getClassList 631).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 631) hpos hle specs_631 gt_631 class_631_ok

private def specs_359 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_359 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 23, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_359_ok :
    checkClassRefuted (getClassList 359) specs_359 gt_359 = true := by
  decide +kernel

theorem class_359_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 359)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 359 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 359).length := by
    cases h : getClassList 359
    · simp [h] at hm
    · simp
  have hle : (getClassList 359).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 359) hpos hle specs_359 gt_359 class_359_ok

private def specs_379 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_379 : GTree := (.pus 20 (.bc 1 [17, 18, 19, 21, 22, 23, 5, 6, 7, 8, 15, 16] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))

private theorem class_379_ok :
    checkClassRefuted (getClassList 379) specs_379 gt_379 = true := by
  decide +kernel

theorem class_379_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 379)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 379 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 379).length := by
    cases h : getClassList 379
    · simp [h] at hm
    · simp
  have hle : (getClassList 379).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 379) hpos hle specs_379 gt_379 class_379_ok

end Erdos811.C7m10
