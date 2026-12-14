import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_29_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 29 ((specs_811.drop 29).take 1) = true := by
  decide +kernel

private def specs_695 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_695 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 4 (.pus 10 (.pus 11 (.pus 12 (.pus 14 (.pus 15 (.pus 16 (.pus 18 .leaf)))))))) (.cons (.pus 3 (.pus 4 (.pus 5 (.pus 7 (.pus 9 (.pus 10 (.pus 11 .leaf))))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 7 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_695_ok :
    checkClassRefuted (getClassList 695) specs_695 gt_695 = true := by
  decide +kernel

theorem class_695_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 695)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 695 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 695).length := by
    cases h : getClassList 695
    · simp [h] at hm
    · simp
  have hle : (getClassList 695).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 695) hpos hle specs_695 gt_695 class_695_ok

private def specs_504 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_504 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 25, 5, 6, 7, 14, 15, 16, 17] (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 9 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_504_ok :
    checkClassRefuted (getClassList 504) specs_504 gt_504 = true := by
  decide +kernel

theorem class_504_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 504)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 504 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 504).length := by
    cases h : getClassList 504
    · simp [h] at hm
    · simp
  have hle : (getClassList 504).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 504) hpos hle specs_504 gt_504 class_504_ok

private def specs_422 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_422 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_422_ok :
    checkClassRefuted (getClassList 422) specs_422 gt_422 = true := by
  decide +kernel

theorem class_422_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 422)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 422 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 422).length := by
    cases h : getClassList 422
    · simp [h] at hm
    · simp
  have hle : (getClassList 422).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 422) hpos hle specs_422 gt_422 class_422_ok

private def specs_178 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_178 : GTree := (.pus 16 .leaf)

private theorem class_178_ok :
    checkClassRefuted (getClassList 178) specs_178 gt_178 = true := by
  decide +kernel

theorem class_178_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 178)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 178 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 178).length := by
    cases h : getClassList 178
    · simp [h] at hm
    · simp
  have hle : (getClassList 178).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 178) hpos hle specs_178 gt_178 class_178_ok

end Erdos811.C7m10
