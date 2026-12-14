import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_809_8_1_ok :
    checkCutSlice (getClassList 809) apAnc_809 8 ((specs_809.drop 8).take 1) = true := by
  decide +kernel

private def specs_585 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_585 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 7 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_585_ok :
    checkClassRefuted (getClassList 585) specs_585 gt_585 = true := by
  decide +kernel

theorem class_585_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 585)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 585 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 585).length := by
    cases h : getClassList 585
    · simp [h] at hm
    · simp
  have hle : (getClassList 585).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 585) hpos hle specs_585 gt_585 class_585_ok

private def specs_268 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_268 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_268_ok :
    checkClassRefuted (getClassList 268) specs_268 gt_268 = true := by
  decide +kernel

theorem class_268_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 268)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 268 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 268).length := by
    cases h : getClassList 268
    · simp [h] at hm
    · simp
  have hle : (getClassList 268).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 268) hpos hle specs_268 gt_268 class_268_ok

private def specs_156 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_156 : GTree := (.pus 5 .leaf)

private theorem class_156_ok :
    checkClassRefuted (getClassList 156) specs_156 gt_156 = true := by
  decide +kernel

theorem class_156_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 156)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 156 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 156).length := by
    cases h : getClassList 156
    · simp [h] at hm
    · simp
  have hle : (getClassList 156).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 156) hpos hle specs_156 gt_156 class_156_ok

private def specs_108 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_108 : GTree := .leaf

private theorem class_108_ok :
    checkClassRefuted (getClassList 108) specs_108 gt_108 = true := by
  decide +kernel

theorem class_108_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 108)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 108 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 108).length := by
    cases h : getClassList 108
    · simp [h] at hm
    · simp
  have hle : (getClassList 108).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 108) hpos hle specs_108 gt_108 class_108_ok

end Erdos811.C7m10
