import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_26_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 26 ((specs_811.drop 26).take 1) = true := by
  decide +kernel

private def specs_577 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_577 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 8 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_577_ok :
    checkClassRefuted (getClassList 577) specs_577 gt_577 = true := by
  decide +kernel

theorem class_577_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 577)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 577 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 577).length := by
    cases h : getClassList 577
    · simp [h] at hm
    · simp
  have hle : (getClassList 577).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 577) hpos hle specs_577 gt_577 class_577_ok

private def specs_284 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_284 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_284_ok :
    checkClassRefuted (getClassList 284) specs_284 gt_284 = true := by
  decide +kernel

theorem class_284_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 284)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 284 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 284).length := by
    cases h : getClassList 284
    · simp [h] at hm
    · simp
  have hle : (getClassList 284).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 284) hpos hle specs_284 gt_284 class_284_ok

private def specs_159 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_159 : GTree := (.pus 9 .leaf)

private theorem class_159_ok :
    checkClassRefuted (getClassList 159) specs_159 gt_159 = true := by
  decide +kernel

theorem class_159_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 159)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 159 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 159).length := by
    cases h : getClassList 159
    · simp [h] at hm
    · simp
  have hle : (getClassList 159).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 159) hpos hle specs_159 gt_159 class_159_ok

private def specs_111 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_111 : GTree := .leaf

private theorem class_111_ok :
    checkClassRefuted (getClassList 111) specs_111 gt_111 = true := by
  decide +kernel

theorem class_111_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 111)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 111 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 111).length := by
    cases h : getClassList 111
    · simp [h] at hm
    · simp
  have hle : (getClassList 111).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 111) hpos hle specs_111 gt_111 class_111_ok

end Erdos811.C7m10
