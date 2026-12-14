import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_807_9_1_ok :
    checkCutSlice (getClassList 807) apAnc_807 9 ((specs_807.drop 9).take 1) = true := by
  decide +kernel

private def specs_685 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_685 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 2 (.pus 3 (.pus 26 (.pus 27 (.pus 28 (.pus 29 (.pus 6 (.pus 7 .leaf)))))))) (.cons (.pus 24 (.pus 27 (.pus 29 (.pus 5 (.pus 7 .leaf))))) (.cons (.pus 2 (.pus 3 (.pus 7 (.pus 10 (.pus 11 (.pus 13 .leaf)))))) (.cons (.pus 4 (.pus 6 (.pus 8 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_685_ok :
    checkClassRefuted (getClassList 685) specs_685 gt_685 = true := by
  decide +kernel

theorem class_685_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 685)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 685 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 685).length := by
    cases h : getClassList 685
    · simp [h] at hm
    · simp
  have hle : (getClassList 685).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 685) hpos hle specs_685 gt_685 class_685_ok

private def specs_581 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_581 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 .leaf)))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_581_ok :
    checkClassRefuted (getClassList 581) specs_581 gt_581 = true := by
  decide +kernel

theorem class_581_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 581)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 581 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 581).length := by
    cases h : getClassList 581
    · simp [h] at hm
    · simp
  have hle : (getClassList 581).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 581) hpos hle specs_581 gt_581 class_581_ok

private def specs_271 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_271 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_271_ok :
    checkClassRefuted (getClassList 271) specs_271 gt_271 = true := by
  decide +kernel

theorem class_271_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 271)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 271 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 271).length := by
    cases h : getClassList 271
    · simp [h] at hm
    · simp
  have hle : (getClassList 271).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 271) hpos hle specs_271 gt_271 class_271_ok

private def specs_147 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_147 : GTree := (.pus 4 .leaf)

private theorem class_147_ok :
    checkClassRefuted (getClassList 147) specs_147 gt_147 = true := by
  decide +kernel

theorem class_147_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 147)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 147 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 147).length := by
    cases h : getClassList 147
    · simp [h] at hm
    · simp
  have hle : (getClassList 147).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 147) hpos hle specs_147 gt_147 class_147_ok

private def specs_83 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_83 : GTree := .leaf

private theorem class_83_ok :
    checkClassRefuted (getClassList 83) specs_83 gt_83 = true := by
  decide +kernel

theorem class_83_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 83)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 83 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 83).length := by
    cases h : getClassList 83
    · simp [h] at hm
    · simp
  have hle : (getClassList 83).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 83) hpos hle specs_83 gt_83 class_83_ok

end Erdos811.C7m10
