import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_784_0_1_ok :
    checkCutSlice (getClassList 784) apAnc_784 0 ((specs_784.drop 0).take 1) = true := by
  decide +kernel

theorem cutslice_794_5_1_ok :
    checkCutSlice (getClassList 794) apAnc_794 5 ((specs_794.drop 5).take 1) = true := by
  decide +kernel

private def specs_696 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_696 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 9 (.pus 10 (.pus 12 (.pus 13 .leaf))))))) (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 10 (.pus 12 (.pus 14 (.pus 16 .leaf))))))) (.cons (.pus 6 (.pus 7 (.pus 9 .leaf))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 7 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_696_ok :
    checkClassRefuted (getClassList 696) specs_696 gt_696 = true := by
  decide +kernel

theorem class_696_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 696)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 696 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 696).length := by
    cases h : getClassList 696
    · simp [h] at hm
    · simp
  have hle : (getClassList 696).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 696) hpos hle specs_696 gt_696 class_696_ok

private def specs_503 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_503 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 4 (.pus 7 (.pus 8 .leaf))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_503_ok :
    checkClassRefuted (getClassList 503) specs_503 gt_503 = true := by
  decide +kernel

theorem class_503_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 503)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 503 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 503).length := by
    cases h : getClassList 503
    · simp [h] at hm
    · simp
  have hle : (getClassList 503).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 503) hpos hle specs_503 gt_503 class_503_ok

private def specs_285 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_285 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_285_ok :
    checkClassRefuted (getClassList 285) specs_285 gt_285 = true := by
  decide +kernel

theorem class_285_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 285)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 285 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 285).length := by
    cases h : getClassList 285
    · simp [h] at hm
    · simp
  have hle : (getClassList 285).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 285) hpos hle specs_285 gt_285 class_285_ok

private def specs_165 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_165 : GTree := (.pus 6 .leaf)

private theorem class_165_ok :
    checkClassRefuted (getClassList 165) specs_165 gt_165 = true := by
  decide +kernel

theorem class_165_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 165)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 165 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 165).length := by
    cases h : getClassList 165
    · simp [h] at hm
    · simp
  have hle : (getClassList 165).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 165) hpos hle specs_165 gt_165 class_165_ok

private def specs_117 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_117 : GTree := .leaf

private theorem class_117_ok :
    checkClassRefuted (getClassList 117) specs_117 gt_117 = true := by
  decide +kernel

theorem class_117_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 117)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 117 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 117).length := by
    cases h : getClassList 117
    · simp [h] at hm
    · simp
  have hle : (getClassList 117).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 117) hpos hle specs_117 gt_117 class_117_ok

end Erdos811.C7m10
