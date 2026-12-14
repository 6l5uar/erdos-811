import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_797_0_1_ok :
    checkCutSlice (getClassList 797) apAnc_797 0 ((specs_797.drop 0).take 1) = true := by
  decide +kernel

private def specs_711 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_711 : GTree := (.bc 0 [22, 23, 24, 25, 26, 27, 28, 29, 30, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (.cons (.pus 9 (.pus 10 (.pus 13 (.pus 14 (.pus 16 (.pus 17 (.pus 20 (.pus 21 (.pus 24 .leaf))))))))) (.cons (.pus 7 (.pus 9 (.pus 10 (.pus 13 (.pus 14 (.pus 16 (.pus 17 .leaf))))))) (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 9 (.pus 10 (.pus 12 .leaf)))))) (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 9 (.pus 10 (.pus 12 .leaf)))))) (.cons (.pus 5 (.pus 7 .leaf)) (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_711_ok :
    checkClassRefuted (getClassList 711) specs_711 gt_711 = true := by
  decide +kernel

theorem class_711_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 711)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 711 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 711).length := by
    cases h : getClassList 711
    · simp [h] at hm
    · simp
  have hle : (getClassList 711).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 711) hpos hle specs_711 gt_711 class_711_ok

private def specs_601 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_601 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 1 (.pus 2 (.pus 9 .leaf))) (.cons (.pus 5 (.pus 6 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 2 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_601_ok :
    checkClassRefuted (getClassList 601) specs_601 gt_601 = true := by
  decide +kernel

theorem class_601_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 601)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 601 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 601).length := by
    cases h : getClassList 601
    · simp [h] at hm
    · simp
  have hle : (getClassList 601).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 601) hpos hle specs_601 gt_601 class_601_ok

private def specs_459 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_459 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 5, 6, 7, 8, 14, 15, 16, 17] (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_459_ok :
    checkClassRefuted (getClassList 459) specs_459 gt_459 = true := by
  decide +kernel

theorem class_459_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 459)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 459 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 459).length := by
    cases h : getClassList 459
    · simp [h] at hm
    · simp
  have hle : (getClassList 459).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 459) hpos hle specs_459 gt_459 class_459_ok

private def specs_327 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_327 : GTree := (.pus 20 (.pus 21 .leaf))

private theorem class_327_ok :
    checkClassRefuted (getClassList 327) specs_327 gt_327 = true := by
  decide +kernel

theorem class_327_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 327)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 327 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 327).length := by
    cases h : getClassList 327
    · simp [h] at hm
    · simp
  have hle : (getClassList 327).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 327) hpos hle specs_327 gt_327 class_327_ok

private def specs_92 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_92 : GTree := .leaf

private theorem class_92_ok :
    checkClassRefuted (getClassList 92) specs_92 gt_92 = true := by
  decide +kernel

theorem class_92_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 92)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 92 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 92).length := by
    cases h : getClassList 92
    · simp [h] at hm
    · simp
  have hle : (getClassList 92).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 92) hpos hle specs_92 gt_92 class_92_ok

end Erdos811.C7m10
