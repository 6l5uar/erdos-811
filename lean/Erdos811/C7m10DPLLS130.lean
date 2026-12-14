import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_803_0_1_ok :
    checkCutSlice (getClassList 803) apAnc_803 0 ((specs_803.drop 0).take 1) = true := by
  decide +kernel

private def specs_634 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_634 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 5 (.pus 6 (.pus 8 (.pus 10 (.pus 11 (.pus 12 (.pus 13 .leaf))))))) (.cons (.pus 4 (.pus 6 (.pus 9 (.pus 10 (.pus 11 .leaf))))) (.cons (.pus 5 (.pus 6 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 4 (.pus 6 (.pus 7 .leaf))) (.cons (.pus 3 (.pus 5 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_634_ok :
    checkClassRefuted (getClassList 634) specs_634 gt_634 = true := by
  decide +kernel

theorem class_634_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 634)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 634 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 634).length := by
    cases h : getClassList 634
    · simp [h] at hm
    · simp
  have hle : (getClassList 634).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 634) hpos hle specs_634 gt_634 class_634_ok

private def specs_502 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_502 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 25, 6, 7, 8, 9, 15, 16, 17] (.cons (.pus 4 (.pus 5 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 4 .leaf))) (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_502_ok :
    checkClassRefuted (getClassList 502) specs_502 gt_502 = true := by
  decide +kernel

theorem class_502_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 502)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 502 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 502).length := by
    cases h : getClassList 502
    · simp [h] at hm
    · simp
  have hle : (getClassList 502).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 502) hpos hle specs_502 gt_502 class_502_ok

private def specs_329 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_329 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14, 15] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_329_ok :
    checkClassRefuted (getClassList 329) specs_329 gt_329 = true := by
  decide +kernel

theorem class_329_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 329)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 329 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 329).length := by
    cases h : getClassList 329
    · simp [h] at hm
    · simp
  have hle : (getClassList 329).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 329) hpos hle specs_329 gt_329 class_329_ok

private def specs_3 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_3 : GTree := .leaf

private theorem class_3_ok :
    checkClassRefuted (getClassList 3) specs_3 gt_3 = true := by
  decide +kernel

theorem class_3_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 3)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 3 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 3).length := by
    cases h : getClassList 3
    · simp [h] at hm
    · simp
  have hle : (getClassList 3).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 3) hpos hle specs_3 gt_3 class_3_ok

end Erdos811.C7m10
