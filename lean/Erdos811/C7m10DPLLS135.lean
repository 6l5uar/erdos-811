import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_809_15_2_ok :
    checkCutSlice (getClassList 809) apAnc_809 15 ((specs_809.drop 15).take 2) = true := by
  decide +kernel

private def specs_662 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_662 : GTree := (.bc 1 [21, 22, 23, 24, 25, 26, 27, 28, 5, 6, 7, 8, 17, 18, 19, 20] (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 8 (.pus 11 (.pus 12 .leaf)))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 (.pus 7 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_662_ok :
    checkClassRefuted (getClassList 662) specs_662 gt_662 = true := by
  decide +kernel

theorem class_662_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 662)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 662 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 662).length := by
    cases h : getClassList 662
    · simp [h] at hm
    · simp
  have hle : (getClassList 662).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 662) hpos hle specs_662 gt_662 class_662_ok

private def specs_531 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_531 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 3 (.pus 4 (.pus 7 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_531_ok :
    checkClassRefuted (getClassList 531) specs_531 gt_531 = true := by
  decide +kernel

theorem class_531_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 531)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 531 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 531).length := by
    cases h : getClassList 531
    · simp [h] at hm
    · simp
  have hle : (getClassList 531).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 531) hpos hle specs_531 gt_531 class_531_ok

private def specs_382 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_382 : GTree := (.pus 18 (.bc 0 [16, 17, 19, 20, 21, 22, 23, 9, 10, 11, 12, 13, 14, 15] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_382_ok :
    checkClassRefuted (getClassList 382) specs_382 gt_382 = true := by
  decide +kernel

theorem class_382_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 382)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 382 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 382).length := by
    cases h : getClassList 382
    · simp [h] at hm
    · simp
  have hle : (getClassList 382).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 382) hpos hle specs_382 gt_382 class_382_ok

private def specs_228 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_228 : GTree := (.pus 20 .leaf)

private theorem class_228_ok :
    checkClassRefuted (getClassList 228) specs_228 gt_228 = true := by
  decide +kernel

theorem class_228_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 228)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 228 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 228).length := by
    cases h : getClassList 228
    · simp [h] at hm
    · simp
  have hle : (getClassList 228).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 228) hpos hle specs_228 gt_228 class_228_ok

end Erdos811.C7m10
