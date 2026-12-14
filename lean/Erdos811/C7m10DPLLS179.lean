import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_785_0_2_ok :
    checkCutSlice (getClassList 785) apAnc_785 0 ((specs_785.drop 0).take 2) = true := by
  decide +kernel

private def specs_705 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_705 : GTree := (.bc 0 [22, 23, 24, 25, 26, 27, 28, 29, 30, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (.cons (.pus 16 (.pus 17 (.pus 29 (.pus 30 (.pus 1 (.pus 2 (.pus 8 .leaf))))))) (.cons (.pus 8 (.pus 11 (.pus 13 (.pus 16 (.pus 17 (.pus 19 (.pus 21 (.pus 25 .leaf)))))))) (.cons (.pus 4 (.pus 5 (.pus 7 (.pus 8 (.pus 10 (.pus 11 (.pus 12 .leaf))))))) (.cons (.pus 5 (.pus 8 (.pus 9 (.pus 11 (.pus 12 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_705_ok :
    checkClassRefuted (getClassList 705) specs_705 gt_705 = true := by
  decide +kernel

theorem class_705_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 705)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 705 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 705).length := by
    cases h : getClassList 705
    · simp [h] at hm
    · simp
  have hle : (getClassList 705).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 705) hpos hle specs_705 gt_705 class_705_ok

private def specs_611 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_611 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 .leaf)))) (.cons .leaf (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_611_ok :
    checkClassRefuted (getClassList 611) specs_611 gt_611 = true := by
  decide +kernel

theorem class_611_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 611)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 611 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 611).length := by
    cases h : getClassList 611
    · simp [h] at hm
    · simp
  have hle : (getClassList 611).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 611) hpos hle specs_611 gt_611 class_611_ok

private def specs_421 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_421 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 23, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_421_ok :
    checkClassRefuted (getClassList 421) specs_421 gt_421 = true := by
  decide +kernel

theorem class_421_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 421)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 421 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 421).length := by
    cases h : getClassList 421
    · simp [h] at hm
    · simp
  have hle : (getClassList 421).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 421) hpos hle specs_421 gt_421 class_421_ok

private def specs_420 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_420 : GTree := (.pus 8 (.pus 10 (.pus 11 .leaf)))

private theorem class_420_ok :
    checkClassRefuted (getClassList 420) specs_420 gt_420 = true := by
  decide +kernel

theorem class_420_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 420)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 420 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 420).length := by
    cases h : getClassList 420
    · simp [h] at hm
    · simp
  have hle : (getClassList 420).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 420) hpos hle specs_420 gt_420 class_420_ok

private def specs_37 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_37 : GTree := .leaf

private theorem class_37_ok :
    checkClassRefuted (getClassList 37) specs_37 gt_37 = true := by
  decide +kernel

theorem class_37_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 37)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 37 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 37).length := by
    cases h : getClassList 37
    · simp [h] at hm
    · simp
  have hle : (getClassList 37).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 37) hpos hle specs_37 gt_37 class_37_ok

end Erdos811.C7m10
