import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_802_4_2_ok :
    checkCutSlice (getClassList 802) apAnc_802 4 ((specs_802.drop 4).take 2) = true := by
  decide +kernel

private def specs_641 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_641 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 7 (.pus 9 (.pus 13 (.pus 14 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_641_ok :
    checkClassRefuted (getClassList 641) specs_641 gt_641 = true := by
  decide +kernel

theorem class_641_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 641)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 641 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 641).length := by
    cases h : getClassList 641
    · simp [h] at hm
    · simp
  have hle : (getClassList 641).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 641) hpos hle specs_641 gt_641 class_641_ok

private def specs_516 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_516 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_516_ok :
    checkClassRefuted (getClassList 516) specs_516 gt_516 = true := by
  decide +kernel

theorem class_516_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 516)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 516 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 516).length := by
    cases h : getClassList 516
    · simp [h] at hm
    · simp
  have hle : (getClassList 516).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 516) hpos hle specs_516 gt_516 class_516_ok

private def specs_305 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_305 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_305_ok :
    checkClassRefuted (getClassList 305) specs_305 gt_305 = true := by
  decide +kernel

theorem class_305_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 305)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 305 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 305).length := by
    cases h : getClassList 305
    · simp [h] at hm
    · simp
  have hle : (getClassList 305).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 305) hpos hle specs_305 gt_305 class_305_ok

private def specs_43 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_43 : GTree := .leaf

private theorem class_43_ok :
    checkClassRefuted (getClassList 43) specs_43 gt_43 = true := by
  decide +kernel

theorem class_43_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 43)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 43 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 43).length := by
    cases h : getClassList 43
    · simp [h] at hm
    · simp
  have hle : (getClassList 43).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 43) hpos hle specs_43 gt_43 class_43_ok

end Erdos811.C7m10
