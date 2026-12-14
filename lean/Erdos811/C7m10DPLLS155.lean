import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_777_0_2_ok :
    checkCutSlice (getClassList 777) apAnc_777 0 ((specs_777.drop 0).take 2) = true := by
  decide +kernel

private def specs_702 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_702 : GTree := (.bc 3 [21, 22, 23, 24, 25, 26, 27, 28, 29, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 1] (.cons (.pus 3 (.pus 11 (.pus 18 (.pus 19 (.pus 20 (.pus 26 (.pus 27 .leaf))))))) (.cons (.pus 3 (.pus 7 (.pus 10 (.pus 11 (.pus 14 (.pus 16 .leaf)))))) (.cons (.pus 11 (.pus 16 (.pus 17 (.pus 19 .leaf)))) (.cons (.pus 6 (.pus 9 (.pus 12 (.pus 13 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 5 (.pus 7 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_702_ok :
    checkClassRefuted (getClassList 702) specs_702 gt_702 = true := by
  decide +kernel

theorem class_702_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 702)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 702 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 702).length := by
    cases h : getClassList 702
    · simp [h] at hm
    · simp
  have hle : (getClassList 702).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 702) hpos hle specs_702 gt_702 class_702_ok

private def specs_580 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_580 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 .leaf)))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_580_ok :
    checkClassRefuted (getClassList 580) specs_580 gt_580 = true := by
  decide +kernel

theorem class_580_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 580)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 580 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 580).length := by
    cases h : getClassList 580
    · simp [h] at hm
    · simp
  have hle : (getClassList 580).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 580) hpos hle specs_580 gt_580 class_580_ok

private def specs_263 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_263 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_263_ok :
    checkClassRefuted (getClassList 263) specs_263 gt_263 = true := by
  decide +kernel

theorem class_263_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 263)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 263 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 263).length := by
    cases h : getClassList 263
    · simp [h] at hm
    · simp
  have hle : (getClassList 263).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 263) hpos hle specs_263 gt_263 class_263_ok

private def specs_145 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_145 : GTree := (.pus 4 .leaf)

private theorem class_145_ok :
    checkClassRefuted (getClassList 145) specs_145 gt_145 = true := by
  decide +kernel

theorem class_145_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 145)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 145 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 145).length := by
    cases h : getClassList 145
    · simp [h] at hm
    · simp
  have hle : (getClassList 145).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 145) hpos hle specs_145 gt_145 class_145_ok

private def specs_81 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_81 : GTree := .leaf

private theorem class_81_ok :
    checkClassRefuted (getClassList 81) specs_81 gt_81 = true := by
  decide +kernel

theorem class_81_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 81)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 81 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 81).length := by
    cases h : getClassList 81
    · simp [h] at hm
    · simp
  have hle : (getClassList 81).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 81) hpos hle specs_81 gt_81 class_81_ok

end Erdos811.C7m10
