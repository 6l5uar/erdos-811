import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_808_13_1_ok :
    checkCutSlice (getClassList 808) apAnc_808 13 ((specs_808.drop 13).take 1) = true := by
  decide +kernel

private def specs_710 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_710 : GTree := (.bc 1 [22, 23, 24, 25, 26, 27, 28, 29, 30, 5, 6, 7, 8, 14, 15, 16, 17, 18, 19, 20, 21] (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 8 (.pus 11 (.pus 12 (.pus 13 (.pus 16 .leaf)))))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 8 (.pus 10 (.pus 12 .leaf))))))) (.cons (.pus 4 (.pus 7 (.pus 8 (.pus 10 (.pus 12 (.pus 13 (.pus 15 .leaf))))))) (.cons (.pus 5 (.pus 8 (.pus 9 .leaf))) (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_710_ok :
    checkClassRefuted (getClassList 710) specs_710 gt_710 = true := by
  decide +kernel

theorem class_710_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 710)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 710 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 710).length := by
    cases h : getClassList 710
    · simp [h] at hm
    · simp
  have hle : (getClassList 710).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 710) hpos hle specs_710 gt_710 class_710_ok

private def specs_619 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_619 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 8 (.pus 9 (.pus 12 .leaf))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_619_ok :
    checkClassRefuted (getClassList 619) specs_619 gt_619 = true := by
  decide +kernel

theorem class_619_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 619)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 619 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 619).length := by
    cases h : getClassList 619
    · simp [h] at hm
    · simp
  have hle : (getClassList 619).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 619) hpos hle specs_619 gt_619 class_619_ok

private def specs_460 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_460 : GTree := (.bc 1 [17, 18, 19, 20, 21, 22, 23, 24, 5, 6, 7, 13, 14, 15, 16] (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_460_ok :
    checkClassRefuted (getClassList 460) specs_460 gt_460 = true := by
  decide +kernel

theorem class_460_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 460)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 460 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 460).length := by
    cases h : getClassList 460
    · simp [h] at hm
    · simp
  have hle : (getClassList 460).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 460) hpos hle specs_460 gt_460 class_460_ok

private def specs_331 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_331 : GTree := (.pus 21 (.pus 22 .leaf))

private theorem class_331_ok :
    checkClassRefuted (getClassList 331) specs_331 gt_331 = true := by
  decide +kernel

theorem class_331_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 331)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 331 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 331).length := by
    cases h : getClassList 331
    · simp [h] at hm
    · simp
  have hle : (getClassList 331).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 331) hpos hle specs_331 gt_331 class_331_ok

private def specs_96 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_96 : GTree := .leaf

private theorem class_96_ok :
    checkClassRefuted (getClassList 96) specs_96 gt_96 = true := by
  decide +kernel

theorem class_96_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 96)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 96 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 96).length := by
    cases h : getClassList 96
    · simp [h] at hm
    · simp
  have hle : (getClassList 96).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 96) hpos hle specs_96 gt_96 class_96_ok

end Erdos811.C7m10
