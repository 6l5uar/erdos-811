import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_808_12_1_ok :
    checkCutSlice (getClassList 808) apAnc_808 12 ((specs_808.drop 12).take 1) = true := by
  decide +kernel

private def specs_677 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_677 : GTree := (.bc 2 [21, 22, 23, 24, 25, 26, 27, 28, 29, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 3, 4] (.cons (.pus 6 (.pus 9 (.pus 10 (.pus 12 (.pus 15 (.pus 16 (.pus 19 (.pus 20 (.pus 22 .leaf))))))))) (.cons (.pus 7 (.pus 9 (.pus 10 (.pus 13 (.pus 14 (.pus 15 (.pus 16 .leaf))))))) (.cons (.pus 7 (.pus 10 (.pus 12 (.pus 13 (.pus 15 (.pus 16 (.pus 19 .leaf))))))) (.cons (.pus 6 (.pus 9 (.pus 10 (.pus 11 (.pus 12 .leaf))))) (.cons (.pus 3 (.pus 7 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_677_ok :
    checkClassRefuted (getClassList 677) specs_677 gt_677 = true := by
  decide +kernel

theorem class_677_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 677)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 677 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 677).length := by
    cases h : getClassList 677
    · simp [h] at hm
    · simp
  have hle : (getClassList 677).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 677) hpos hle specs_677 gt_677 class_677_ok

private def specs_583 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_583 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 26, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 .leaf)))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_583_ok :
    checkClassRefuted (getClassList 583) specs_583 gt_583 = true := by
  decide +kernel

theorem class_583_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 583)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 583 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 583).length := by
    cases h : getClassList 583
    · simp [h] at hm
    · simp
  have hle : (getClassList 583).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 583) hpos hle specs_583 gt_583 class_583_ok

private def specs_424 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_424 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_424_ok :
    checkClassRefuted (getClassList 424) specs_424 gt_424 = true := by
  decide +kernel

theorem class_424_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 424)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 424 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 424).length := by
    cases h : getClassList 424
    · simp [h] at hm
    · simp
  have hle : (getClassList 424).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 424) hpos hle specs_424 gt_424 class_424_ok

private def specs_134 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_134 : GTree := (.pus 3 .leaf)

private theorem class_134_ok :
    checkClassRefuted (getClassList 134) specs_134 gt_134 = true := by
  decide +kernel

theorem class_134_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 134)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 134 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 134).length := by
    cases h : getClassList 134
    · simp [h] at hm
    · simp
  have hle : (getClassList 134).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 134) hpos hle specs_134 gt_134 class_134_ok

private def specs_62 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_62 : GTree := .leaf

private theorem class_62_ok :
    checkClassRefuted (getClassList 62) specs_62 gt_62 = true := by
  decide +kernel

theorem class_62_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 62)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 62 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 62).length := by
    cases h : getClassList 62
    · simp [h] at hm
    · simp
  have hle : (getClassList 62).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 62) hpos hle specs_62 gt_62 class_62_ok

end Erdos811.C7m10
