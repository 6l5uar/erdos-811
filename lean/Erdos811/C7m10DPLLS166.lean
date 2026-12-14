import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_799_1_1_ok :
    checkCutSlice (getClassList 799) apAnc_799 1 ((specs_799.drop 1).take 1) = true := by
  decide +kernel

private def specs_693 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_693 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 14 (.pus 15 (.pus 19 (.pus 20 (.pus 29 (.pus 6 (.pus 7 .leaf))))))) (.cons (.pus 2 (.pus 12 (.pus 13 (.pus 15 (.pus 17 (.pus 18 (.pus 19 .leaf))))))) (.cons (.pus 2 (.pus 6 (.pus 10 (.pus 12 (.pus 13 (.pus 15 .leaf)))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 7 (.pus 9 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))))

private theorem class_693_ok :
    checkClassRefuted (getClassList 693) specs_693 gt_693 = true := by
  decide +kernel

theorem class_693_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 693)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 693 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 693).length := by
    cases h : getClassList 693
    · simp [h] at hm
    · simp
  have hle : (getClassList 693).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 693) hpos hle specs_693 gt_693 class_693_ok

private def specs_625 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_625 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 14, 15, 16, 17, 18, 19] (.cons (.pus 2 (.pus 4 (.pus 7 .leaf))) (.cons (.pus 3 (.pus 4 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 5 .leaf)))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_625_ok :
    checkClassRefuted (getClassList 625) specs_625 gt_625 = true := by
  decide +kernel

theorem class_625_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 625)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 625 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 625).length := by
    cases h : getClassList 625
    · simp [h] at hm
    · simp
  have hle : (getClassList 625).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 625) hpos hle specs_625 gt_625 class_625_ok

private def specs_418 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_418 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 5 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_418_ok :
    checkClassRefuted (getClassList 418) specs_418 gt_418 = true := by
  decide +kernel

theorem class_418_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 418)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 418 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 418).length := by
    cases h : getClassList 418
    · simp [h] at hm
    · simp
  have hle : (getClassList 418).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 418) hpos hle specs_418 gt_418 class_418_ok

private def specs_132 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_132 : GTree := (.pus 3 .leaf)

private theorem class_132_ok :
    checkClassRefuted (getClassList 132) specs_132 gt_132 = true := by
  decide +kernel

theorem class_132_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 132)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 132 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 132).length := by
    cases h : getClassList 132
    · simp [h] at hm
    · simp
  have hle : (getClassList 132).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 132) hpos hle specs_132 gt_132 class_132_ok

private def specs_57 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_57 : GTree := .leaf

private theorem class_57_ok :
    checkClassRefuted (getClassList 57) specs_57 gt_57 = true := by
  decide +kernel

theorem class_57_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 57)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 57 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 57).length := by
    cases h : getClassList 57
    · simp [h] at hm
    · simp
  have hle : (getClassList 57).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 57) hpos hle specs_57 gt_57 class_57_ok

end Erdos811.C7m10
