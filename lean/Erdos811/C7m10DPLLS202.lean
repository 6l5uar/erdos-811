import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

private def specs_783 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_783 : GTree := (.bc 0 [28, 29, 30, 31, 32, 33, 34, 35, 36, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] (.cons (.pus 2 (.pus 4 (.pus 10 (.pus 12 (.pus 13 (.pus 15 (.pus 16 (.pus 17 (.pus 19 (.pus 20 .leaf)))))))))) (.cons (.pus 17 (.pus 13 (.pus 15 (.pus 34 (.pus 36 (.pus 2 (.pus 3 (.pus 4 (.pus 6 (.pus 8 (.pus 10 (.pus 11 .leaf)))))))))))) (.cons (.pus 3 (.pus 6 (.pus 8 (.pus 11 (.pus 14 (.pus 15 (.pus 16 (.pus 17 (.pus 20 (.pus 21 .leaf)))))))))) (.cons (.pus 3 (.pus 11 (.pus 12 (.pus 13 (.pus 16 (.pus 17 (.pus 19 (.pus 22 (.pus 23 (.pus 25 (.pus 26 .leaf))))))))))) (.cons (.pus 2 (.pus 4 (.pus 9 (.pus 10 (.pus 13 (.pus 14 .leaf)))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 8 (.pus 9 (.pus 10 (.pus 11 .leaf))))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 7 (.pus 9 (.pus 10 .leaf)))))) (.cons (.pus 3 (.pus 9 (.pus 11 (.pus 12 (.pus 13 (.pus 14 (.pus 16 (.pus 17 .leaf)))))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 7 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 2 (.pus 3 (.pus 5 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_783_ok :
    checkClassRefuted (getClassList 783) specs_783 gt_783 = true := by
  decide +kernel

theorem class_783_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 783)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 783 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 783).length := by
    cases h : getClassList 783
    · simp [h] at hm
    · simp
  have hle : (getClassList 783).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 783) hpos hle specs_783 gt_783 class_783_ok

theorem cutslice_791_5_1_ok :
    checkCutSlice (getClassList 791) apAnc_791 5 ((specs_791.drop 5).take 1) = true := by
  decide +kernel

private def specs_652 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_652 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 (.pus 9 (.pus 12 .leaf)))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 (.pus 9 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 3 (.pus 4 .leaf))) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_652_ok :
    checkClassRefuted (getClassList 652) specs_652 gt_652 = true := by
  decide +kernel

theorem class_652_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 652)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 652 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 652).length := by
    cases h : getClassList 652
    · simp [h] at hm
    · simp
  have hle : (getClassList 652).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 652) hpos hle specs_652 gt_652 class_652_ok

private def specs_542 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_542 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_542_ok :
    checkClassRefuted (getClassList 542) specs_542 gt_542 = true := by
  decide +kernel

theorem class_542_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 542)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 542 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 542).length := by
    cases h : getClassList 542
    · simp [h] at hm
    · simp
  have hle : (getClassList 542).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 542) hpos hle specs_542 gt_542 class_542_ok

private def specs_445 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_445 : GTree := (.bc 1 [17, 18, 19, 20, 21, 22, 23, 24, 5, 6, 7, 13, 14, 15, 16] (.cons .leaf (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_445_ok :
    checkClassRefuted (getClassList 445) specs_445 gt_445 = true := by
  decide +kernel

theorem class_445_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 445)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 445 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 445).length := by
    cases h : getClassList 445
    · simp [h] at hm
    · simp
  have hle : (getClassList 445).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 445) hpos hle specs_445 gt_445 class_445_ok

private def specs_204 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_204 : GTree := (.pus 16 .leaf)

private theorem class_204_ok :
    checkClassRefuted (getClassList 204) specs_204 gt_204 = true := by
  decide +kernel

theorem class_204_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 204)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 204 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 204).length := by
    cases h : getClassList 204
    · simp [h] at hm
    · simp
  have hle : (getClassList 204).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 204) hpos hle specs_204 gt_204 class_204_ok

end Erdos811.C7m10
