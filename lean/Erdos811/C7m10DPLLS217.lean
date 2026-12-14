import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_789_2_1_ok :
    checkCutSlice (getClassList 789) apAnc_789 2 ((specs_789.drop 2).take 1) = true := by
  decide +kernel

private def specs_704 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_704 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.sp 22 (.pus 1 (.pus 2 (.pua 4 21 (.pua 5 21 (.pus 6 (.pua 7 21 (.pua 8 21 (.pus 9 .leaf)))))))) (.pus 6 (.sp 23 (.pus 1 (.pus 2 (.pua 4 21 (.pua 5 21 (.pua 7 21 (.pua 8 21 .leaf)))))) (.sp 24 (.pus 1 (.pua 3 21 (.pua 5 21 (.pus 7 (.pua 8 21 (.pua 9 21 .leaf)))))) (.pus 7 (.pus 8 (.pus 11 (.pus 12 (.pus 13 (.pus 15 .leaf)))))))))) (.cons (.pus 7 (.pus 8 (.pus 12 (.pus 16 (.pus 20 (.pus 25 (.pus 27 (.pus 29 (.pus 30 .leaf))))))))) (.cons (.sp 24 (.pus 1 (.pus 2 .leaf)) (.pus 4 (.pus 5 (.pus 7 (.pus 8 (.pus 10 (.pus 11 (.pus 12 .leaf)))))))) (.cons (.pus 6 (.pus 8 (.pus 11 (.pus 12 (.pus 13 (.pus 15 (.pus 16 .leaf))))))) (.cons (.pus 2 (.pus 3 (.pus 5 (.pus 6 (.pus 8 (.pus 9 .leaf)))))) (.cons (.pus 1 (.pus 6 (.pus 7 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 3 (.pus 4 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_704_ok :
    checkClassRefuted (getClassList 704) specs_704 gt_704 = true := by
  decide +kernel

theorem class_704_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 704)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 704 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 704).length := by
    cases h : getClassList 704
    · simp [h] at hm
    · simp
  have hle : (getClassList 704).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 704) hpos hle specs_704 gt_704 class_704_ok

private def specs_663 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_663 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 13 (.pus 14 (.pus 15 (.pus 18 (.pus 19 (.pus 21 .leaf)))))) (.cons (.pus 2 (.pus 12 (.pus 14 (.pus 15 (.pus 17 (.pus 19 .leaf)))))) (.cons (.pus 2 (.pus 6 (.pus 10 (.pus 12 (.pus 13 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 3 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_663_ok :
    checkClassRefuted (getClassList 663) specs_663 gt_663 = true := by
  decide +kernel

theorem class_663_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 663)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 663 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 663).length := by
    cases h : getClassList 663
    · simp [h] at hm
    · simp
  have hle : (getClassList 663).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 663) hpos hle specs_663 gt_663 class_663_ok

private def specs_557 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_557 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 7 (.pus 8 .leaf)) (.cons (.pus 3 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_557_ok :
    checkClassRefuted (getClassList 557) specs_557 gt_557 = true := by
  decide +kernel

theorem class_557_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 557)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 557 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 557).length := by
    cases h : getClassList 557
    · simp [h] at hm
    · simp
  have hle : (getClassList 557).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 557) hpos hle specs_557 gt_557 class_557_ok

private def specs_267 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_267 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_267_ok :
    checkClassRefuted (getClassList 267) specs_267 gt_267 = true := by
  decide +kernel

theorem class_267_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 267)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 267 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 267).length := by
    cases h : getClassList 267
    · simp [h] at hm
    · simp
  have hle : (getClassList 267).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 267) hpos hle specs_267 gt_267 class_267_ok

private def specs_166 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_166 : GTree := (.pus 6 .leaf)

private theorem class_166_ok :
    checkClassRefuted (getClassList 166) specs_166 gt_166 = true := by
  decide +kernel

theorem class_166_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 166)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 166 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 166).length := by
    cases h : getClassList 166
    · simp [h] at hm
    · simp
  have hle : (getClassList 166).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 166) hpos hle specs_166 gt_166 class_166_ok

private def specs_118 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_118 : GTree := .leaf

private theorem class_118_ok :
    checkClassRefuted (getClassList 118) specs_118 gt_118 = true := by
  decide +kernel

theorem class_118_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 118)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 118 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 118).length := by
    cases h : getClassList 118
    · simp [h] at hm
    · simp
  have hle : (getClassList 118).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 118) hpos hle specs_118 gt_118 class_118_ok

end Erdos811.C7m10
