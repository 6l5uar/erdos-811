import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_763 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_763 : GTree := (.bc 0 [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (.cons (.sp 26 (.pua 6 25 (.pua 7 25 (.pua 8 25 (.pua 9 25 (.pua 11 25 (.pua 12 25 (.pua 13 25 .leaf))))))) (.sp 27 (.pua 6 25 (.pua 7 25 (.pua 8 25 (.pua 9 25 (.pua 11 25 (.pua 12 25 (.pua 13 25 .leaf))))))) (.sp 28 (.pua 5 25 (.pua 7 25 (.pua 8 28 (.pua 9 25 (.pua 10 25 (.pus 11 .leaf)))))) (.sp 29 (.pua 5 25 (.pua 7 25 (.pus 8 (.pua 9 25 (.pua 10 25 (.pus 11 .leaf)))))) (.sp 30 (.pua 5 25 (.pua 6 25 (.pua 8 25 (.pua 9 30 (.pua 10 25 .leaf))))) (.sp 31 (.pua 5 25 (.pua 6 25 (.pua 8 25 (.pus 9 (.pua 10 25 .leaf))))) (.pus 8 (.pus 9 (.pus 13 (.pus 14 .leaf)))))))))) (.cons (.pus 3 (.pus 4 (.sp 27 (.pus 6 (.pus 7 (.pua 8 26 (.pua 9 26 (.pus 11 (.pus 12 (.pua 13 26 (.pua 14 26 (.pus 15 .leaf))))))))) (.sp 28 (.pua 5 26 (.pua 6 28 (.pua 7 26 (.pua 8 28 (.pua 9 26 (.pua 10 26 .leaf)))))) (.sp 29 (.pus 5 (.pus 6 .leaf)) (.sp 30 (.pua 5 26 (.pua 6 26 (.pua 7 30 (.pua 8 26 (.pua 9 30 .leaf))))) (.sp 31 (.pus 5 (.pus 6 .leaf)) (.pus 6 (.pus 7 (.pus 8 (.pus 9 .leaf))))))))))) (.cons (.sp 28 (.pus 4 (.pus 5 (.pus 6 .leaf))) (.sp 29 (.pus 4 (.pua 5 27 (.pua 6 29 (.pua 7 27 (.pua 8 29 (.pus 9 (.pua 10 27 .leaf))))))) (.pus 9 (.pus 13 (.pus 14 (.pus 18 (.pus 19 (.pus 21 (.pus 22 (.pus 23 .leaf)))))))))) (.cons (.pus 4 (.pus 2 (.sp 29 (.pus 5 (.pus 6 (.pus 7 (.pua 8 28 (.pua 9 28 (.pus 10 .leaf)))))) (.sp 30 (.pua 5 28 (.pua 6 28 (.pua 7 30 (.pua 8 28 (.pua 9 30 .leaf))))) (.sp 31 (.pus 5 (.pus 6 .leaf)) (.pus 5 (.pus 7 (.pus 9 (.pus 10 .leaf))))))))) (.cons (.pus 4 (.pus 9 (.pus 14 (.pus 19 (.pus 20 (.pus 22 (.pus 24 (.pus 30 .leaf)))))))) (.cons (.pus 1 (.pus 3 (.sp 31 (.pus 5 (.pus 6 (.pus 7 (.pua 8 30 .leaf)))) (.pus 5 (.pus 6 (.pus 8 (.pus 10 .leaf))))))) (.cons (.pus 3 (.pus 8 (.pus 13 (.pus 14 (.pus 15 (.pus 16 .leaf)))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 (.pus 7 .leaf))))) (.cons (.pus 4 (.pus 5 (.pus 7 (.pus 9 (.pus 10 .leaf))))) (.cons (.pus 3 (.pus 5 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))))))

private theorem class_763_ok :
    checkClassRefuted (getClassList 763) specs_763 gt_763 = true := by
  decide +kernel

theorem class_763_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 763)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 763 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 763).length := by
    cases h : getClassList 763
    · simp [h] at hm
    · simp
  have hle : (getClassList 763).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 763) hpos hle specs_763 gt_763 class_763_ok

private def specs_669 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_669 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 12 (.pus 13 (.pus 14 (.pus 18 (.pus 19 (.pus 21 (.pus 23 .leaf))))))) (.cons (.pus 1 (.pus 11 (.pus 13 (.pus 14 (.pus 16 (.pus 17 (.pus 18 .leaf))))))) (.cons (.pus 4 (.pus 5 (.pus 8 (.pus 9 (.pus 11 (.pus 13 .leaf)))))) (.cons (.pus 1 (.pus 2 (.pus 3 (.pus 5 (.pus 6 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 4 (.pus 5 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))))

private theorem class_669_ok :
    checkClassRefuted (getClassList 669) specs_669 gt_669 = true := by
  decide +kernel

theorem class_669_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 669)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 669 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 669).length := by
    cases h : getClassList 669
    · simp [h] at hm
    · simp
  have hle : (getClassList 669).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 669) hpos hle specs_669 gt_669 class_669_ok

private def specs_538 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_538 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 2 (.pus 5 (.pus 6 (.pus 9 .leaf)))) (.cons (.pus 4 (.pus 6 .leaf)) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_538_ok :
    checkClassRefuted (getClassList 538) specs_538 gt_538 = true := by
  decide +kernel

theorem class_538_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 538)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 538 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 538).length := by
    cases h : getClassList 538
    · simp [h] at hm
    · simp
  have hle : (getClassList 538).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 538) hpos hle specs_538 gt_538 class_538_ok

private def specs_276 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_276 : GTree := (.bc 1 [15, 16, 17, 18, 19, 20, 21, 22, 3, 4, 5, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_276_ok :
    checkClassRefuted (getClassList 276) specs_276 gt_276 = true := by
  decide +kernel

theorem class_276_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 276)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 276 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 276).length := by
    cases h : getClassList 276
    · simp [h] at hm
    · simp
  have hle : (getClassList 276).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 276) hpos hle specs_276 gt_276 class_276_ok

private def specs_152 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_152 : GTree := (.pus 4 .leaf)

private theorem class_152_ok :
    checkClassRefuted (getClassList 152) specs_152 gt_152 = true := by
  decide +kernel

theorem class_152_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 152)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 152 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 152).length := by
    cases h : getClassList 152
    · simp [h] at hm
    · simp
  have hle : (getClassList 152).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 152) hpos hle specs_152 gt_152 class_152_ok

private def specs_103 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_103 : GTree := .leaf

private theorem class_103_ok :
    checkClassRefuted (getClassList 103) specs_103 gt_103 = true := by
  decide +kernel

theorem class_103_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 103)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 103 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 103).length := by
    cases h : getClassList 103
    · simp [h] at hm
    · simp
  have hle : (getClassList 103).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 103) hpos hle specs_103 gt_103 class_103_ok

end Erdos811.C7m10
