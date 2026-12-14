import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_781 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_781 : GTree := (.bc 0 [27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] (.cons (.sp 28 (.pus 4 (.pua 8 27 (.pua 9 28 (.pus 10 (.pua 11 28 (.pua 12 27 (.pua 14 27 (.pua 15 28 (.pua 16 27 .leaf))))))))) (.pus 18 (.pus 2 (.pus 4 (.sp 29 (.pua 8 27 (.pus 9 (.pua 10 29 (.pus 11 (.pua 12 27 (.pus 13 .leaf)))))) (.sp 30 (.pua 7 27 (.pua 9 30 (.pus 10 (.pua 11 27 (.pus 12 (.pua 13 27 .leaf)))))) (.pus 10 (.sp 31 (.pua 7 27 (.pus 9 (.pua 11 27 (.pua 12 31 .leaf)))) (.pus 9 (.pus 15 (.pus 16 (.pus 17 .leaf)))))))))))) (.cons (.sp 29 (.pus 3 (.pus 4 (.pus 8 (.pua 9 28 (.pua 10 29 (.pua 11 28 (.pua 12 29 (.pus 14 (.pua 15 28 (.pua 16 28 .leaf)))))))))) (.pus 18 (.pus 12 (.pus 17 (.pus 22 (.pus 26 (.pus 31 (.pus 34 (.pus 35 (.pus 36 (.pus 3 .leaf))))))))))) (.cons (.pus 16 (.pus 18 (.pus 3 (.pus 4 (.pus 8 (.pus 30 (.pus 32 (.pus 2 (.pus 9 (.pus 11 (.pus 12 .leaf))))))))))) (.cons (.sp 31 (.pus 7 (.pus 8 (.pua 9 30 (.pua 10 31 (.pua 11 30 (.pua 12 31 .leaf)))))) (.sp 32 (.pua 7 30 (.pua 8 30 (.pua 9 30 (.pua 10 30 (.pua 11 32 (.pua 12 30 .leaf)))))) (.pus 10 (.pus 17 (.pus 18 (.pus 19 (.pus 22 .leaf))))))) (.cons (.sp 32 (.pus 7 (.pus 8 .leaf)) (.pus 2 (.pus 4 (.pus 11 (.pus 15 (.pus 16 (.pus 18 (.pus 19 .leaf)))))))) (.cons (.pus 1 (.pus 10 (.pus 17 (.pus 3 (.pus 5 (.pus 6 (.pus 12 (.pus 13 (.pus 14 .leaf))))))))) (.cons (.pus 8 (.pus 14 (.pus 20 (.pus 24 (.pus 1 (.pus 3 (.pus 4 (.pus 5 (.pus 6 .leaf))))))))) (.cons (.pus 1 (.pus 5 (.pus 6 (.pus 9 (.pus 11 (.pus 14 (.pus 15 (.pus 16 .leaf)))))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 (.pus 7 (.pus 8 .leaf)))))) (.cons (.pus 1 (.pus 14 (.pus 16 (.pus 19 (.pus 20 (.pus 23 .leaf)))))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 2 .leaf) (.cons (.pus 1 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))))

private theorem class_781_ok :
    checkClassRefuted (getClassList 781) specs_781 gt_781 = true := by
  decide +kernel

theorem class_781_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 781)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 781 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 781).length := by
    cases h : getClassList 781
    · simp [h] at hm
    · simp
  have hle : (getClassList 781).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 781) hpos hle specs_781 gt_781 class_781_ok

private def specs_726 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_726 : GTree := (.bc 0 [24, 25, 26, 27, 28, 29, 30, 31, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 10 (.pus 11 (.pus 13 (.pus 15 .leaf))))))) (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 9 (.pus 11 (.pus 12 .leaf)))))) (.cons (.pus 9 (.pus 10 (.pus 11 .leaf))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 (.pus 7 (.pus 9 .leaf)))))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 7 .leaf)))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_726_ok :
    checkClassRefuted (getClassList 726) specs_726 gt_726 = true := by
  decide +kernel

theorem class_726_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 726)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 726 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 726).length := by
    cases h : getClassList 726
    · simp [h] at hm
    · simp
  have hle : (getClassList 726).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 726) hpos hle specs_726 gt_726 class_726_ok

private def specs_582 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_582 : GTree := (.bc 1 [19, 20, 21, 22, 23, 24, 25, 26, 5, 6, 7, 8, 15, 16, 17, 18] (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 .leaf)))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_582_ok :
    checkClassRefuted (getClassList 582) specs_582 gt_582 = true := by
  decide +kernel

theorem class_582_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 582)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 582 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 582).length := by
    cases h : getClassList 582
    · simp [h] at hm
    · simp
  have hle : (getClassList 582).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 582) hpos hle specs_582 gt_582 class_582_ok

private def specs_272 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_272 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_272_ok :
    checkClassRefuted (getClassList 272) specs_272 gt_272 = true := by
  decide +kernel

theorem class_272_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 272)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 272 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 272).length := by
    cases h : getClassList 272
    · simp [h] at hm
    · simp
  have hle : (getClassList 272).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 272) hpos hle specs_272 gt_272 class_272_ok

private def specs_148 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_148 : GTree := (.pus 6 .leaf)

private theorem class_148_ok :
    checkClassRefuted (getClassList 148) specs_148 gt_148 = true := by
  decide +kernel

theorem class_148_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 148)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 148 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 148).length := by
    cases h : getClassList 148
    · simp [h] at hm
    · simp
  have hle : (getClassList 148).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 148) hpos hle specs_148 gt_148 class_148_ok

private def specs_84 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_84 : GTree := .leaf

private theorem class_84_ok :
    checkClassRefuted (getClassList 84) specs_84 gt_84 = true := by
  decide +kernel

theorem class_84_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 84)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 84 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 84).length := by
    cases h : getClassList 84
    · simp [h] at hm
    · simp
  have hle : (getClassList 84).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 84) hpos hle specs_84 gt_84 class_84_ok

end Erdos811.C7m10
