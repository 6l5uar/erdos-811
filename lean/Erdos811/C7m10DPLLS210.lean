import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_752 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_752 : GTree := (.bc 0 [25, 26, 27, 28, 29, 30, 31, 32, 33, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (.cons (.sp 26 (.pua 8 25 (.pus 9 (.pua 10 25 (.pua 11 26 (.pua 12 25 (.pua 14 25 (.pua 15 26 (.pua 16 25 .leaf)))))))) (.sp 27 (.pua 8 25 (.pua 9 27 (.pua 10 25 (.pus 11 (.pua 12 25 (.pus 13 (.pua 14 25 .leaf))))))) (.pus 22 (.sp 28 (.pus 2 (.pua 7 25 (.pua 9 25 (.pus 10 (.pua 11 25 (.pua 12 28 .leaf)))))) (.pus 9 (.pus 10 (.pus 11 (.pus 12 (.pus 13 .leaf))))))))) (.cons (.pus 10 (.pus 18 (.pus 22 (.pus 29 (.pus 4 (.pus 6 (.pus 8 (.pus 9 (.pus 12 (.pus 13 .leaf)))))))))) (.cons (.pus 4 (.pus 6 (.pus 12 (.pus 16 (.pus 22 (.pus 28 (.pus 31 (.pus 33 (.pus 1 .leaf))))))))) (.cons (.pus 3 (.pus 5 (.pus 9 (.pus 10 (.pus 13 (.pus 17 (.pus 18 (.pus 19 .leaf)))))))) (.cons (.pus 3 (.pus 5 (.pus 11 (.pus 12 (.pus 13 (.pus 15 (.pus 16 .leaf))))))) (.cons (.pus 4 (.pus 5 (.pus 6 (.pus 7 (.pus 8 (.pus 10 (.pus 11 .leaf))))))) (.cons (.pus 3 (.pus 5 (.pus 6 (.pus 7 (.pus 8 (.pus 9 .leaf)))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 5 (.pus 7 .leaf)))) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_752_ok :
    checkClassRefuted (getClassList 752) specs_752 gt_752 = true := by
  decide +kernel

theorem class_752_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 752)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 752 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 752).length := by
    cases h : getClassList 752
    · simp [h] at hm
    · simp
  have hle : (getClassList 752).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 752) hpos hle specs_752 gt_752 class_752_ok

private def specs_736 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_736 : GTree := (.bc 0 [24, 25, 26, 27, 28, 29, 30, 31, 32, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] (.cons (.pus 11 (.pus 16 (.pus 19 (.pus 22 (.pus 23 (.pus 29 (.pus 30 (.pus 31 (.pus 32 (.pus 1 .leaf)))))))))) (.cons (.pus 8 (.pus 9 (.pus 23 (.pus 28 (.pus 30 (.pus 2 (.pus 4 (.pus 7 (.pus 11 .leaf))))))))) (.cons (.pus 5 (.pus 15 (.pus 23 (.pus 4 (.pus 7 (.pus 9 (.pus 10 (.pus 11 (.pus 12 .leaf))))))))) (.cons (.pus 3 (.pus 8 (.pus 11 (.pus 14 (.pus 16 (.pus 19 (.pus 22 (.pus 23 .leaf)))))))) (.cons (.pus 3 (.pus 5 (.pus 10 (.pus 11 (.pus 12 (.pus 14 (.pus 15 .leaf))))))) (.cons (.pus 4 (.pus 6 (.pus 7 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 3 (.pus 5 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 3 (.pus 4 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_736_ok :
    checkClassRefuted (getClassList 736) specs_736 gt_736 = true := by
  decide +kernel

theorem class_736_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 736)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 736 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 736).length := by
    cases h : getClassList 736
    · simp [h] at hm
    · simp
  have hle : (getClassList 736).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 736) hpos hle specs_736 gt_736 class_736_ok

private def specs_670 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_670 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 2 (.pus 10 (.pus 12 (.pus 13 (.pus 14 (.pus 16 .leaf)))))) (.cons (.pus 1 (.pus 8 (.pus 10 (.pus 11 (.pus 13 .leaf))))) (.cons (.pus 2 (.pus 5 (.pus 6 (.pus 7 (.pus 9 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 6 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 3 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_670_ok :
    checkClassRefuted (getClassList 670) specs_670 gt_670 = true := by
  decide +kernel

theorem class_670_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 670)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 670 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 670).length := by
    cases h : getClassList 670
    · simp [h] at hm
    · simp
  have hle : (getClassList 670).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 670) hpos hle specs_670 gt_670 class_670_ok

private def specs_587 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_587 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 5 (.pus 7 .leaf))))) (.cons (.pus 4 .leaf) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_587_ok :
    checkClassRefuted (getClassList 587) specs_587 gt_587 = true := by
  decide +kernel

theorem class_587_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 587)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 587 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 587).length := by
    cases h : getClassList 587
    · simp [h] at hm
    · simp
  have hle : (getClassList 587).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 587) hpos hle specs_587 gt_587 class_587_ok

private def specs_425 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_425 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 7, 8, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 4 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_425_ok :
    checkClassRefuted (getClassList 425) specs_425 gt_425 = true := by
  decide +kernel

theorem class_425_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 425)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 425 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 425).length := by
    cases h : getClassList 425
    · simp [h] at hm
    · simp
  have hle : (getClassList 425).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 425) hpos hle specs_425 gt_425 class_425_ok

private def specs_173 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_173 : GTree := (.pus 5 .leaf)

private theorem class_173_ok :
    checkClassRefuted (getClassList 173) specs_173 gt_173 = true := by
  decide +kernel

theorem class_173_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 173)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 173 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 173).length := by
    cases h : getClassList 173
    · simp [h] at hm
    · simp
  have hle : (getClassList 173).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 173) hpos hle specs_173 gt_173 class_173_ok

private def specs_126 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_126 : GTree := .leaf

private theorem class_126_ok :
    checkClassRefuted (getClassList 126) specs_126 gt_126 = true := by
  decide +kernel

theorem class_126_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 126)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 126 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 126).length := by
    cases h : getClassList 126
    · simp [h] at hm
    · simp
  have hle : (getClassList 126).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 126) hpos hle specs_126 gt_126 class_126_ok

end Erdos811.C7m10
