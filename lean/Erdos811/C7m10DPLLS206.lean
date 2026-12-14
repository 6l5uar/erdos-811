import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_774 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_774 : GTree := (.bc 0 [26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] (.cons (.pus 12 (.pus 13 (.pus 17 (.pus 21 (.pus 25 (.pus 32 (.pus 33 (.pus 34 (.pus 35 (.pus 3 (.pus 4 .leaf))))))))))) (.cons (.pus 10 (.pus 12 (.pus 30 (.pus 34 (.pus 35 (.pus 8 (.pus 13 (.pus 15 .leaf)))))))) (.cons (.pus 3 (.pus 4 (.pus 9 (.pus 11 (.pus 12 (.pus 16 (.pus 20 (.pus 21 (.pus 23 .leaf))))))))) (.cons (.pus 2 (.pus 12 (.pus 13 (.pus 17 (.pus 21 (.pus 24 (.pus 25 (.pus 32 .leaf)))))))) (.cons (.pus 11 (.pus 13 (.pus 16 (.pus 17 (.pus 20 (.pus 21 (.pus 24 (.pus 25 .leaf)))))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 (.pus 10 (.pus 12 (.pus 13 (.pus 14 .leaf)))))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 (.pus 7 (.pus 8 (.pus 9 .leaf))))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 (.pus 7 (.pus 8 .leaf)))))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 5 (.pus 6 (.pus 7 .leaf)))))) (.cons (.pus 7 (.pus 8 (.pus 9 (.pus 10 (.pus 11 .leaf))))) (.cons (.pus 3 .leaf) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_774_ok :
    checkClassRefuted (getClassList 774) specs_774 gt_774 = true := by
  decide +kernel

theorem class_774_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 774)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 774 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 774).length := by
    cases h : getClassList 774
    · simp [h] at hm
    · simp
  have hle : (getClassList 774).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 774) hpos hle specs_774 gt_774 class_774_ok

private def specs_739 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_739 : GTree := (.bc 1 [24, 25, 26, 27, 28, 29, 30, 31, 32, 5, 6, 7, 8, 9, 16, 17, 18, 19, 20, 21, 22, 23] (.cons (.pus 3 (.pus 4 (.pus 13 (.pus 14 (.pus 15 (.pus 18 (.pus 19 (.pus 22 (.pus 23 (.pus 25 .leaf)))))))))) (.cons (.pus 11 (.pus 12 (.pus 14 (.pus 15 (.pus 17 (.pus 18 (.pus 19 .leaf))))))) (.cons (.pus 8 (.pus 9 (.pus 14 (.pus 15 (.pus 18 (.pus 19 (.pus 22 (.pus 23 .leaf)))))))) (.cons (.pus 2 (.pus 4 (.pus 5 (.pus 7 (.pus 9 (.pus 10 (.pus 12 .leaf))))))) (.cons (.pus 4 (.pus 7 (.pus 9 (.pus 10 (.pus 13 (.pus 14 (.pus 15 .leaf))))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 (.pus 8 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 5 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 3 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_739_ok :
    checkClassRefuted (getClassList 739) specs_739 gt_739 = true := by
  decide +kernel

theorem class_739_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 739)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 739 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 739).length := by
    cases h : getClassList 739
    · simp [h] at hm
    · simp
  have hle : (getClassList 739).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 739) hpos hle specs_739 gt_739 class_739_ok

private def specs_698 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_698 : GTree := (.bc 0 [22, 23, 24, 25, 26, 27, 28, 29, 14, 15, 16, 17, 18, 19, 20, 21] (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 11 (.pus 12 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 5 (.pus 6 (.pus 8 (.pus 9 (.pus 10 .leaf))))))) (.cons (.pus 3 (.pus 4 (.pus 5 (.pus 6 (.pus 9 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_698_ok :
    checkClassRefuted (getClassList 698) specs_698 gt_698 = true := by
  decide +kernel

theorem class_698_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 698)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 698 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 698).length := by
    cases h : getClassList 698
    · simp [h] at hm
    · simp
  have hle : (getClassList 698).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 698) hpos hle specs_698 gt_698 class_698_ok

private def specs_436 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_436 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 5 (.pus 6 (.pus 9 (.pus 10 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_436_ok :
    checkClassRefuted (getClassList 436) specs_436 gt_436 = true := by
  decide +kernel

theorem class_436_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 436)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 436 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 436).length := by
    cases h : getClassList 436
    · simp [h] at hm
    · simp
  have hle : (getClassList 436).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 436) hpos hle specs_436 gt_436 class_436_ok

private def specs_259 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_259 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_259_ok :
    checkClassRefuted (getClassList 259) specs_259 gt_259 = true := by
  decide +kernel

theorem class_259_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 259)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 259 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 259).length := by
    cases h : getClassList 259
    · simp [h] at hm
    · simp
  have hle : (getClassList 259).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 259) hpos hle specs_259 gt_259 class_259_ok

private def specs_158 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_158 : GTree := (.pus 5 .leaf)

private theorem class_158_ok :
    checkClassRefuted (getClassList 158) specs_158 gt_158 = true := by
  decide +kernel

theorem class_158_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 158)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 158 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 158).length := by
    cases h : getClassList 158
    · simp [h] at hm
    · simp
  have hle : (getClassList 158).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 158) hpos hle specs_158 gt_158 class_158_ok

private def specs_110 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_110 : GTree := .leaf

private theorem class_110_ok :
    checkClassRefuted (getClassList 110) specs_110 gt_110 = true := by
  decide +kernel

theorem class_110_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 110)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 110 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 110).length := by
    cases h : getClassList 110
    · simp [h] at hm
    · simp
  have hle : (getClassList 110).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 110) hpos hle specs_110 gt_110 class_110_ok

end Erdos811.C7m10
