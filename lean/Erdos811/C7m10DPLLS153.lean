import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_760 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_760 : GTree := (.bc 0 [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (.cons (.sp 26 (.pua 6 25 (.pus 7 (.pua 8 25 (.pua 9 26 (.pua 12 25 (.pus 13 (.pua 14 25 (.pua 15 26 (.pus 16 (.pua 18 25 (.pua 19 26 (.pus 20 (.pus 21 .leaf))))))))))))) (.sp 27 (.pus 4 (.pua 6 25 (.pua 7 27 (.pua 8 25 (.pua 9 27 (.pus 10 (.pua 12 25 (.pua 13 27 (.pua 14 25 (.pua 15 27 (.pus 16 .leaf))))))))))) (.sp 28 (.pua 5 25 (.pua 7 25 (.pus 8 (.pua 10 28 (.pua 11 25 (.pua 13 25 (.pus 14 (.pus 15 (.pua 16 28 (.pua 17 25 (.pus 19 (.pua 20 28 .leaf)))))))))))) (.sp 29 (.pus 3 (.pua 5 25 (.pua 7 25 (.pua 8 29 (.pus 9 (.pua 10 29 (.pua 11 25 (.pua 13 25 (.pua 14 29 (.pus 15 .leaf)))))))))) (.sp 30 (.pus 1 (.pus 2 (.pus 4 (.pus 5 (.pua 6 25 .leaf))))) (.sp 31 (.pus 1 (.pus 2 (.pus 3 (.pua 5 25 (.pus 6 .leaf))))) (.sp 32 (.pus 1 (.pus 2 (.pus 4 (.pus 5 (.pua 6 25 .leaf))))) (.sp 33 (.pus 1 (.pus 2 (.pus 3 (.pua 5 25 (.pus 6 .leaf))))) (.pus 3 (.pus 4 (.pus 9 (.pus 10 (.pus 13 (.pus 14 .leaf)))))))))))))) (.cons (.pus 14 (.pus 8 (.pus 10 (.pus 16 (.pus 20 (.pus 24 (.pus 29 (.pus 31 (.pus 33 (.pus 34 (.pus 2 (.pus 3 (.pus 4 .leaf))))))))))))) (.cons (.pus 10 (.pus 16 (.pus 20 (.pus 24 (.pus 4 (.pus 14 (.pus 28 (.pus 31 (.pus 33 (.pus 34 (.pus 1 .leaf))))))))))) (.cons (.pus 13 (.pus 7 (.pus 9 (.pus 14 (.pus 15 (.pus 19 (.pus 20 (.pus 23 (.pus 24 (.pus 29 (.pus 30 .leaf))))))))))) (.cons (.pus 9 (.pus 15 (.pus 19 (.pus 23 (.pus 3 (.pus 7 (.pus 10 (.pus 11 (.pus 12 .leaf))))))))) (.cons (.pus 4 (.pus 14 (.pus 6 (.pus 8 (.pus 10 (.pus 11 (.pus 12 (.pus 13 .leaf)))))))) (.cons (.pus 3 (.pus 13 (.pus 14 (.pus 5 (.pus 6 (.pus 7 (.pus 8 .leaf))))))) (.cons (.pus 4 (.pus 8 (.pus 10 (.pus 11 (.pus 12 (.pus 13 .leaf)))))) (.cons (.pus 3 (.pus 7 (.pus 8 (.pus 9 (.pus 11 .leaf))))) (.cons (.pus 2 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 3 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))))

private theorem class_760_ok :
    checkClassRefuted (getClassList 760) specs_760 gt_760 = true := by
  decide +kernel

theorem class_760_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 760)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 760 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 760).length := by
    cases h : getClassList 760
    · simp [h] at hm
    · simp
  have hle : (getClassList 760).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 760) hpos hle specs_760 gt_760 class_760_ok

private def specs_754 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_754 : GTree := (.bc 0 [25, 26, 27, 28, 29, 30, 31, 32, 33] (.cons (.pus 13 .leaf) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 8 (.pus 10 (.pus 12 .leaf)))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 7 (.pus 9 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf)))))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 (.pus 7 .leaf))))) (.cons (.pus 1 .leaf) (.cons (.pus 1 (.pus 2 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) .nil))))))))))

private theorem class_754_ok :
    checkClassRefuted (getClassList 754) specs_754 gt_754 = true := by
  decide +kernel

theorem class_754_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 754)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 754 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 754).length := by
    cases h : getClassList 754
    · simp [h] at hm
    · simp
  have hle : (getClassList 754).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 754) hpos hle specs_754 gt_754 class_754_ok

private def specs_573 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_573 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 7 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_573_ok :
    checkClassRefuted (getClassList 573) specs_573 gt_573 = true := by
  decide +kernel

theorem class_573_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 573)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 573 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 573).length := by
    cases h : getClassList 573
    · simp [h] at hm
    · simp
  have hle : (getClassList 573).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 573) hpos hle specs_573 gt_573 class_573_ok

private def specs_275 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_275 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_275_ok :
    checkClassRefuted (getClassList 275) specs_275 gt_275 = true := by
  decide +kernel

theorem class_275_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 275)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 275 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 275).length := by
    cases h : getClassList 275
    · simp [h] at hm
    · simp
  have hle : (getClassList 275).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 275) hpos hle specs_275 gt_275 class_275_ok

private def specs_150 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_150 : GTree := (.pus 4 .leaf)

private theorem class_150_ok :
    checkClassRefuted (getClassList 150) specs_150 gt_150 = true := by
  decide +kernel

theorem class_150_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 150)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 150 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 150).length := by
    cases h : getClassList 150
    · simp [h] at hm
    · simp
  have hle : (getClassList 150).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 150) hpos hle specs_150 gt_150 class_150_ok

private def specs_93 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_93 : GTree := .leaf

private theorem class_93_ok :
    checkClassRefuted (getClassList 93) specs_93 gt_93 = true := by
  decide +kernel

theorem class_93_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 93)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 93 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 93).length := by
    cases h : getClassList 93
    · simp [h] at hm
    · simp
  have hle : (getClassList 93).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 93) hpos hle specs_93 gt_93 class_93_ok

end Erdos811.C7m10
