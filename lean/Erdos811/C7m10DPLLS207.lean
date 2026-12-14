import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_779 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_779 : GTree := (.bc 0 [28, 29, 30, 31, 32, 33, 34, 35, 36, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] (.cons (.pus 3 (.pus 4 (.pus 11 (.pus 12 (.pus 14 (.pus 15 (.pus 16 (.pus 17 (.pus 20 (.pus 21 .leaf)))))))))) (.cons (.pus 10 (.pus 12 (.pus 13 (.pus 15 (.pus 16 (.pus 17 (.pus 19 .leaf))))))) (.cons (.pus 3 (.pus 4 (.pus 10 (.pus 11 (.pus 13 (.pus 14 (.pus 16 (.pus 17 .leaf)))))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 8 (.pus 9 (.pus 12 (.pus 13 (.pus 14 (.pus 15 .leaf))))))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 8 (.pus 9 (.pus 11 (.pus 13 (.pus 14 (.pus 15 .leaf))))))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 7 (.pus 9 (.pus 10 (.pus 11 .leaf))))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 7 (.pus 9 (.pus 10 .leaf)))))) (.cons (.pus 9 (.pus 11 (.pus 13 (.pus 14 (.pus 15 (.pus 17 (.pus 18 (.pus 19 .leaf)))))))) (.cons (.pus 2 (.pus 5 (.pus 6 (.pus 7 (.pus 8 (.pus 9 (.pus 10 .leaf))))))) (.cons (.pus 3 .leaf) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 .leaf) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_779_ok :
    checkClassRefuted (getClassList 779) specs_779 gt_779 = true := by
  decide +kernel

theorem class_779_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 779)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 779 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 779).length := by
    cases h : getClassList 779
    · simp [h] at hm
    · simp
  have hle : (getClassList 779).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 779) hpos hle specs_779 gt_779 class_779_ok

private def specs_753 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_753 : GTree := (.bc 0 [25, 26, 27, 28, 29, 30, 31, 32, 33, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (.cons (.pus 11 (.pus 15 (.pus 19 (.pus 22 (.pus 24 (.pus 31 (.pus 32 (.pus 33 (.pus 2 .leaf))))))))) (.cons (.pus 9 (.pus 23 (.pus 29 (.pus 33 (.pus 7 (.pus 11 (.pus 13 .leaf))))))) (.cons (.pus 2 (.pus 8 (.pus 10 (.pus 14 (.pus 18 (.pus 19 (.pus 21 .leaf))))))) (.cons (.pus 4 (.pus 11 (.pus 15 (.pus 19 (.pus 22 (.pus 23 (.pus 24 .leaf))))))) (.cons (.pus 2 (.pus 4 (.pus 10 (.pus 11 (.pus 14 (.pus 15 .leaf)))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 (.pus 8 (.pus 9 .leaf)))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 (.pus 7 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 (.pus 6 .leaf))))) (.cons (.pus 5 (.pus 6 (.pus 7 (.pus 8 .leaf)))) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_753_ok :
    checkClassRefuted (getClassList 753) specs_753 gt_753 = true := by
  decide +kernel

theorem class_753_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 753)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 753 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 753).length := by
    cases h : getClassList 753
    · simp [h] at hm
    · simp
  have hle : (getClassList 753).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 753) hpos hle specs_753 gt_753 class_753_ok

private def specs_639 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_639 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 5 (.pus 6 (.pus 7 (.pus 10 (.pus 11 (.pus 12 (.pus 13 .leaf))))))) (.cons (.pus 5 (.pus 8 (.pus 9 (.pus 10 (.pus 11 (.pus 12 .leaf)))))) (.cons (.pus 3 (.pus 5 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 4 (.pus 5 (.pus 6 (.pus 8 .leaf)))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_639_ok :
    checkClassRefuted (getClassList 639) specs_639 gt_639 = true := by
  decide +kernel

theorem class_639_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 639)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 639 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 639).length := by
    cases h : getClassList 639
    · simp [h] at hm
    · simp
  have hle : (getClassList 639).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 639) hpos hle specs_639 gt_639 class_639_ok

private def specs_431 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_431 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 1 (.pus 5 (.pus 6 (.pus 8 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_431_ok :
    checkClassRefuted (getClassList 431) specs_431 gt_431 = true := by
  decide +kernel

theorem class_431_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 431)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 431 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 431).length := by
    cases h : getClassList 431
    · simp [h] at hm
    · simp
  have hle : (getClassList 431).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 431) hpos hle specs_431 gt_431 class_431_ok

private def specs_440 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_440 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 5, 6, 7, 8, 14, 15, 16, 17] (.cons (.pus 3 (.pus 4 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_440_ok :
    checkClassRefuted (getClassList 440) specs_440 gt_440 = true := by
  decide +kernel

theorem class_440_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 440)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 440 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 440).length := by
    cases h : getClassList 440
    · simp [h] at hm
    · simp
  have hle : (getClassList 440).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 440) hpos hle specs_440 gt_440 class_440_ok

private def specs_183 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_183 : GTree := (.pus 5 .leaf)

private theorem class_183_ok :
    checkClassRefuted (getClassList 183) specs_183 gt_183 = true := by
  decide +kernel

theorem class_183_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 183)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 183 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 183).length := by
    cases h : getClassList 183
    · simp [h] at hm
    · simp
  have hle : (getClassList 183).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 183) hpos hle specs_183 gt_183 class_183_ok

end Erdos811.C7m10
