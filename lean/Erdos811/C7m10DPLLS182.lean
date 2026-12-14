import Erdos811.C7m10DPLLCore

namespace Erdos811.C7m10

private def specs_765 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_765 : GTree := (.bc 0 [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (.cons (.sp 26 (.pua 6 25 (.pus 7 (.pua 8 26 (.pua 9 25 (.pua 10 26 (.pua 12 25 (.pua 13 25 (.pua 14 26 .leaf)))))))) (.sp 27 (.pus 3 (.pus 4 (.pua 6 25 (.pua 7 27 (.pus 8 (.pua 9 25 (.pua 10 27 (.pus 11 (.pua 12 25 .leaf))))))))) (.pus 3 (.pus 4 (.pus 10 (.sp 28 (.pua 5 25 (.pua 7 25 (.pua 8 25 (.pua 9 28 (.pua 11 25 (.pus 12 .leaf)))))) (.sp 29 (.pua 5 25 (.pua 7 25 (.pua 8 25 (.pus 9 (.pua 11 25 .leaf))))) (.pus 14 (.pus 15 (.pus 16 (.pus 19 (.pus 20 .leaf)))))))))))) (.cons (.sp 27 (.pus 6 (.pua 7 27 (.pua 8 26 (.pua 9 26 (.pua 10 26 (.pus 12 (.pus 13 (.pua 14 26 .leaf)))))))) (.sp 28 (.pua 5 26 (.pua 6 28 (.pua 7 26 (.pua 8 26 (.pua 9 28 (.pua 10 26 (.pua 11 26 .leaf))))))) (.sp 29 (.pus 5 (.pus 6 .leaf)) (.sp 30 (.pus 5 (.pus 6 .leaf)) (.pus 12 (.pus 13 (.pus 15 (.pus 16 (.pus 18 .leaf))))))))) (.cons (.pus 9 (.pus 15 (.pus 16 (.pus 20 (.pus 24 (.pus 28 (.pus 31 (.pus 33 (.pus 34 (.pus 3 .leaf)))))))))) (.cons (.sp 29 (.pus 2 (.pus 4 (.pus 5 (.pua 7 29 (.pua 8 28 (.pua 9 28 (.pus 10 (.pus 11 .leaf)))))))) (.pus 4 (.pus 10 (.pus 11 (.pus 13 (.pus 17 (.pus 21 (.pus 23 (.pus 30 .leaf))))))))) (.cons (.pus 8 (.pus 10 (.pus 14 (.pus 16 (.pus 19 (.pus 23 (.pus 24 (.pus 31 (.pus 32 .leaf))))))))) (.cons (.pus 3 (.pus 8 (.pus 9 (.pus 14 (.pus 15 (.pus 16 (.pus 19 (.pus 20 .leaf)))))))) (.cons (.pus 1 (.pus 2 (.pus 7 (.pus 10 (.pus 11 (.pus 12 .leaf)))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 (.pus 7 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 5 (.pus 6 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 3 (.pus 5 .leaf)))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))))

private theorem class_765_ok :
    checkClassRefuted (getClassList 765) specs_765 gt_765 = true := by
  decide +kernel

theorem class_765_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 765)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 765 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 765).length := by
    cases h : getClassList 765
    · simp [h] at hm
    · simp
  have hle : (getClassList 765).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 765) hpos hle specs_765 gt_765 class_765_ok

private def specs_716 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_716 : GTree := (.bc 0 [22, 23, 24, 25, 26, 27, 28, 29, 30, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (.cons (.sp 23 (.pua 5 22 (.pua 6 23 (.pua 7 22 (.pua 9 22 (.pua 10 23 .leaf))))) (.pus 12 (.pus 13 (.pus 17 (.pus 20 (.pus 21 (.pus 24 .leaf))))))) (.cons (.pus 7 (.pus 9 (.pus 13 (.pus 15 (.pus 17 (.pus 19 (.pus 21 .leaf))))))) (.cons (.pus 2 (.pus 9 (.pus 11 (.pus 13 (.pus 15 (.pus 16 .leaf)))))) (.cons (.pus 1 (.pus 8 (.pus 12 (.pus 13 (.pus 14 .leaf))))) (.cons (.pus 6 (.pus 8 (.pus 10 (.pus 11 .leaf)))) (.cons (.pus 3 (.pus 7 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))))

private theorem class_716_ok :
    checkClassRefuted (getClassList 716) specs_716 gt_716 = true := by
  decide +kernel

theorem class_716_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 716)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 716 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 716).length := by
    cases h : getClassList 716
    · simp [h] at hm
    · simp
  have hle : (getClassList 716).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 716) hpos hle specs_716 gt_716 class_716_ok

private def specs_630 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_630 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 1 (.pus 4 (.pus 6 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 1 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 7 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_630_ok :
    checkClassRefuted (getClassList 630) specs_630 gt_630 = true := by
  decide +kernel

theorem class_630_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 630)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 630 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 630).length := by
    cases h : getClassList 630
    · simp [h] at hm
    · simp
  have hle : (getClassList 630).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 630) hpos hle specs_630 gt_630 class_630_ok

private def specs_537 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_537 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 3 (.pus 6 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_537_ok :
    checkClassRefuted (getClassList 537) specs_537 gt_537 = true := by
  decide +kernel

theorem class_537_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 537)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 537 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 537).length := by
    cases h : getClassList 537
    · simp [h] at hm
    · simp
  have hle : (getClassList 537).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 537) hpos hle specs_537 gt_537 class_537_ok

private def specs_269 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_269 : GTree := (.pus 7 (.pus 8 .leaf))

private theorem class_269_ok :
    checkClassRefuted (getClassList 269) specs_269 gt_269 = true := by
  decide +kernel

theorem class_269_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 269)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 269 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 269).length := by
    cases h : getClassList 269
    · simp [h] at hm
    · simp
  have hle : (getClassList 269).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 269) hpos hle specs_269 gt_269 class_269_ok

private def specs_9 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_9 : GTree := .leaf

private theorem class_9_ok :
    checkClassRefuted (getClassList 9) specs_9 gt_9 = true := by
  decide +kernel

theorem class_9_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 9)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 9 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 9).length := by
    cases h : getClassList 9
    · simp [h] at hm
    · simp
  have hle : (getClassList 9).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 9) hpos hle specs_9 gt_9 class_9_ok

end Erdos811.C7m10
