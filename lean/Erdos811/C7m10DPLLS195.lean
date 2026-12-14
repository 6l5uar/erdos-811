import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

private def specs_770 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_770 : GTree := (.bc 0 [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (.cons (.pus 11 (.pus 12 (.sp 26 (.pus 3 (.pus 4 (.pua 6 25 (.pus 7 (.pua 8 25 (.pua 9 26 (.pua 10 25 (.pus 13 .leaf)))))))) (.sp 27 (.pus 4 (.pua 6 25 (.pua 7 27 (.pua 8 25 (.pus 9 (.pua 10 25 .leaf)))))) (.sp 28 (.pus 3 (.pus 4 (.pua 5 25 (.pua 7 25 (.pus 8 (.pua 9 25 (.pua 10 28 .leaf))))))) (.pus 4 (.pus 7 (.pus 32 (.pus 34 (.pus 3 (.pus 8 (.pus 9 .leaf)))))))))))) (.cons (.pus 12 (.pus 8 (.sp 27 (.pus 2 (.pus 4 (.pus 6 (.pua 7 27 (.pua 9 26 (.pua 10 26 (.pua 11 26 (.pus 13 .leaf)))))))) (.pus 2 (.pus 4 (.sp 28 (.pus 3 (.pua 5 26 (.pua 6 28 (.pua 7 26 (.pua 9 26 (.pua 10 28 .leaf)))))) (.pus 3 (.sp 29 .leaf (.pus 6 (.pus 7 (.pus 10 (.pus 11 .leaf)))))))))))) (.cons (.pus 10 (.pus 12 (.pus 16 (.pus 20 (.pus 24 (.pus 28 (.pus 31 (.pus 33 (.pus 34 (.pus 2 .leaf)))))))))) (.cons (.pus 11 (.pus 7 (.pus 1 (.pus 3 (.pus 4 (.pus 8 (.pus 9 (.pus 12 (.pus 13 (.pus 15 .leaf)))))))))) (.cons (.pus 9 (.pus 11 (.pus 15 (.pus 19 (.pus 23 (.pus 31 (.pus 32 (.pus 34 .leaf)))))))) (.cons (.pus 9 (.pus 10 (.pus 11 (.pus 12 (.pus 15 (.pus 16 (.pus 17 .leaf))))))) (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 (.pus 11 (.pus 12 .leaf)))))) (.cons (.pus 2 (.pus 4 (.pus 5 (.pus 6 (.pus 7 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_770_ok :
    checkClassRefuted (getClassList 770) specs_770 gt_770 = true := by
  decide +kernel

theorem class_770_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 770)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 770 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 770).length := by
    cases h : getClassList 770
    · simp [h] at hm
    · simp
  have hle : (getClassList 770).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 770) hpos hle specs_770 gt_770 class_770_ok

theorem cutslice_792_3_1_ok :
    checkCutSlice (getClassList 792) apAnc_792 3 ((specs_792.drop 3).take 1) = true := by
  decide +kernel

private def specs_682 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_682 : GTree := (.bc 0 [22, 23, 24, 25, 26, 27, 28, 29, 14, 15, 16, 17, 18, 19, 20, 21] (.cons (.pus 3 (.pus 4 (.pus 9 (.pus 10 (.pus 11 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 10 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 8 .leaf)))) (.cons .leaf (.cons (.pus 3 .leaf) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_682_ok :
    checkClassRefuted (getClassList 682) specs_682 gt_682 = true := by
  decide +kernel

theorem class_682_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 682)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 682 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 682).length := by
    cases h : getClassList 682
    · simp [h] at hm
    · simp
  have hle : (getClassList 682).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 682) hpos hle specs_682 gt_682 class_682_ok

private def specs_489 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_489 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 2 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_489_ok :
    checkClassRefuted (getClassList 489) specs_489 gt_489 = true := by
  decide +kernel

theorem class_489_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 489)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 489 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 489).length := by
    cases h : getClassList 489
    · simp [h] at hm
    · simp
  have hle : (getClassList 489).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 489) hpos hle specs_489 gt_489 class_489_ok

private def specs_311 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_311 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 11, 12, 13, 14] (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))

private theorem class_311_ok :
    checkClassRefuted (getClassList 311) specs_311 gt_311 = true := by
  decide +kernel

theorem class_311_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 311)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 311 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 311).length := by
    cases h : getClassList 311
    · simp [h] at hm
    · simp
  have hle : (getClassList 311).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 311) hpos hle specs_311 gt_311 class_311_ok

end Erdos811.C7m10
