import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_804_3_1_ok :
    checkCutSlice (getClassList 804) apAnc_804 3 ((specs_804.drop 3).take 1) = true := by
  decide +kernel

private def specs_742 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_742 : GTree := (.bc 0 [24, 25, 26, 27, 28, 29, 30, 31, 32, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] (.cons (.pus 9 (.pus 10 (.pus 12 (.pus 13 (.pus 16 (.pus 17 .leaf)))))) (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 10 (.pus 11 (.pus 12 (.pus 13 .leaf))))))) (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 9 (.pus 11 (.pus 12 .leaf)))))) (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 10 (.pus 11 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 9 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 (.pus 7 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 5 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_742_ok :
    checkClassRefuted (getClassList 742) specs_742 gt_742 = true := by
  decide +kernel

theorem class_742_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 742)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 742 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 742).length := by
    cases h : getClassList 742
    · simp [h] at hm
    · simp
  have hle : (getClassList 742).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 742) hpos hle specs_742 gt_742 class_742_ok

private def specs_608 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_608 : GTree := (.bc 1 [20, 21, 22, 23, 24, 25, 26, 27, 6, 7, 8, 14, 15, 16, 17, 18, 19] (.cons (.pus 4 (.pus 5 (.pus 7 (.pus 8 (.pus 10 (.pus 11 .leaf)))))) (.cons (.pus 4 (.pus 5 (.pus 7 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_608_ok :
    checkClassRefuted (getClassList 608) specs_608 gt_608 = true := by
  decide +kernel

theorem class_608_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 608)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 608 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 608).length := by
    cases h : getClassList 608
    · simp [h] at hm
    · simp
  have hle : (getClassList 608).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 608) hpos hle specs_608 gt_608 class_608_ok

private def specs_455 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_455 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_455_ok :
    checkClassRefuted (getClassList 455) specs_455 gt_455 = true := by
  decide +kernel

theorem class_455_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 455)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 455 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 455).length := by
    cases h : getClassList 455
    · simp [h] at hm
    · simp
  have hle : (getClassList 455).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 455) hpos hle specs_455 gt_455 class_455_ok

private def specs_257 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_257 : GTree := (.pus 7 (.pus 8 .leaf))

private theorem class_257_ok :
    checkClassRefuted (getClassList 257) specs_257 gt_257 = true := by
  decide +kernel

theorem class_257_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 257)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 257 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 257).length := by
    cases h : getClassList 257
    · simp [h] at hm
    · simp
  have hle : (getClassList 257).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 257) hpos hle specs_257 gt_257 class_257_ok

private def specs_5 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_5 : GTree := .leaf

private theorem class_5_ok :
    checkClassRefuted (getClassList 5) specs_5 gt_5 = true := by
  decide +kernel

theorem class_5_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 5)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 5 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 5).length := by
    cases h : getClassList 5
    · simp [h] at hm
    · simp
  have hle : (getClassList 5).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 5) hpos hle specs_5 gt_5 class_5_ok

end Erdos811.C7m10
