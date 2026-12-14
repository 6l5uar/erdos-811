import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_801_2_1_ok :
    checkCutSlice (getClassList 801) apAnc_801 2 ((specs_801.drop 2).take 1) = true := by
  decide +kernel

private def specs_708 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_708 : GTree := (.bc 0 [22, 23, 24, 25, 26, 27, 28, 29, 30, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (.cons (.pus 9 (.pus 10 (.pus 13 (.pus 14 (.pus 16 (.pus 17 (.pus 20 (.pus 21 (.pus 26 .leaf))))))))) (.cons (.pus 6 (.pus 7 (.pus 9 (.pus 10 (.pus 13 (.pus 14 (.pus 16 .leaf))))))) (.cons (.pus 4 (.pus 9 (.pus 10 (.pus 12 (.pus 13 (.pus 14 (.pus 16 .leaf))))))) (.cons (.pus 4 (.pus 8 (.pus 9 (.pus 10 (.pus 12 (.pus 13 (.pus 14 .leaf))))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 7 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 5 (.pus 6 (.pus 7 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_708_ok :
    checkClassRefuted (getClassList 708) specs_708 gt_708 = true := by
  decide +kernel

theorem class_708_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 708)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 708 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 708).length := by
    cases h : getClassList 708
    · simp [h] at hm
    · simp
  have hle : (getClassList 708).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 708) hpos hle specs_708 gt_708 class_708_ok

private def specs_627 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_627 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 5 (.pus 7 (.pus 8 .leaf)))))) (.cons (.pus 4 (.pus 6 .leaf)) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 5 .leaf)))) (.cons (.pus 1 .leaf) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_627_ok :
    checkClassRefuted (getClassList 627) specs_627 gt_627 = true := by
  decide +kernel

theorem class_627_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 627)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 627 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 627).length := by
    cases h : getClassList 627
    · simp [h] at hm
    · simp
  have hle : (getClassList 627).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 627) hpos hle specs_627 gt_627 class_627_ok

private def specs_512 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_512 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 25, 5, 6, 7, 8, 9, 16, 17] (.cons (.pus 3 (.pus 4 (.pus 6 .leaf))) (.cons .leaf (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_512_ok :
    checkClassRefuted (getClassList 512) specs_512 gt_512 = true := by
  decide +kernel

theorem class_512_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 512)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 512 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 512).length := by
    cases h : getClassList 512
    · simp [h] at hm
    · simp
  have hle : (getClassList 512).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 512) hpos hle specs_512 gt_512 class_512_ok

private def specs_288 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_288 : GTree := (.pus 16 (.pus 17 .leaf))

private theorem class_288_ok :
    checkClassRefuted (getClassList 288) specs_288 gt_288 = true := by
  decide +kernel

theorem class_288_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 288)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 288 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 288).length := by
    cases h : getClassList 288
    · simp [h] at hm
    · simp
  have hle : (getClassList 288).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 288) hpos hle specs_288 gt_288 class_288_ok

private def specs_15 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_15 : GTree := .leaf

private theorem class_15_ok :
    checkClassRefuted (getClassList 15) specs_15 gt_15 = true := by
  decide +kernel

theorem class_15_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 15)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 15 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 15).length := by
    cases h : getClassList 15
    · simp [h] at hm
    · simp
  have hle : (getClassList 15).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 15) hpos hle specs_15 gt_15 class_15_ok

end Erdos811.C7m10
