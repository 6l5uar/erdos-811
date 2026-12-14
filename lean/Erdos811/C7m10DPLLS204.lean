import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_806_4_2_ok :
    checkCutSlice (getClassList 806) apAnc_806 4 ((specs_806.drop 4).take 2) = true := by
  decide +kernel

theorem cutslice_776_0_1_ok :
    checkCutSlice (getClassList 776) apAnc_776 0 ((specs_776.drop 0).take 1) = true := by
  decide +kernel

private def specs_666 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_666 : GTree := (.bc 2 [20, 21, 22, 23, 24, 25, 26, 27, 28, 5, 6, 7, 8, 9, 16, 17, 18, 19, 1, 4] (.cons (.pus 2 (.pus 3 (.pus 6 (.pus 7 (.pus 9 (.pus 11 .leaf)))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 2 (.pus 3 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 3 (.pus 5 .leaf)) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_666_ok :
    checkClassRefuted (getClassList 666) specs_666 gt_666 = true := by
  decide +kernel

theorem class_666_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 666)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 666 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 666).length := by
    cases h : getClassList 666
    · simp [h] at hm
    · simp
  have hle : (getClassList 666).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 666) hpos hle specs_666 gt_666 class_666_ok

private def specs_590 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_590 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 8 (.pus 11 .leaf)) (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_590_ok :
    checkClassRefuted (getClassList 590) specs_590 gt_590 = true := by
  decide +kernel

theorem class_590_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 590)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 590 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 590).length := by
    cases h : getClassList 590
    · simp [h] at hm
    · simp
  have hle : (getClassList 590).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 590) hpos hle specs_590 gt_590 class_590_ok

private def specs_342 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_342 : GTree := (.bc 1 [15, 16, 17, 18, 19, 20, 21, 22, 3, 4, 5, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_342_ok :
    checkClassRefuted (getClassList 342) specs_342 gt_342 = true := by
  decide +kernel

theorem class_342_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 342)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 342 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 342).length := by
    cases h : getClassList 342
    · simp [h] at hm
    · simp
  have hle : (getClassList 342).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 342) hpos hle specs_342 gt_342 class_342_ok

private def specs_169 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_169 : GTree := (.pus 5 .leaf)

private theorem class_169_ok :
    checkClassRefuted (getClassList 169) specs_169 gt_169 = true := by
  decide +kernel

theorem class_169_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 169)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 169 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 169).length := by
    cases h : getClassList 169
    · simp [h] at hm
    · simp
  have hle : (getClassList 169).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 169) hpos hle specs_169 gt_169 class_169_ok

private def specs_121 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_121 : GTree := .leaf

private theorem class_121_ok :
    checkClassRefuted (getClassList 121) specs_121 gt_121 = true := by
  decide +kernel

theorem class_121_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 121)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 121 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 121).length := by
    cases h : getClassList 121
    · simp [h] at hm
    · simp
  have hle : (getClassList 121).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 121) hpos hle specs_121 gt_121 class_121_ok

end Erdos811.C7m10
