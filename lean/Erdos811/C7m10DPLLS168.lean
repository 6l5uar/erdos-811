import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_809_10_1_ok :
    checkCutSlice (getClassList 809) apAnc_809 10 ((specs_809.drop 10).take 1) = true := by
  decide +kernel

private def specs_715 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_715 : GTree := (.bc 0 [22, 23, 24, 25, 26, 27, 28, 29, 30, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (.cons (.pus 2 (.pus 7 (.pus 8 (.pus 9 (.pus 12 (.pus 15 (.pus 16 .leaf))))))) (.cons (.pus 8 (.pus 9 (.pus 12 (.pus 15 (.pus 16 (.pus 17 (.pus 19 .leaf))))))) (.cons (.pus 1 (.pus 6 (.pus 8 (.pus 9 (.pus 11 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 5 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_715_ok :
    checkClassRefuted (getClassList 715) specs_715 gt_715 = true := by
  decide +kernel

theorem class_715_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 715)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 715 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 715).length := by
    cases h : getClassList 715
    · simp [h] at hm
    · simp
  have hle : (getClassList 715).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 715) hpos hle specs_715 gt_715 class_715_ok

private def specs_721 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_721 : GTree := (.pus 25 (.bc 0 [26, 27, 28, 29, 30, 31] (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 .leaf)))) (.cons .leaf (.cons (.pus 1 (.pus 2 .leaf)) .nil))))))))

private theorem class_721_ok :
    checkClassRefuted (getClassList 721) specs_721 gt_721 = true := by
  decide +kernel

theorem class_721_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 721)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 721 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 721).length := by
    cases h : getClassList 721
    · simp [h] at hm
    · simp
  have hle : (getClassList 721).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 721) hpos hle specs_721 gt_721 class_721_ok

private def specs_462 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_462 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_462_ok :
    checkClassRefuted (getClassList 462) specs_462 gt_462 = true := by
  decide +kernel

theorem class_462_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 462)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 462 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 462).length := by
    cases h : getClassList 462
    · simp [h] at hm
    · simp
  have hle : (getClassList 462).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 462) hpos hle specs_462 gt_462 class_462_ok

private def specs_325 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_325 : GTree := (.pus 17 (.pus 22 .leaf))

private theorem class_325_ok :
    checkClassRefuted (getClassList 325) specs_325 gt_325 = true := by
  decide +kernel

theorem class_325_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 325)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 325 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 325).length := by
    cases h : getClassList 325
    · simp [h] at hm
    · simp
  have hle : (getClassList 325).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 325) hpos hle specs_325 gt_325 class_325_ok

private def specs_91 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_91 : GTree := .leaf

private theorem class_91_ok :
    checkClassRefuted (getClassList 91) specs_91 gt_91 = true := by
  decide +kernel

theorem class_91_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 91)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 91 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 91).length := by
    cases h : getClassList 91
    · simp [h] at hm
    · simp
  have hle : (getClassList 91).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 91) hpos hle specs_91 gt_91 class_91_ok

end Erdos811.C7m10
