import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_809_7_1_ok :
    checkCutSlice (getClassList 809) apAnc_809 7 ((specs_809.drop 7).take 1) = true := by
  decide +kernel

private def specs_506 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_506 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 (.pus 4 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_506_ok :
    checkClassRefuted (getClassList 506) specs_506 gt_506 = true := by
  decide +kernel

theorem class_506_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 506)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 506 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 506).length := by
    cases h : getClassList 506
    · simp [h] at hm
    · simp
  have hle : (getClassList 506).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 506) hpos hle specs_506 gt_506 class_506_ok

private def specs_280 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_280 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_280_ok :
    checkClassRefuted (getClassList 280) specs_280 gt_280 = true := by
  decide +kernel

theorem class_280_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 280)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 280 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 280).length := by
    cases h : getClassList 280
    · simp [h] at hm
    · simp
  have hle : (getClassList 280).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 280) hpos hle specs_280 gt_280 class_280_ok

private def specs_155 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_155 : GTree := (.pus 5 .leaf)

private theorem class_155_ok :
    checkClassRefuted (getClassList 155) specs_155 gt_155 = true := by
  decide +kernel

theorem class_155_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 155)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 155 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 155).length := by
    cases h : getClassList 155
    · simp [h] at hm
    · simp
  have hle : (getClassList 155).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 155) hpos hle specs_155 gt_155 class_155_ok

private def specs_107 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_107 : GTree := .leaf

private theorem class_107_ok :
    checkClassRefuted (getClassList 107) specs_107 gt_107 = true := by
  decide +kernel

theorem class_107_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 107)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 107 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 107).length := by
    cases h : getClassList 107
    · simp [h] at hm
    · simp
  have hle : (getClassList 107).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 107) hpos hle specs_107 gt_107 class_107_ok

end Erdos811.C7m10
