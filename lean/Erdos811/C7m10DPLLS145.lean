import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_809_9_1_ok :
    checkCutSlice (getClassList 809) apAnc_809 9 ((specs_809.drop 9).take 1) = true := by
  decide +kernel

private def specs_635 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_635 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 4 (.pus 8 (.pus 9 (.pus 10 (.pus 11 (.pus 14 (.pus 15 .leaf))))))) (.cons (.pus 4 (.pus 5 (.pus 8 (.pus 9 (.pus 10 (.pus 11 .leaf)))))) (.cons (.pus 5 (.pus 7 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 3 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_635_ok :
    checkClassRefuted (getClassList 635) specs_635 gt_635 = true := by
  decide +kernel

theorem class_635_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 635)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 635 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 635).length := by
    cases h : getClassList 635
    · simp [h] at hm
    · simp
  have hle : (getClassList 635).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 635) hpos hle specs_635 gt_635 class_635_ok

private def specs_574 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_574 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 26, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 3 (.pus 6 (.pus 7 .leaf))) (.cons (.pus 2 (.pus 5 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_574_ok :
    checkClassRefuted (getClassList 574) specs_574 gt_574 = true := by
  decide +kernel

theorem class_574_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 574)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 574 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 574).length := by
    cases h : getClassList 574
    · simp [h] at hm
    · simp
  have hle : (getClassList 574).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 574) hpos hle specs_574 gt_574 class_574_ok

private def specs_388 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_388 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 5 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_388_ok :
    checkClassRefuted (getClassList 388) specs_388 gt_388 = true := by
  decide +kernel

theorem class_388_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 388)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 388 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 388).length := by
    cases h : getClassList 388
    · simp [h] at hm
    · simp
  have hle : (getClassList 388).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 388) hpos hle specs_388 gt_388 class_388_ok

private def specs_163 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_163 : GTree := (.pus 6 .leaf)

private theorem class_163_ok :
    checkClassRefuted (getClassList 163) specs_163 gt_163 = true := by
  decide +kernel

theorem class_163_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 163)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 163 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 163).length := by
    cases h : getClassList 163
    · simp [h] at hm
    · simp
  have hle : (getClassList 163).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 163) hpos hle specs_163 gt_163 class_163_ok

private def specs_114 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_114 : GTree := .leaf

private theorem class_114_ok :
    checkClassRefuted (getClassList 114) specs_114 gt_114 = true := by
  decide +kernel

theorem class_114_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 114)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 114 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 114).length := by
    cases h : getClassList 114
    · simp [h] at hm
    · simp
  have hle : (getClassList 114).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 114) hpos hle specs_114 gt_114 class_114_ok

end Erdos811.C7m10
