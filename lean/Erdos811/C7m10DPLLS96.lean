import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_809_13_2_ok :
    checkCutSlice (getClassList 809) apAnc_809 13 ((specs_809.drop 13).take 2) = true := by
  decide +kernel

private def specs_621 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_621 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 14, 15, 16, 17, 18, 19] (.cons (.pus 2 (.pus 4 (.pus 5 (.pus 6 (.pus 8 .leaf))))) (.cons .leaf (.cons (.pus 2 (.pus 4 (.pus 5 .leaf))) (.cons .leaf (.cons (.pus 3 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_621_ok :
    checkClassRefuted (getClassList 621) specs_621 gt_621 = true := by
  decide +kernel

theorem class_621_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 621)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 621 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 621).length := by
    cases h : getClassList 621
    · simp [h] at hm
    · simp
  have hle : (getClassList 621).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 621) hpos hle specs_621 gt_621 class_621_ok

private def specs_270 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_270 : GTree := (.bc 0 [14, 15, 16, 17, 18, 19, 20, 21, 22, 8, 9, 10, 11, 12, 13] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_270_ok :
    checkClassRefuted (getClassList 270) specs_270 gt_270 = true := by
  decide +kernel

theorem class_270_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 270)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 270 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 270).length := by
    cases h : getClassList 270
    · simp [h] at hm
    · simp
  have hle : (getClassList 270).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 270) hpos hle specs_270 gt_270 class_270_ok

private def specs_172 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_172 : GTree := (.pus 5 .leaf)

private theorem class_172_ok :
    checkClassRefuted (getClassList 172) specs_172 gt_172 = true := by
  decide +kernel

theorem class_172_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 172)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 172 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 172).length := by
    cases h : getClassList 172
    · simp [h] at hm
    · simp
  have hle : (getClassList 172).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 172) hpos hle specs_172 gt_172 class_172_ok

private def specs_124 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_124 : GTree := .leaf

private theorem class_124_ok :
    checkClassRefuted (getClassList 124) specs_124 gt_124 = true := by
  decide +kernel

theorem class_124_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 124)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 124 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 124).length := by
    cases h : getClassList 124
    · simp [h] at hm
    · simp
  have hle : (getClassList 124).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 124) hpos hle specs_124 gt_124 class_124_ok

end Erdos811.C7m10
