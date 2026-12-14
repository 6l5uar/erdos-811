import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_33_2_ok :
    checkCutSlice (getClassList 811) apAnc_811 33 ((specs_811.drop 33).take 2) = true := by
  decide +kernel

private def specs_450 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_450 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 11, 12, 13, 14, 15, 16] (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_450_ok :
    checkClassRefuted (getClassList 450) specs_450 gt_450 = true := by
  decide +kernel

theorem class_450_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 450)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 450 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 450).length := by
    cases h : getClassList 450
    · simp [h] at hm
    · simp
  have hle : (getClassList 450).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 450) hpos hle specs_450 gt_450 class_450_ok

private def specs_131 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_131 : GTree := (.pus 3 .leaf)

private theorem class_131_ok :
    checkClassRefuted (getClassList 131) specs_131 gt_131 = true := by
  decide +kernel

theorem class_131_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 131)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 131 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 131).length := by
    cases h : getClassList 131
    · simp [h] at hm
    · simp
  have hle : (getClassList 131).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 131) hpos hle specs_131 gt_131 class_131_ok

private def specs_56 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_56 : GTree := .leaf

private theorem class_56_ok :
    checkClassRefuted (getClassList 56) specs_56 gt_56 = true := by
  decide +kernel

theorem class_56_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 56)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 56 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 56).length := by
    cases h : getClassList 56
    · simp [h] at hm
    · simp
  have hle : (getClassList 56).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 56) hpos hle specs_56 gt_56 class_56_ok

end Erdos811.C7m10
