import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_808_14_2_ok :
    checkCutSlice (getClassList 808) apAnc_808 14 ((specs_808.drop 14).take 2) = true := by
  decide +kernel

private def specs_413 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_413 : GTree := (.bc 2 [16, 17, 18, 19, 20, 21, 22, 23, 2, 3, 4, 5, 6, 7, 13, 14, 15, 1] (.cons (.pus 4 (.pus 7 .leaf)) (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_413_ok :
    checkClassRefuted (getClassList 413) specs_413 gt_413 = true := by
  decide +kernel

theorem class_413_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 413)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 413 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 413).length := by
    cases h : getClassList 413
    · simp [h] at hm
    · simp
  have hle : (getClassList 413).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 413) hpos hle specs_413 gt_413 class_413_ok

private def specs_298 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_298 : GTree := (.pus 17 (.pus 18 .leaf))

private theorem class_298_ok :
    checkClassRefuted (getClassList 298) specs_298 gt_298 = true := by
  decide +kernel

theorem class_298_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 298)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 298 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 298).length := by
    cases h : getClassList 298
    · simp [h] at hm
    · simp
  have hle : (getClassList 298).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 298) hpos hle specs_298 gt_298 class_298_ok

private def specs_46 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_46 : GTree := .leaf

private theorem class_46_ok :
    checkClassRefuted (getClassList 46) specs_46 gt_46 = true := by
  decide +kernel

theorem class_46_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 46)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 46 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 46).length := by
    cases h : getClassList 46
    · simp [h] at hm
    · simp
  have hle : (getClassList 46).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 46) hpos hle specs_46 gt_46 class_46_ok

end Erdos811.C7m10
