import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_808_6_1_ok :
    checkCutSlice (getClassList 808) apAnc_808 6 ((specs_808.drop 6).take 1) = true := by
  decide +kernel

private def specs_346 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_346 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_346_ok :
    checkClassRefuted (getClassList 346) specs_346 gt_346 = true := by
  decide +kernel

theorem class_346_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 346)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 346 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 346).length := by
    cases h : getClassList 346
    · simp [h] at hm
    · simp
  have hle : (getClassList 346).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 346) hpos hle specs_346 gt_346 class_346_ok

private def specs_38 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_38 : GTree := .leaf

private theorem class_38_ok :
    checkClassRefuted (getClassList 38) specs_38 gt_38 = true := by
  decide +kernel

theorem class_38_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 38)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 38 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 38).length := by
    cases h : getClassList 38
    · simp [h] at hm
    · simp
  have hle : (getClassList 38).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 38) hpos hle specs_38 gt_38 class_38_ok

end Erdos811.C7m10
