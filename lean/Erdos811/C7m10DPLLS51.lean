import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_808_7_1_ok :
    checkCutSlice (getClassList 808) apAnc_808 7 ((specs_808.drop 7).take 1) = true := by
  decide +kernel

private def specs_339 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_339 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 6, 7, 8, 9, 10, 11, 12, 13, 14] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_339_ok :
    checkClassRefuted (getClassList 339) specs_339 gt_339 = true := by
  decide +kernel

theorem class_339_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 339)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 339 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 339).length := by
    cases h : getClassList 339
    · simp [h] at hm
    · simp
  have hle : (getClassList 339).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 339) hpos hle specs_339 gt_339 class_339_ok

private def specs_222 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_222 : GTree := (.pus 4 .leaf)

private theorem class_222_ok :
    checkClassRefuted (getClassList 222) specs_222 gt_222 = true := by
  decide +kernel

theorem class_222_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 222)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 222 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 222).length := by
    cases h : getClassList 222
    · simp [h] at hm
    · simp
  have hle : (getClassList 222).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 222) hpos hle specs_222 gt_222 class_222_ok

end Erdos811.C7m10
