import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_0_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 0 ((specs_811.drop 0).take 1) = true := by
  decide +kernel

private def specs_274 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_274 : GTree := (.bc 1 [15, 16, 17, 18, 19, 20, 21, 22] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))

private theorem class_274_ok :
    checkClassRefuted (getClassList 274) specs_274 gt_274 = true := by
  decide +kernel

theorem class_274_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 274)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 274 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 274).length := by
    cases h : getClassList 274
    · simp [h] at hm
    · simp
  have hle : (getClassList 274).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 274) hpos hle specs_274 gt_274 class_274_ok

private def specs_30 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_30 : GTree := .leaf

private theorem class_30_ok :
    checkClassRefuted (getClassList 30) specs_30 gt_30 = true := by
  decide +kernel

theorem class_30_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 30)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 30 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 30).length := by
    cases h : getClassList 30
    · simp [h] at hm
    · simp
  have hle : (getClassList 30).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 30) hpos hle specs_30 gt_30 class_30_ok

end Erdos811.C7m10
