import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem root_802_ok :
    checkRootOnly (getClassList 802) apAnc_802 gt_802 = true := by
  decide +kernel

private def specs_246 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_246 : GTree := (.bc 2 [14, 15, 16, 17, 18, 19, 20, 21, 2, 3, 4, 5, 10, 11, 12, 13, 1] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_246_ok :
    checkClassRefuted (getClassList 246) specs_246 gt_246 = true := by
  decide +kernel

theorem class_246_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 246)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 246 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 246).length := by
    cases h : getClassList 246
    · simp [h] at hm
    · simp
  have hle : (getClassList 246).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 246) hpos hle specs_246 gt_246 class_246_ok

private def specs_250 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_250 : GTree := (.pus 7 .leaf)

private theorem class_250_ok :
    checkClassRefuted (getClassList 250) specs_250 gt_250 = true := by
  decide +kernel

theorem class_250_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 250)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 250 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 250).length := by
    cases h : getClassList 250
    · simp [h] at hm
    · simp
  have hle : (getClassList 250).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 250) hpos hle specs_250 gt_250 class_250_ok

end Erdos811.C7m10
