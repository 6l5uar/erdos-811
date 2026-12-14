import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem root_785_ok :
    checkRootOnly (getClassList 785) apAnc_785 gt_785 = true := by
  decide +kernel

private def specs_405 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_405 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 10, 11, 12, 13, 14, 15] (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_405_ok :
    checkClassRefuted (getClassList 405) specs_405 gt_405 = true := by
  decide +kernel

theorem class_405_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 405)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 405 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 405).length := by
    cases h : getClassList 405
    · simp [h] at hm
    · simp
  have hle : (getClassList 405).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 405) hpos hle specs_405 gt_405 class_405_ok

private def specs_221 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_221 : GTree := (.pus 15 .leaf)

private theorem class_221_ok :
    checkClassRefuted (getClassList 221) specs_221 gt_221 = true := by
  decide +kernel

theorem class_221_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 221)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 221 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 221).length := by
    cases h : getClassList 221
    · simp [h] at hm
    · simp
  have hle : (getClassList 221).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 221) hpos hle specs_221 gt_221 class_221_ok

end Erdos811.C7m10
