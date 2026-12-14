import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem root_790_ok :
    checkRootOnly (getClassList 790) apAnc_790 gt_790 = true := by
  decide +kernel

private def specs_414 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_414 : GTree := (.pus 22 (.bc 0 [16, 17, 18, 19, 20, 21, 23, 11, 12, 13, 14, 15] (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))

private theorem class_414_ok :
    checkClassRefuted (getClassList 414) specs_414 gt_414 = true := by
  decide +kernel

theorem class_414_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 414)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 414 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 414).length := by
    cases h : getClassList 414
    · simp [h] at hm
    · simp
  have hle : (getClassList 414).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 414) hpos hle specs_414 gt_414 class_414_ok

private def specs_229 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_229 : GTree := (.pus 5 .leaf)

private theorem class_229_ok :
    checkClassRefuted (getClassList 229) specs_229 gt_229 = true := by
  decide +kernel

theorem class_229_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 229)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 229 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 229).length := by
    cases h : getClassList 229
    · simp [h] at hm
    · simp
  have hle : (getClassList 229).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 229) hpos hle specs_229 gt_229 class_229_ok

end Erdos811.C7m10
