import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem root_786_ok :
    checkRootOnly (getClassList 786) apAnc_786 gt_786 = true := by
  decide +kernel

private def specs_617 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_617 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 2 (.pus 8 (.pus 9 .leaf))) (.cons (.pus 2 (.pus 4 (.pus 7 .leaf))) (.cons (.pus 4 .leaf) (.cons .leaf (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_617_ok :
    checkClassRefuted (getClassList 617) specs_617 gt_617 = true := by
  decide +kernel

theorem class_617_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 617)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 617 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 617).length := by
    cases h : getClassList 617
    · simp [h] at hm
    · simp
  have hle : (getClassList 617).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 617) hpos hle specs_617 gt_617 class_617_ok

private def specs_398 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_398 : GTree := (.bc 1 [16, 17, 18, 19, 20, 21, 22, 23, 5, 6, 7, 12, 13, 14, 15] (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_398_ok :
    checkClassRefuted (getClassList 398) specs_398 gt_398 = true := by
  decide +kernel

theorem class_398_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 398)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 398 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 398).length := by
    cases h : getClassList 398
    · simp [h] at hm
    · simp
  have hle : (getClassList 398).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 398) hpos hle specs_398 gt_398 class_398_ok

private def specs_192 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_192 : GTree := (.pus 6 .leaf)

private theorem class_192_ok :
    checkClassRefuted (getClassList 192) specs_192 gt_192 = true := by
  decide +kernel

theorem class_192_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 192)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 192 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 192).length := by
    cases h : getClassList 192
    · simp [h] at hm
    · simp
  have hle : (getClassList 192).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 192) hpos hle specs_192 gt_192 class_192_ok

end Erdos811.C7m10
