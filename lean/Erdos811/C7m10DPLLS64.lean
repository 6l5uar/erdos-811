import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem root_801_ok :
    checkRootOnly (getClassList 801) apAnc_801 gt_801 = true := by
  decide +kernel

private def specs_427 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_427 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 11, 12, 13, 14, 15, 16] (.cons (.pus 4 (.pus 6 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_427_ok :
    checkClassRefuted (getClassList 427) specs_427 gt_427 = true := by
  decide +kernel

theorem class_427_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 427)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 427 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 427).length := by
    cases h : getClassList 427
    · simp [h] at hm
    · simp
  have hle : (getClassList 427).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 427) hpos hle specs_427 gt_427 class_427_ok

private def specs_194 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_194 : GTree := (.pus 7 .leaf)

private theorem class_194_ok :
    checkClassRefuted (getClassList 194) specs_194 gt_194 = true := by
  decide +kernel

theorem class_194_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 194)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 194 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 194).length := by
    cases h : getClassList 194
    · simp [h] at hm
    · simp
  have hle : (getClassList 194).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 194) hpos hle specs_194 gt_194 class_194_ok

end Erdos811.C7m10
