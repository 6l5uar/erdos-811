import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem root_805_ok :
    checkRootOnly (getClassList 805) apAnc_805 gt_805 = true := by
  decide +kernel

private def specs_161 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_161 : GTree := (.pus 1 .leaf)

private theorem class_161_ok :
    checkClassRefuted (getClassList 161) specs_161 gt_161 = true := by
  decide +kernel

theorem class_161_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 161)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 161 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 161).length := by
    cases h : getClassList 161
    · simp [h] at hm
    · simp
  have hle : (getClassList 161).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 161) hpos hle specs_161 gt_161 class_161_ok

private def specs_53 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_53 : GTree := .leaf

private theorem class_53_ok :
    checkClassRefuted (getClassList 53) specs_53 gt_53 = true := by
  decide +kernel

theorem class_53_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 53)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 53 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 53).length := by
    cases h : getClassList 53
    · simp [h] at hm
    · simp
  have hle : (getClassList 53).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 53) hpos hle specs_53 gt_53 class_53_ok

end Erdos811.C7m10
