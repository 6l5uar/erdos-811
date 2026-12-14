import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem root_788_ok :
    checkRootOnly (getClassList 788) apAnc_788 gt_788 = true := by
  decide +kernel

private def specs_297 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_297 : GTree := (.pus 17 (.pus 18 .leaf))

private theorem class_297_ok :
    checkClassRefuted (getClassList 297) specs_297 gt_297 = true := by
  decide +kernel

theorem class_297_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 297)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 297 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 297).length := by
    cases h : getClassList 297
    · simp [h] at hm
    · simp
  have hle : (getClassList 297).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 297) hpos hle specs_297 gt_297 class_297_ok

private def specs_35 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_35 : GTree := .leaf

private theorem class_35_ok :
    checkClassRefuted (getClassList 35) specs_35 gt_35 = true := by
  decide +kernel

theorem class_35_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 35)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 35 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 35).length := by
    cases h : getClassList 35
    · simp [h] at hm
    · simp
  have hle : (getClassList 35).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 35) hpos hle specs_35 gt_35 class_35_ok

end Erdos811.C7m10
