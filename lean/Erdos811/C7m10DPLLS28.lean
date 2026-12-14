import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_10_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 10 ((specs_811.drop 10).take 1) = true := by
  decide +kernel

private def specs_299 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_299 : GTree := (.pus 19 (.pus 20 .leaf))

private theorem class_299_ok :
    checkClassRefuted (getClassList 299) specs_299 gt_299 = true := by
  decide +kernel

theorem class_299_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 299)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 299 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 299).length := by
    cases h : getClassList 299
    · simp [h] at hm
    · simp
  have hle : (getClassList 299).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 299) hpos hle specs_299 gt_299 class_299_ok

private def specs_50 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_50 : GTree := .leaf

private theorem class_50_ok :
    checkClassRefuted (getClassList 50) specs_50 gt_50 = true := by
  decide +kernel

theorem class_50_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 50)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 50 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 50).length := by
    cases h : getClassList 50
    · simp [h] at hm
    · simp
  have hle : (getClassList 50).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 50) hpos hle specs_50 gt_50 class_50_ok

end Erdos811.C7m10
