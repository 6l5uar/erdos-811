import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_795_0_3_ok :
    checkCutSlice (getClassList 795) apAnc_795 0 ((specs_795.drop 0).take 3) = true := by
  decide +kernel

private def specs_481 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_481 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_481_ok :
    checkClassRefuted (getClassList 481) specs_481 gt_481 = true := by
  decide +kernel

theorem class_481_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 481)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 481 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 481).length := by
    cases h : getClassList 481
    · simp [h] at hm
    · simp
  have hle : (getClassList 481).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 481) hpos hle specs_481 gt_481 class_481_ok

private def specs_321 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_321 : GTree := (.pus 16 (.pus 17 .leaf))

private theorem class_321_ok :
    checkClassRefuted (getClassList 321) specs_321 gt_321 = true := by
  decide +kernel

theorem class_321_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 321)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 321 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 321).length := by
    cases h : getClassList 321
    · simp [h] at hm
    · simp
  have hle : (getClassList 321).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 321) hpos hle specs_321 gt_321 class_321_ok

private def specs_87 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_87 : GTree := .leaf

private theorem class_87_ok :
    checkClassRefuted (getClassList 87) specs_87 gt_87 = true := by
  decide +kernel

theorem class_87_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 87)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 87 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 87).length := by
    cases h : getClassList 87
    · simp [h] at hm
    · simp
  have hle : (getClassList 87).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 87) hpos hle specs_87 gt_87 class_87_ok

end Erdos811.C7m10
