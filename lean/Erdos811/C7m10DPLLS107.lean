import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_791_0_2_ok :
    checkCutSlice (getClassList 791) apAnc_791 0 ((specs_791.drop 0).take 2) = true := by
  decide +kernel

private def specs_610 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_610 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 27, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 3 (.pus 4 (.pus 8 (.pus 9 (.pus 10 .leaf))))) (.cons (.pus 6 (.pus 7 .leaf)) (.cons (.pus 3 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_610_ok :
    checkClassRefuted (getClassList 610) specs_610 gt_610 = true := by
  decide +kernel

theorem class_610_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 610)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 610 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 610).length := by
    cases h : getClassList 610
    · simp [h] at hm
    · simp
  have hle : (getClassList 610).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 610) hpos hle specs_610 gt_610 class_610_ok

private def specs_463 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_463 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_463_ok :
    checkClassRefuted (getClassList 463) specs_463 gt_463 = true := by
  decide +kernel

theorem class_463_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 463)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 463 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 463).length := by
    cases h : getClassList 463
    · simp [h] at hm
    · simp
  have hle : (getClassList 463).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 463) hpos hle specs_463 gt_463 class_463_ok

private def specs_301 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_301 : GTree := (.pus 18 (.pus 20 .leaf))

private theorem class_301_ok :
    checkClassRefuted (getClassList 301) specs_301 gt_301 = true := by
  decide +kernel

theorem class_301_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 301)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 301 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 301).length := by
    cases h : getClassList 301
    · simp [h] at hm
    · simp
  have hle : (getClassList 301).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 301) hpos hle specs_301 gt_301 class_301_ok

private def specs_60 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_60 : GTree := .leaf

private theorem class_60_ok :
    checkClassRefuted (getClassList 60) specs_60 gt_60 = true := by
  decide +kernel

theorem class_60_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 60)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 60 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 60).length := by
    cases h : getClassList 60
    · simp [h] at hm
    · simp
  have hle : (getClassList 60).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 60) hpos hle specs_60 gt_60 class_60_ok

end Erdos811.C7m10
