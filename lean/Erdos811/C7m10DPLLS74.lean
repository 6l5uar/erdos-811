import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem root_777_ok :
    checkRootOnly (getClassList 777) apAnc_777 gt_777 = true := by
  decide +kernel

private def specs_523 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_523 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 5 .leaf) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_523_ok :
    checkClassRefuted (getClassList 523) specs_523 gt_523 = true := by
  decide +kernel

theorem class_523_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 523)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 523 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 523).length := by
    cases h : getClassList 523
    · simp [h] at hm
    · simp
  have hle : (getClassList 523).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 523) hpos hle specs_523 gt_523 class_523_ok

private def specs_369 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_369 : GTree := (.pus 9 (.pus 10 (.pus 11 .leaf)))

private theorem class_369_ok :
    checkClassRefuted (getClassList 369) specs_369 gt_369 = true := by
  decide +kernel

theorem class_369_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 369)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 369 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 369).length := by
    cases h : getClassList 369
    · simp [h] at hm
    · simp
  have hle : (getClassList 369).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 369) hpos hle specs_369 gt_369 class_369_ok

private def specs_21 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_21 : GTree := .leaf

private theorem class_21_ok :
    checkClassRefuted (getClassList 21) specs_21 gt_21 = true := by
  decide +kernel

theorem class_21_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 21)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 21 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 21).length := by
    cases h : getClassList 21
    · simp [h] at hm
    · simp
  have hle : (getClassList 21).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 21) hpos hle specs_21 gt_21 class_21_ok

end Erdos811.C7m10
