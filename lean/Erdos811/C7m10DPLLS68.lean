import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem root_795_ok :
    checkRootOnly (getClassList 795) apAnc_795 gt_795 = true := by
  decide +kernel

private def specs_470 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_470 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 11, 12, 13, 14, 15, 16] (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_470_ok :
    checkClassRefuted (getClassList 470) specs_470 gt_470 = true := by
  decide +kernel

theorem class_470_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 470)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 470 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 470).length := by
    cases h : getClassList 470
    · simp [h] at hm
    · simp
  have hle : (getClassList 470).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 470) hpos hle specs_470 gt_470 class_470_ok

private def specs_332 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_332 : GTree := (.pus 16 (.pus 17 .leaf))

private theorem class_332_ok :
    checkClassRefuted (getClassList 332) specs_332 gt_332 = true := by
  decide +kernel

theorem class_332_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 332)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 332 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 332).length := by
    cases h : getClassList 332
    · simp [h] at hm
    · simp
  have hle : (getClassList 332).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 332) hpos hle specs_332 gt_332 class_332_ok

private def specs_97 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_97 : GTree := .leaf

private theorem class_97_ok :
    checkClassRefuted (getClassList 97) specs_97 gt_97 = true := by
  decide +kernel

theorem class_97_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 97)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 97 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 97).length := by
    cases h : getClassList 97
    · simp [h] at hm
    · simp
  have hle : (getClassList 97).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 97) hpos hle specs_97 gt_97 class_97_ok

end Erdos811.C7m10
