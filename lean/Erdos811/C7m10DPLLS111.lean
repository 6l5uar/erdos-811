import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem root_797_ok :
    checkRootOnly (getClassList 797) apAnc_797 gt_797 = true := by
  decide +kernel

private def specs_654 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_654 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 8 (.pus 10 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 8 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 .leaf)))) (.cons .leaf (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_654_ok :
    checkClassRefuted (getClassList 654) specs_654 gt_654 = true := by
  decide +kernel

theorem class_654_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 654)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 654 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 654).length := by
    cases h : getClassList 654
    · simp [h] at hm
    · simp
  have hle : (getClassList 654).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 654) hpos hle specs_654 gt_654 class_654_ok

private def specs_466 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_466 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 11, 12, 13, 14, 15, 16] (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_466_ok :
    checkClassRefuted (getClassList 466) specs_466 gt_466 = true := by
  decide +kernel

theorem class_466_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 466)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 466 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 466).length := by
    cases h : getClassList 466
    · simp [h] at hm
    · simp
  have hle : (getClassList 466).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 466) hpos hle specs_466 gt_466 class_466_ok

private def specs_290 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_290 : GTree := (.pus 17 (.pus 18 .leaf))

private theorem class_290_ok :
    checkClassRefuted (getClassList 290) specs_290 gt_290 = true := by
  decide +kernel

theorem class_290_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 290)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 290 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 290).length := by
    cases h : getClassList 290
    · simp [h] at hm
    · simp
  have hle : (getClassList 290).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 290) hpos hle specs_290 gt_290 class_290_ok

private def specs_17 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_17 : GTree := .leaf

private theorem class_17_ok :
    checkClassRefuted (getClassList 17) specs_17 gt_17 = true := by
  decide +kernel

theorem class_17_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 17)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 17 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 17).length := by
    cases h : getClassList 17
    · simp [h] at hm
    · simp
  have hle : (getClassList 17).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 17) hpos hle specs_17 gt_17 class_17_ok

end Erdos811.C7m10
