import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem root_811_ok :
    checkRootOnly (getClassList 811) apAnc_811 gt_811 = true := by
  decide +kernel

private def specs_500 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_500 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 25, 5, 6, 7, 12, 13, 14, 15, 16, 17] (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 9 .leaf))))) (.cons (.pus 4 (.pus 6 (.pus 7 .leaf))) (.cons (.pus 3 (.pus 4 (.pus 6 .leaf))) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_500_ok :
    checkClassRefuted (getClassList 500) specs_500 gt_500 = true := by
  decide +kernel

theorem class_500_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 500)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 500 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 500).length := by
    cases h : getClassList 500
    · simp [h] at hm
    · simp
  have hle : (getClassList 500).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 500) hpos hle specs_500 gt_500 class_500_ok

private def specs_277 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_277 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_277_ok :
    checkClassRefuted (getClassList 277) specs_277 gt_277 = true := by
  decide +kernel

theorem class_277_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 277)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 277 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 277).length := by
    cases h : getClassList 277
    · simp [h] at hm
    · simp
  have hle : (getClassList 277).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 277) hpos hle specs_277 gt_277 class_277_ok

private def specs_153 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_153 : GTree := (.pus 8 .leaf)

private theorem class_153_ok :
    checkClassRefuted (getClassList 153) specs_153 gt_153 = true := by
  decide +kernel

theorem class_153_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 153)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 153 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 153).length := by
    cases h : getClassList 153
    · simp [h] at hm
    · simp
  have hle : (getClassList 153).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 153) hpos hle specs_153 gt_153 class_153_ok

private def specs_104 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_104 : GTree := .leaf

private theorem class_104_ok :
    checkClassRefuted (getClassList 104) specs_104 gt_104 = true := by
  decide +kernel

theorem class_104_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 104)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 104 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 104).length := by
    cases h : getClassList 104
    · simp [h] at hm
    · simp
  have hle : (getClassList 104).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 104) hpos hle specs_104 gt_104 class_104_ok

end Erdos811.C7m10
