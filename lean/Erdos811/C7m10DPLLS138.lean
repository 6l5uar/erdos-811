import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_807_7_1_ok :
    checkCutSlice (getClassList 807) apAnc_807 7 ((specs_807.drop 7).take 1) = true := by
  decide +kernel

private def specs_697 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_697 : GTree := (.bc 0 [22, 23, 24, 25, 26, 27, 28, 29, 13, 14, 15, 16, 17, 18, 19, 20, 21] (.cons (.pus 1 (.pus 2 (.pus 8 (.pus 9 (.pus 11 .leaf))))) (.cons (.pus 2 (.pus 8 (.pus 9 (.pus 11 (.pus 12 (.pus 14 .leaf)))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 5 (.pus 6 .leaf)) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_697_ok :
    checkClassRefuted (getClassList 697) specs_697 gt_697 = true := by
  decide +kernel

theorem class_697_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 697)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 697 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 697).length := by
    cases h : getClassList 697
    · simp [h] at hm
    · simp
  have hle : (getClassList 697).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 697) hpos hle specs_697 gt_697 class_697_ok

private def specs_547 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_547 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 3 (.pus 6 .leaf)) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_547_ok :
    checkClassRefuted (getClassList 547) specs_547 gt_547 = true := by
  decide +kernel

theorem class_547_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 547)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 547 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 547).length := by
    cases h : getClassList 547
    · simp [h] at hm
    · simp
  have hle : (getClassList 547).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 547) hpos hle specs_547 gt_547 class_547_ok

private def specs_444 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_444 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 10, 11, 12, 13, 14, 15, 16, 17] (.cons .leaf (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_444_ok :
    checkClassRefuted (getClassList 444) specs_444 gt_444 = true := by
  decide +kernel

theorem class_444_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 444)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 444 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 444).length := by
    cases h : getClassList 444
    · simp [h] at hm
    · simp
  have hle : (getClassList 444).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 444) hpos hle specs_444 gt_444 class_444_ok

private def specs_203 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_203 : GTree := (.pus 16 .leaf)

private theorem class_203_ok :
    checkClassRefuted (getClassList 203) specs_203 gt_203 = true := by
  decide +kernel

theorem class_203_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 203)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 203 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 203).length := by
    cases h : getClassList 203
    · simp [h] at hm
    · simp
  have hle : (getClassList 203).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 203) hpos hle specs_203 gt_203 class_203_ok

end Erdos811.C7m10
