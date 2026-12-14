import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_788_0_2_ok :
    checkCutSlice (getClassList 788) apAnc_788 0 ((specs_788.drop 0).take 2) = true := by
  decide +kernel

private def specs_646 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_646 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 8 (.pus 9 (.pus 10 .leaf)))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 6 (.pus 8 .leaf)) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 5 .leaf)))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_646_ok :
    checkClassRefuted (getClassList 646) specs_646 gt_646 = true := by
  decide +kernel

theorem class_646_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 646)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 646 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 646).length := by
    cases h : getClassList 646
    · simp [h] at hm
    · simp
  have hle : (getClassList 646).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 646) hpos hle specs_646 gt_646 class_646_ok

private def specs_535 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_535 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 25, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_535_ok :
    checkClassRefuted (getClassList 535) specs_535 gt_535 = true := by
  decide +kernel

theorem class_535_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 535)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 535 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 535).length := by
    cases h : getClassList 535
    · simp [h] at hm
    · simp
  have hle : (getClassList 535).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 535) hpos hle specs_535 gt_535 class_535_ok

private def specs_137 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_137 : GTree := (.bc 1 [14, 15, 16, 17, 18, 19, 20, 21, 3, 4, 5, 10, 11, 12, 13] (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_137_ok :
    checkClassRefuted (getClassList 137) specs_137 gt_137 = true := by
  decide +kernel

theorem class_137_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 137)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 137 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 137).length := by
    cases h : getClassList 137
    · simp [h] at hm
    · simp
  have hle : (getClassList 137).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 137) hpos hle specs_137 gt_137 class_137_ok

private def specs_243 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_243 : GTree := (.pus 5 .leaf)

private theorem class_243_ok :
    checkClassRefuted (getClassList 243) specs_243 gt_243 = true := by
  decide +kernel

theorem class_243_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 243)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 243 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 243).length := by
    cases h : getClassList 243
    · simp [h] at hm
    · simp
  have hle : (getClassList 243).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 243) hpos hle specs_243 gt_243 class_243_ok

end Erdos811.C7m10
