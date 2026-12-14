import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_804_6_2_ok :
    checkCutSlice (getClassList 804) apAnc_804 6 ((specs_804.drop 6).take 2) = true := by
  decide +kernel

private def specs_687 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_687 : GTree := (.bc 0 [22, 23, 24, 25, 26, 27, 28, 29, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (.cons (.pus 4 (.pus 8 (.pus 9 (.pus 10 (.pus 11 (.pus 14 .leaf)))))) (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 9 (.pus 10 .leaf))))) (.cons (.pus 7 (.pus 8 .leaf)) (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 2 .leaf) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_687_ok :
    checkClassRefuted (getClassList 687) specs_687 gt_687 = true := by
  decide +kernel

theorem class_687_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 687)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 687 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 687).length := by
    cases h : getClassList 687
    · simp [h] at hm
    · simp
  have hle : (getClassList 687).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 687) hpos hle specs_687 gt_687 class_687_ok

private def specs_555 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_555 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 8 (.pus 9 .leaf)) (.cons (.pus 3 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_555_ok :
    checkClassRefuted (getClassList 555) specs_555 gt_555 = true := by
  decide +kernel

theorem class_555_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 555)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 555 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 555).length := by
    cases h : getClassList 555
    · simp [h] at hm
    · simp
  have hle : (getClassList 555).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 555) hpos hle specs_555 gt_555 class_555_ok

private def specs_343 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_343 : GTree := (.bc 1 [16, 17, 18, 19, 20, 21, 22, 3, 4, 5, 11, 12, 13, 14, 15] (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_343_ok :
    checkClassRefuted (getClassList 343) specs_343 gt_343 = true := by
  decide +kernel

theorem class_343_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 343)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 343 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 343).length := by
    cases h : getClassList 343
    · simp [h] at hm
    · simp
  have hle : (getClassList 343).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 343) hpos hle specs_343 gt_343 class_343_ok

private def specs_187 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_187 : GTree := (.pus 7 .leaf)

private theorem class_187_ok :
    checkClassRefuted (getClassList 187) specs_187 gt_187 = true := by
  decide +kernel

theorem class_187_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 187)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 187 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 187).length := by
    cases h : getClassList 187
    · simp [h] at hm
    · simp
  have hle : (getClassList 187).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 187) hpos hle specs_187 gt_187 class_187_ok

end Erdos811.C7m10
