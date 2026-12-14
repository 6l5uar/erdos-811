import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_799_3_2_ok :
    checkCutSlice (getClassList 799) apAnc_799 3 ((specs_799.drop 3).take 2) = true := by
  decide +kernel

private def specs_520 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_520 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons .leaf (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_520_ok :
    checkClassRefuted (getClassList 520) specs_520 gt_520 = true := by
  decide +kernel

theorem class_520_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 520)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 520 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 520).length := by
    cases h : getClassList 520
    · simp [h] at hm
    · simp
  have hle : (getClassList 520).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 520) hpos hle specs_520 gt_520 class_520_ok

private def specs_307 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_307 : GTree := (.bc 1 [17, 18, 19, 20, 21, 22, 5, 6, 7, 13, 14, 15, 16] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))

private theorem class_307_ok :
    checkClassRefuted (getClassList 307) specs_307 gt_307 = true := by
  decide +kernel

theorem class_307_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 307)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 307 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 307).length := by
    cases h : getClassList 307
    · simp [h] at hm
    · simp
  have hle : (getClassList 307).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 307) hpos hle specs_307 gt_307 class_307_ok

private def specs_100 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_100 : GTree := .leaf

private theorem class_100_ok :
    checkClassRefuted (getClassList 100) specs_100 gt_100 = true := by
  decide +kernel

theorem class_100_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 100)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 100 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 100).length := by
    cases h : getClassList 100
    · simp [h] at hm
    · simp
  have hle : (getClassList 100).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 100) hpos hle specs_100 gt_100 class_100_ok

end Erdos811.C7m10
