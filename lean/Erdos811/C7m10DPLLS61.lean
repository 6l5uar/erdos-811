import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_12_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 12 ((specs_811.drop 12).take 1) = true := by
  decide +kernel

private def specs_403 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_403 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 10, 11, 12, 13, 14, 15] (.cons (.pus 3 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_403_ok :
    checkClassRefuted (getClassList 403) specs_403 gt_403 = true := by
  decide +kernel

theorem class_403_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 403)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 403 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 403).length := by
    cases h : getClassList 403
    · simp [h] at hm
    · simp
  have hle : (getClassList 403).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 403) hpos hle specs_403 gt_403 class_403_ok

private def specs_202 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_202 : GTree := (.pus 4 .leaf)

private theorem class_202_ok :
    checkClassRefuted (getClassList 202) specs_202 gt_202 = true := by
  decide +kernel

theorem class_202_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 202)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 202 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 202).length := by
    cases h : getClassList 202
    · simp [h] at hm
    · simp
  have hle : (getClassList 202).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 202) hpos hle specs_202 gt_202 class_202_ok

end Erdos811.C7m10
