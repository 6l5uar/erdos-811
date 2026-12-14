import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_8_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 8 ((specs_811.drop 8).take 1) = true := by
  decide +kernel

private def specs_391 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_391 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 8, 9, 10, 11, 12, 13, 14, 15] (.cons .leaf (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_391_ok :
    checkClassRefuted (getClassList 391) specs_391 gt_391 = true := by
  decide +kernel

theorem class_391_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 391)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 391 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 391).length := by
    cases h : getClassList 391
    · simp [h] at hm
    · simp
  have hle : (getClassList 391).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 391) hpos hle specs_391 gt_391 class_391_ok

private def specs_184 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_184 : GTree := (.pus 6 .leaf)

private theorem class_184_ok :
    checkClassRefuted (getClassList 184) specs_184 gt_184 = true := by
  decide +kernel

theorem class_184_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 184)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 184 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 184).length := by
    cases h : getClassList 184
    · simp [h] at hm
    · simp
  have hle : (getClassList 184).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 184) hpos hle specs_184 gt_184 class_184_ok

end Erdos811.C7m10
