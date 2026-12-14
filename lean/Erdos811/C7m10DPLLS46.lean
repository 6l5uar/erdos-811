import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_23_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 23 ((specs_811.drop 23).take 1) = true := by
  decide +kernel

private def specs_407 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_407 : GTree := (.pus 21 (.bc 0 [16, 17, 18, 19, 20, 22, 23, 11, 12, 13, 14, 15] (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))

private theorem class_407_ok :
    checkClassRefuted (getClassList 407) specs_407 gt_407 = true := by
  decide +kernel

theorem class_407_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 407)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 407 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 407).length := by
    cases h : getClassList 407
    · simp [h] at hm
    · simp
  have hle : (getClassList 407).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 407) hpos hle specs_407 gt_407 class_407_ok

private def specs_240 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_240 : GTree := (.pus 6 .leaf)

private theorem class_240_ok :
    checkClassRefuted (getClassList 240) specs_240 gt_240 = true := by
  decide +kernel

theorem class_240_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 240)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 240 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 240).length := by
    cases h : getClassList 240
    · simp [h] at hm
    · simp
  have hle : (getClassList 240).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 240) hpos hle specs_240 gt_240 class_240_ok

end Erdos811.C7m10
