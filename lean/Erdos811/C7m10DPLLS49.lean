import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_808_5_1_ok :
    checkCutSlice (getClassList 808) apAnc_808 5 ((specs_808.drop 5).take 1) = true := by
  decide +kernel

private def specs_409 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_409 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_409_ok :
    checkClassRefuted (getClassList 409) specs_409 gt_409 = true := by
  decide +kernel

theorem class_409_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 409)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 409 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 409).length := by
    cases h : getClassList 409
    · simp [h] at hm
    · simp
  have hle : (getClassList 409).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 409) hpos hle specs_409 gt_409 class_409_ok

private def specs_226 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_226 : GTree := (.pus 5 .leaf)

private theorem class_226_ok :
    checkClassRefuted (getClassList 226) specs_226 gt_226 = true := by
  decide +kernel

theorem class_226_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 226)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 226 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 226).length := by
    cases h : getClassList 226
    · simp [h] at hm
    · simp
  have hle : (getClassList 226).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 226) hpos hle specs_226 gt_226 class_226_ok

end Erdos811.C7m10
