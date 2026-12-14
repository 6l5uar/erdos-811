import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_791_2_3_ok :
    checkCutSlice (getClassList 791) apAnc_791 2 ((specs_791.drop 2).take 3) = true := by
  decide +kernel

private def specs_396 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_396 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 11, 12, 13, 14, 15] (.cons (.pus 2 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))

private theorem class_396_ok :
    checkClassRefuted (getClassList 396) specs_396 gt_396 = true := by
  decide +kernel

theorem class_396_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 396)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 396 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 396).length := by
    cases h : getClassList 396
    · simp [h] at hm
    · simp
  have hle : (getClassList 396).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 396) hpos hle specs_396 gt_396 class_396_ok

private def specs_219 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_219 : GTree := (.pus 5 .leaf)

private theorem class_219_ok :
    checkClassRefuted (getClassList 219) specs_219 gt_219 = true := by
  decide +kernel

theorem class_219_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 219)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 219 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 219).length := by
    cases h : getClassList 219
    · simp [h] at hm
    · simp
  have hle : (getClassList 219).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 219) hpos hle specs_219 gt_219 class_219_ok

end Erdos811.C7m10
