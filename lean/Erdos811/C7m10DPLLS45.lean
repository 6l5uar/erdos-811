import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_1_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 1 ((specs_811.drop 1).take 1) = true := by
  decide +kernel

private def specs_401 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_401 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_401_ok :
    checkClassRefuted (getClassList 401) specs_401 gt_401 = true := by
  decide +kernel

theorem class_401_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 401)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 401 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 401).length := by
    cases h : getClassList 401
    · simp [h] at hm
    · simp
  have hle : (getClassList 401).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 401) hpos hle specs_401 gt_401 class_401_ok

private def specs_244 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_244 : GTree := (.pus 9 .leaf)

private theorem class_244_ok :
    checkClassRefuted (getClassList 244) specs_244 gt_244 = true := by
  decide +kernel

theorem class_244_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 244)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 244 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 244).length := by
    cases h : getClassList 244
    · simp [h] at hm
    · simp
  have hle : (getClassList 244).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 244) hpos hle specs_244 gt_244 class_244_ok

end Erdos811.C7m10
