import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_35_3_ok :
    checkCutSlice (getClassList 811) apAnc_811 35 ((specs_811.drop 35).take 3) = true := by
  decide +kernel

private def specs_353 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_353 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 10, 11, 12, 13, 14, 15] (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_353_ok :
    checkClassRefuted (getClassList 353) specs_353 gt_353 = true := by
  decide +kernel

theorem class_353_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 353)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 353 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 353).length := by
    cases h : getClassList 353
    · simp [h] at hm
    · simp
  have hle : (getClassList 353).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 353) hpos hle specs_353 gt_353 class_353_ok

private def specs_208 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_208 : GTree := (.pus 6 .leaf)

private theorem class_208_ok :
    checkClassRefuted (getClassList 208) specs_208 gt_208 = true := by
  decide +kernel

theorem class_208_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 208)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 208 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 208).length := by
    cases h : getClassList 208
    · simp [h] at hm
    · simp
  have hle : (getClassList 208).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 208) hpos hle specs_208 gt_208 class_208_ok

end Erdos811.C7m10
