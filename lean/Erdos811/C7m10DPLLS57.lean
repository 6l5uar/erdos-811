import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_786_0_3_ok :
    checkCutSlice (getClassList 786) apAnc_786 0 ((specs_786.drop 0).take 3) = true := by
  decide +kernel

private def specs_241 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_241 : GTree := (.bc 2 [14, 15, 16, 17, 18, 19, 20, 21, 2, 3, 4, 5, 10, 11, 12, 13, 1] (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_241_ok :
    checkClassRefuted (getClassList 241) specs_241 gt_241 = true := by
  decide +kernel

theorem class_241_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 241)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 241 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 241).length := by
    cases h : getClassList 241
    · simp [h] at hm
    · simp
  have hle : (getClassList 241).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 241) hpos hle specs_241 gt_241 class_241_ok

private def specs_211 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_211 : GTree := (.pus 9 .leaf)

private theorem class_211_ok :
    checkClassRefuted (getClassList 211) specs_211 gt_211 = true := by
  decide +kernel

theorem class_211_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 211)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 211 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 211).length := by
    cases h : getClassList 211
    · simp [h] at hm
    · simp
  have hle : (getClassList 211).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 211) hpos hle specs_211 gt_211 class_211_ok

end Erdos811.C7m10
