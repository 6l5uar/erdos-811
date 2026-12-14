import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_810_4_1_ok :
    checkCutSlice (getClassList 810) apAnc_810 4 ((specs_810.drop 4).take 1) = true := by
  decide +kernel

private def specs_349 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_349 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_349_ok :
    checkClassRefuted (getClassList 349) specs_349 gt_349 = true := by
  decide +kernel

theorem class_349_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 349)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 349 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 349).length := by
    cases h : getClassList 349
    · simp [h] at hm
    · simp
  have hle : (getClassList 349).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 349) hpos hle specs_349 gt_349 class_349_ok

private def specs_213 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_213 : GTree := (.pus 7 .leaf)

private theorem class_213_ok :
    checkClassRefuted (getClassList 213) specs_213 gt_213 = true := by
  decide +kernel

theorem class_213_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 213)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 213 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 213).length := by
    cases h : getClassList 213
    · simp [h] at hm
    · simp
  have hle : (getClassList 213).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 213) hpos hle specs_213 gt_213 class_213_ok

end Erdos811.C7m10
