import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_810_11_2_ok :
    checkCutSlice (getClassList 810) apAnc_810 11 ((specs_810.drop 11).take 2) = true := by
  decide +kernel

private def specs_362 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_362 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 11, 12, 13, 14, 15] (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))

private theorem class_362_ok :
    checkClassRefuted (getClassList 362) specs_362 gt_362 = true := by
  decide +kernel

theorem class_362_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 362)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 362 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 362).length := by
    cases h : getClassList 362
    · simp [h] at hm
    · simp
  have hle : (getClassList 362).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 362) hpos hle specs_362 gt_362 class_362_ok

private def specs_218 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_218 : GTree := (.pus 6 .leaf)

private theorem class_218_ok :
    checkClassRefuted (getClassList 218) specs_218 gt_218 = true := by
  decide +kernel

theorem class_218_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 218)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 218 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 218).length := by
    cases h : getClassList 218
    · simp [h] at hm
    · simp
  have hle : (getClassList 218).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 218) hpos hle specs_218 gt_218 class_218_ok

end Erdos811.C7m10
