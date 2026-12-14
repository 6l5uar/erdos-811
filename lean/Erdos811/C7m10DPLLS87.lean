import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_806_0_1_ok :
    checkCutSlice (getClassList 806) apAnc_806 0 ((specs_806.drop 0).take 1) = true := by
  decide +kernel

private def specs_498 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_498 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 25, 5, 6, 7, 12, 13, 14, 15, 16, 17] (.cons (.pus 1 (.pus 7 (.pus 10 .leaf))) (.cons (.pus 4 (.pus 6 (.pus 7 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_498_ok :
    checkClassRefuted (getClassList 498) specs_498 gt_498 = true := by
  decide +kernel

theorem class_498_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 498)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 498 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 498).length := by
    cases h : getClassList 498
    · simp [h] at hm
    · simp
  have hle : (getClassList 498).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 498) hpos hle specs_498 gt_498 class_498_ok

private def specs_390 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_390 : GTree := (.pus 17 (.bc 0 [18, 19, 20, 21, 22, 23, 9, 10, 11, 12, 13, 14, 15, 16] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_390_ok :
    checkClassRefuted (getClassList 390) specs_390 gt_390 = true := by
  decide +kernel

theorem class_390_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 390)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 390 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 390).length := by
    cases h : getClassList 390
    · simp [h] at hm
    · simp
  have hle : (getClassList 390).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 390) hpos hle specs_390 gt_390 class_390_ok

private def specs_232 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_232 : GTree := (.pus 5 .leaf)

private theorem class_232_ok :
    checkClassRefuted (getClassList 232) specs_232 gt_232 = true := by
  decide +kernel

theorem class_232_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 232)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 232 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 232).length := by
    cases h : getClassList 232
    · simp [h] at hm
    · simp
  have hle : (getClassList 232).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 232) hpos hle specs_232 gt_232 class_232_ok

end Erdos811.C7m10
